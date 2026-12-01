import Mathlib.Data.Matroid.IndepAxioms
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! A counterexample to BCC16.23 (DM336), over any field. -/

namespace BCC1623

open scoped BigOperators TensorProduct

universe u v

abbrev Ground := Fin 3

/-- The linear independence of column subfamilies represents matroid independence. -/
def Represents {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (M : Matroid Ground) (columns : Ground → V) : Prop :=
  ∀ s : Set Ground, LinearIndepOn F columns s ↔ M.Indep s

/-- Cameron's condition on bases, in both directions. -/
def Orthogonal (left right : Matroid Ground) : Prop :=
  (∀ b, left.IsBase b → ∃ c, right.IsBase c ∧ Disjoint b c) ∧
  (∀ c, right.IsBase c → ∃ b, left.IsBase b ∧ Disjoint c b)

/-- The rank-one matroid whose nonloops are exactly `support`. -/
def rankOne (support : Set Ground) (hne : support.Nonempty) : Matroid Ground := by
  refine Matroid.ofExistsFiniteIsBase Set.univ (fun b => ∃ i ∈ support, b = {i}) ?_ ?_ ?_
  · obtain ⟨i, hi⟩ := hne
    exact ⟨{i}, ⟨i, hi, rfl⟩, Set.finite_singleton i⟩
  · rintro _ _ ⟨i, _, rfl⟩ ⟨j, hj, rfl⟩ a ha
    have hai : a = i := by simpa using ha.1
    subst a
    have hij : i ≠ j := by simpa using ha.2
    exact ⟨j, by simp [Ne.symm hij], j, hj, by simp⟩
  · exact fun _ _ => Set.subset_univ _

def leftMatroid : Matroid Ground := rankOne {0, 1} ⟨0, by simp⟩
def rightMatroid : Matroid Ground := rankOne {1, 2} ⟨2, by simp⟩

section Representation

variable (F : Type*) [Field F]

noncomputable def indicator (support : Set Ground) (i : Ground) : F := by
  classical
  exact if i ∈ support then 1 else 0

theorem indicator_represents (support : Set Ground) (hne : support.Nonempty) :
    Represents (F := F) (rankOne support hne) (indicator F support) := by
  classical
  intro s
  change LinearIndepOn F (indicator F support) s ↔
    ∃ b, (∃ i ∈ support, b = {i}) ∧ s ⊆ b
  constructor
  · intro hind
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi⟩ := hs
      have hmem (j : Ground) (hj : j ∈ s) : j ∈ support := by
        by_contra h
        exact hind.ne_zero hj (by simp [indicator, h])
      refine ⟨{i}, ⟨i, hmem i hi, rfl⟩, ?_⟩
      intro j hj
      have heq : indicator F support j = indicator F support i := by
        simp [indicator, hmem j hj, hmem i hi]
      have hinj := LinearIndependent.injective hind
      have hji : (⟨j, hj⟩ : s) = ⟨i, hi⟩ := hinj heq
      exact Set.mem_singleton_iff.mpr (congrArg Subtype.val hji)
    · obtain ⟨i, hi⟩ := hne
      exact ⟨{i}, ⟨i, hi, rfl⟩, fun j hj => False.elim (hs ⟨j, hj⟩)⟩
  · rintro ⟨b, ⟨i, hi, rfl⟩, hs⟩
    exact ((linearIndepOn_singleton_iff F).mpr (by simp [indicator, hi])).mono hs

theorem left_represents : Represents (F := F) leftMatroid (indicator F {0, 1}) :=
  indicator_represents F {0, 1} ⟨0, by simp⟩

theorem right_represents : Represents (F := F) rightMatroid (indicator F {1, 2}) :=
  indicator_represents F {1, 2} ⟨2, by simp⟩

end Representation

theorem orthogonal : Orthogonal leftMatroid rightMatroid := by
  constructor
  · rintro b ⟨i, hi, rfl⟩
    refine ⟨{2}, ⟨2, by simp, rfl⟩, ?_⟩
    rcases (show i = 0 ∨ i = 1 from by simpa using hi) with rfl | rfl <;> simp
  · rintro c ⟨i, hi, rfl⟩
    refine ⟨{0}, ⟨0, by simp, rfl⟩, ?_⟩
    rcases (show i = 1 ∨ i = 2 from by simpa using hi) with rfl | rfl <;> simp

section Obstruction

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

theorem column_ne_zero_iff {s : Set Ground} {hne : s.Nonempty} {columns : Ground → V}
    (h : Represents (F := F) (rankOne s hne) columns) (i : Ground) :
    columns i ≠ 0 ↔ i ∈ s := by
  rw [← linearIndepOn_singleton_iff (R := F), h]
  change (∃ b : Set Ground, (∃ j ∈ s, b = {j}) ∧ {i} ⊆ b) ↔ i ∈ s
  constructor
  · rintro ⟨b, ⟨j, hj, rfl⟩, hsub⟩
    have hij : i = j := Set.mem_singleton_iff.mp (hsub (by simp))
    simpa [hij] using hj
  · intro hi
    exact ⟨{i}, ⟨i, hi, rfl⟩, Set.Subset.rfl⟩

private theorem tensor_ne_zero {x : V} {y : W} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ⊗ₜ[F] y ≠ 0 := by
  classical
  have ⟨f, hf⟩ : ∃ f : V →ₗ[F] F, f x ≠ 0 := by
    by_contra! h
    exact hx ((Module.forall_dual_apply_eq_zero_iff F x).mp h)
  have ⟨g, hg⟩ : ∃ g : W →ₗ[F] F, g y ≠ 0 := by
    by_contra! h
    exact hy ((Module.forall_dual_apply_eq_zero_iff F y).mp h)
  intro h
  have hscalar := congrArg (fun z => TensorProduct.lid F F (TensorProduct.map f g z)) h
  exact (mul_ne_zero hf hg) (by simpa [TensorProduct.map_tmul] using hscalar)

/-- The obstruction applies to every pair of representations, in any ambient spaces. -/
theorem no_orthogonal_representations {left : Ground → V} {right : Ground → W}
    (hl : Represents (F := F) leftMatroid left)
    (hr : Represents (F := F) rightMatroid right) :
    ∑ i, left i ⊗ₜ[F] right i ≠ 0 := by
  have hl1 : left 1 ≠ 0 := (column_ne_zero_iff hl 1).mpr (by simp)
  have hr1 : right 1 ≠ 0 := (column_ne_zero_iff hr 1).mpr (by simp)
  have hl2 : left 2 = 0 := by
    by_contra h
    simpa using (column_ne_zero_iff hl 2).mp h
  have hr0 : right 0 = 0 := by
    by_contra h
    simpa using (column_ne_zero_iff hr 0).mp h
  simpa [Fin.sum_univ_three, hl2, hr0] using tensor_ne_zero (F := F) hl1 hr1

end Obstruction

/-- The two representable base families satisfy all hypotheses of BCC16.23 but its conclusion. -/
theorem counterexample (F : Type*) [Field F] :
    leftMatroid.E = Set.univ ∧ rightMatroid.E = Set.univ ∧
    (∃ left : Ground → F, Represents (F := F) leftMatroid left) ∧
    (∃ right : Ground → F, Represents (F := F) rightMatroid right) ∧
    Orthogonal leftMatroid rightMatroid ∧
    ¬ (∃ (V : Type u) (_ : AddCommGroup V) (_ : Module F V)
         (W : Type v) (_ : AddCommGroup W) (_ : Module F W)
         (left : Ground → V) (right : Ground → W),
         Represents (F := F) leftMatroid left ∧ Represents (F := F) rightMatroid right ∧
         ∑ i, left i ⊗ₜ[F] right i = 0) := by
  refine ⟨rfl, rfl, ⟨_, left_represents F⟩, ⟨_, right_represents F⟩, orthogonal, ?_⟩
  rintro ⟨V, _, _, W, _, _, left, right, hl, hr, heq⟩
  exact no_orthogonal_representations hl hr heq

#print axioms counterexample

end BCC1623
