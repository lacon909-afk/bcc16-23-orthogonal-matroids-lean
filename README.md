# 正交拟阵表示的三元素反例（BCC16.23）

Peter J. Cameron 在 1997 年第十六届英国组合数学会议上问，两个拟阵若各自的每个基都能在对方找到一个不相交的基，是否总能在同一个域上选取线性表示，使对应列的张量和为零？取秩一表示 `(1,1,0)` 和 `(0,1,1)`，即可在任意域上给出反例。两个拟阵的非零列只在第二个位置重合，所以任意一对表示的张量和都只剩一个非零纯张量。三个元素已经最少。

- [中文论文](BCC1623.pdf) 包含最小性证明、秩一情形的完整判定，以及一个无环、无余环的反例。
- [LaTeX 源稿](BCC1623.tex) 可用 LuaLaTeX 编译。
- [Lean 源码](BCC1623.lean) 用 Mathlib 的 `Matroid` 构造三元素反例。主定理 `BCC1623.counterexample` 验证任意域上的可表示性、双方的基条件，以及任意一对表示的张量和非零。论文中的最小性和两个补充结果给出手写证明。

## 复验

在 Mathlib [v4.21.0](https://github.com/leanprover-community/mathlib4/tree/v4.21.0) 项目中复制 `BCC1623.lean`，使用 Lean 4.21.0，在项目根目录运行：

```sh
lake exe cache get
lake env lean -DwarningAsError=true BCC1623.lean
```

源码最后打印主定理的公理依赖。验证结果为 `propext`、`Classical.choice` 和 `Quot.sound`。

## 原题与检索

会议题库为 BCC16.23（DM336）。按作者个人题页，张量和遍历实际给出的全部指标。对公开论文、题库、GitHub 和 GitLab 使用题号、英文标题及表示条件检索，未找到先前回答同一道题的公开记录。[会议资料](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc16.html) · [原题目录](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=39) · [作者题页](https://webspace.maths.qmul.ac.uk/p.j.cameron/pjcatbcc.html)
