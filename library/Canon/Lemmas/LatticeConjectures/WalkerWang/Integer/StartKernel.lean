import Canon.LatticeConjectures.WalkerWang
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.Kernel

/-!
# The kernel at the middle of an edge

Of two points on the middle of one edge, the difference of the kernel in the two orders says
which point is higher after both are combed to the left of the edge. This is what the passage of
the moving end past the waiting junction makes up for.

## Main results

* `LatticeConjectures.PlaquetteCurves.sideKernel_sub_swap`: the difference in the two orders.
* `LatticeConjectures.PlaquetteCurves.isHigher_joinPoint_left`: the height is the same from both
  ends of the edge.
* `LatticeConjectures.sideKernel_join_dart`: a passage has no kernel with itself except from the
  top sheet down at a corner.
-/

namespace LatticeConjectures

open CombinatorialMapB

universe u

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {mid : E → Bool → ℕ} {corner : D → ℕ} (dir : E → D)

/-- The kernel of a point and its other side: one from the bottom sheet to the top at a corner,
zero otherwise. -/
theorem sideKernel_join_dart (a : Γ.SidePoint mid corner) :
    sideKernel dir a (joinPoint a) = if a.2.1 = true ∧ a.2.2.1 = false then 1 else 0 := by
  obtain ⟨d, c, t, i⟩ := a
  cases c <;> cases t <;>
    simp [sideKernel, pointShift, joinPoint, (Γ.flip_ne d).symm]

namespace PlaquetteCurves

variable {P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (L : PlaquetteCurves Γ P) (b : {dir : E → D // Γ.IsBranching dir})

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The difference of the kernel in the two orders of two points on the middle of an edge at one
dart: one when the second is the higher and the edge leaves, or neither, minus one otherwise. -/
theorem sideKernel_sub_swap {x y : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false)
    (hy : y.2.1 = false) (hd : x.1 = y.1) (hne : x ≠ y) :
    sideKernel b.1 x y - sideKernel b.1 y x =
      if decide (b.1 (Γ.edge x.1) = x.1) = L.isHigher b y x then 1 else -1 := by
  obtain ⟨d, c, t, i⟩ := x
  obtain ⟨d', c', t', j⟩ := y
  dsimp only at hx hy hd
  subst hx hy hd
  cases t <;> cases t' <;>
    simp [sideKernel, pointShift, sideBefore, isHigher, rankFromRight,
      Prod.Lex.toLex_lt_toLex] <;>
    by_cases ho : b.1 (Γ.edge d) = d <;> simp [ho] <;>
    (have hij := sidePoint_mk_ne hne
     have hi := i.isLt
     have hj := j.isLt
     simp only [sidePoints, cond_false] at hi hj
     split_ifs <;> omega)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The rank from the right is the same from both ends of the edge. -/
theorem rankFromRight_joinPoint {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    L.rankFromRight b (joinPoint x) = L.rankFromRight b x := by
  obtain ⟨d, c, t, i⟩ := x
  dsimp only at hx
  subst hx
  have hi := i.isLt
  simp only [sidePoints, cond_false] at hi
  by_cases ho : b.1 (Γ.edge d) = d
  · simp [rankFromRight, joinPoint, Γ.edge_flip_apply, ho, (Γ.flip_ne d).symm, sidePoints]
    omega
  · simp [rankFromRight, joinPoint, Γ.edge_flip_apply,
      (dir_eq_flip_iff b.2.1 d).2 ho, Γ.flip_ne d, sidePoints]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The height is the same from both ends of the edge. -/
theorem isHigher_joinPoint_left {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false)
    (y : Γ.SidePoint L.mid L.corner) : L.isHigher b (joinPoint x) y = L.isHigher b x y := by
  have h : (joinPoint x).2.2.1 = x.2.2.1 := by
    obtain ⟨d, c, t, i⟩ := x
    dsimp only at hx
    subst hx
    rfl
  simp [isHigher, L.rankFromRight_joinPoint b hx, h]

end PlaquetteCurves

end LatticeConjectures
