/-
Crossings outside the disc of a local move.
-/
import Canon.FoamCategories.Lasagna.MoveMaps

/-!
# Crossings outside a disc

Diagrams that agree outside a disc have the same ladders at the crossings there, and each piece of
such a ladder has an end off the disc.

## Main results

* `FoamCat.AgreeOutside.node_eq`: the ladders agree.
* `FoamCat.FitsDisc.pieceTail_notMem_or_pieceHead_notMem`: the pieces have an end off the disc.
-/

open GlFoam

namespace FoamCat

variable {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ}

/-- Crossings outside the disc that agree have one ladder. -/
theorem AgreeOutside.node_eq (hA : AgreeOutside D D' U m) {c : Fin D.numCrossings}
    {c' : Fin D'.numCrossings} (e : (c : ℕ) = c') (hc : (c : ℕ) < m) : D'.node c' = D.node c := by
  obtain ⟨-, -, -, -, -, -, -, -, hcorner⟩ := hA
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hcorner c c' e hc
  have hp : D'.IsPositive c' ↔ D.IsPositive c := by
    simp only [DrawnDiagram.IsPositive, h₁, h₂, h₃, h₄]
  by_cases h : D.IsPositive c
  · simp only [DrawnDiagram.node, DrawnDiagram.leftStrand, DrawnDiagram.rightStrand, if_pos h,
      if_pos (hp.2 h), h₁, h₂, h₃, h₄]
  · simp only [DrawnDiagram.node, DrawnDiagram.leftStrand, DrawnDiagram.rightStrand, if_neg h,
      if_neg fun h' => h (hp.1 h'), h₁, h₂, h₃, h₄]

/-- A piece of a crossing outside the disc has an end off it. -/
theorem FitsDisc.pieceTail_notMem_or_pieceHead_notMem (hfit : FitsDisc D U m)
    (hU : StrictConvex ℝ U) {c : Fin D.numCrossings} (hc : (c : ℕ) < m) (k : Fin 8) :
    D.pieceTail (.inr (c, k)) ∉ U ∨ D.pieceHead (.inr (c, k)) ∉ U := by
  by_contra h
  rw [not_or, not_not, not_not] at h
  have hne := D.pieceTail_ne_pieceHead (.inr (c, k))
  have hin : (1 / 2 : ℝ) • D.pieceTail (.inr (c, k)) + (1 / 2 : ℝ) • D.pieceHead (.inr (c, k)) ∈
      interior U :=
    hU h.1 h.2 hne (by norm_num) (by norm_num) (by norm_num)
  refine Set.eq_empty_iff_forall_notMem.1 (hfit.2.2.1 c hc) _ ⟨?_, hin⟩
  exact convex_convexHull ℝ _ (D.node_mem_hull c _) (D.node_mem_hull c _) (by norm_num)
    (by norm_num) (by norm_num)

end FoamCat
