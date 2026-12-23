/-
The colour matrices at the corners of an antiparallel bigon.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleEntries
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiCount

/-!
# The entries at an antiparallel bigon

With both crossings of an antiparallel bigon smoothed the bigon is a circle that comes in at one
lower end of each of them.  Where one of them is thick the strand outside goes straight on there.
So at either crossing the maps that put the circle in or take it out and the membranes have the
entries of a circle next to a crossing, over one numbering of the colourings with the circle.

* `GlFoam.DrawnDiagram.IsAntiBigon.exists_cornerEntries`: the statement.
-/

namespace GlFoam

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {A B : Fin D.numCrossings} {l : Bool} {r₀ : D.State}

open Classical in
/-- **The entries at the corners.**  One numbering of the colourings with both crossings smoothed
by a colouring without the circle and the pigment of the circle serves both crossings; the strand
of a crossing is the one outside the bigon that comes in there. -/
theorem IsAntiBigon.exists_cornerEntries (h : D.IsAntiBigon A B l) (hD : ∀ e, D.colour e = 1)
    (hN : 0 < N) (hA : (r₀ A : ℕ) = 0) (hB : (r₀ B : ℕ) = 0) {W : PlaneWeb}
    (hW : HasIntegralSplitting N W) {left : Bool}
    (h0 : IsCycleStep W (D.resolution r₀) 1 (D.bigonLoop l false A B) left) :
    ∃ join : {γ // γ ∈ W.colourings N} × Fin N ≃ {γ // γ ∈ (D.resolution r₀).colourings N},
      (∀ g p b, IsPigmentStep g.1 (join p).1 {b} (D.bigonLoop l false A B) ↔ p = (g, b)) ∧
      (∀ p, ∀ y ∈ D.bigonPieces l false A B, D.pieceColour r₀ (join p).1 y = {p.2}) ∧
      ∀ x, x = A ∨ x = B → ∀ (r₁ : D.State) (hne : ∀ d, d ≠ x → r₁ d = r₀ d)
        (hc : (r₁ x : ℕ) = r₀ x + 1),
        ∃ T : CurlEntries N {γ // γ ∈ W.colourings N} {γ // γ ∈ (D.resolution r₀).colourings N}
            {γ // γ ∈ (D.resolution r₁).colourings N},
          T.join = join ∧
          (∀ p, D.pieceColour r₀ (join p).1 (.inr (x, bigonEntry !l)) = {T.strand p.1}) ∧
          (∀ j, T.cup j = colourBlock (SlabFoam.colourMatrix N (h0.slab (dotPower j)))) ∧
          (∀ j, T.cap j =
            colourBlock (SlabFoam.colourMatrix N (h0.symm.slab (dotPower j)))) ∧
          T.up = colourBlock (SlabFoam.colourMatrix N
            (FoamBetween.membrane (D.isSquareStep_resolution hne hc)).toSlab) ∧
          T.down = colourBlock (SlabFoam.colourMatrix N
            (FoamBetween.membrane (D.isSquareStep_resolution_symm hne hc)).toSlab) := by
  have hA0 : D.rung r₀ A = 0 := by simp [rung, leftColour, rightColour, hD, hA]
  have hB0 : D.rung r₀ B = 0 := by simp [rung, leftColour, rightColour, hD, hB]
  obtain ⟨E, hE, circle, strand, outer⟩ := h.exists_circle_numbering hD hA0 hB0 h0 1 hN
  have hflow := h.netFlow_circle hD hA0 hB0
  refine ⟨E, h0.isPigmentStep_iff_of_equiv 1 E hE, circle, fun x hx r₁ hne hc => ?_⟩
  have hx0 : (r₀ x : ℕ) = 0 := by rcases hx with rfl | rfl <;> assumption
  have hx1 : (r₁ x : ℕ) = 1 := by rw [hc, hx0]
  obtain ⟨y, hy0, hto, hfro⟩ : ∃ y, (r₁ y : ℕ) = 0 ∧ D.arcEnd (x, !l) = (y, l) ∧
      D.arcEnd (y, !l) = (x, l) := by
    rcases hx with rfl | rfl
    · exact ⟨B, by rw [hne B h.ne.symm, hB], h.arc_negative, h.arc_positive⟩
    · exact ⟨A, by rw [hne A h.ne, hA], h.arc_positive, h.arc_negative⟩
  obtain ⟨T, hj, hs, hT⟩ := exists_curlEntries_of_circle hD hne hx0 hc hW h0 hflow E
    (h0.isPigmentStep_iff_of_equiv 1 E hE) (strand x) (l := l)
    (fun p => ⟨circle p _ (by rcases hx with rfl | rfl <;> simp [bigonPieces, bigonSide]),
      outer x p⟩)
    fun κ hκ => straight_of_digon hD hx1 hκ hy0 hto hfro
  exact ⟨T, hj, fun p => by rw [hs]; exact outer x p, hT⟩

end DrawnDiagram

end GlFoam
