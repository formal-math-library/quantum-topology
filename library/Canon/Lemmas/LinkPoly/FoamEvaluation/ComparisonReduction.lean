/-
The comparison with Khovanov–Rozansky homology from that of the cubes of closed braids.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickMovesFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.ClosureReduction
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComparisonChains
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComparisonGlOne
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedHomotopyComplex
import Canon.Lemmas.LinkPoly.FoamEvaluation.RationalHomology
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamFamilies

/-!
# The comparison reduced to the cubes of closed braids

With one pigment every diagram is compared directly.  For more, if the homology depends only on
the link, it remains that the cube of the drawn closure of every braid word has the homology of
Khovanov and Rozansky of the closure diagram.

* `GlFoam.DrawnDiagram.nonempty_specialHomology_one_equiv_linkHomology`: one pigment.
* `GlFoam.nonempty_specialHomology_equiv_linkHomology_of_cubes`: the reduction.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace GlFoam

namespace DrawnDiagram

/-- With one pigment the foam homology at zero of an uncoloured diagram is the homology of
Khovanov and Rozansky of any diagram, with potential `x ^ 2`. -/
theorem nonempty_specialHomology_one_equiv_linkHomology (D : DrawnDiagram)
    (hD : ∀ e, D.colour e = 1) (P : Diagram.PD) (o : P.Orientation) (i j : ℤ) :
    Nonempty (D.specialHomology 1 ℤ ℚ i j ≃ₗ[ℚ] KhovanovRozansky.linkHomology 1 P o i j) := by
  obtain ⟨e₁⟩ := D.nonempty_specialHomology_rat (N := 1) i j
  obtain ⟨e₂⟩ := (D.nonempty_specialHomology_one_linearEquiv hD (fun r =>
    (D.hasDualFamilies_resolution_of_moves 1 (isTraceInvariant_hasDualFamilies 1)
      (Brick.brickMoves_hasDualFamilies 1) r).hasHomogeneousBasis) P o).2 i j
  exact ⟨e₁.trans e₂⟩

end DrawnDiagram

/-- **Reduction to the cubes of closed braids.**  If for `N ≥ 2` the foam complex
depends up to homotopy only on the link, and the cube of the drawn closure of every braid word
has the homology of Khovanov and Rozansky of the closure diagram, then so has every diagram of a
link, in the same degrees. -/
theorem nonempty_specialHomology_equiv_linkHomology_of_cubes (N : ℕ) (hN : 1 ≤ N)
    (hinv : 2 ≤ N → ∀ {n : ℕ}
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D D' : DrawnDiagram) (P P' : Diagram.PD) (o : P.Orientation) (o' : P'.Orientation),
      (∀ e, D.colour e = 1) → (∀ e, D'.colour e = 1) → D.IsCodedBy P o → D'.IsCodedBy P' o' →
      P.IsDiagramOf o L → P'.IsDiagramOf o' L →
        DrawnDiagram.GradedHomotopyEquivalent N ℤ D D')
    (hcube : 2 ≤ N → ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool)) (i j : ℤ),
      Nonempty (CubeHomology (k := ℚ) (W := (BraidDrawing.diagram w).CubeVertex N j)
          (BraidDrawing.diagram w).stateDegree ((BraidDrawing.diagram w).reducedTransition N
            j) i ≃ₗ[ℚ]
        KhovanovRozansky.linkHomology N (Braid.closureDiagram w) (Braid.closureOrientation w)
          i j))
    {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (P : Diagram.PD) (o : P.Orientation) (D : DrawnDiagram) (hP : P.IsDiagramOf o L)
    (hD : ∀ e, D.colour e = 1) (hc : D.IsCodedBy P o) (i j : ℤ) :
    Nonempty (D.specialHomology N ℤ ℚ i j ≃ₗ[ℚ] KhovanovRozansky.linkHomology N P o i j) := by
  rcases eq_or_lt_of_le hN with rfl | hN
  · exact D.nonempty_specialHomology_one_equiv_linkHomology hD P o i j
  · have h := nonempty_specialHomology_equiv_linkHomology_of_closures N 1 1
      (fun L D D' P P' o o' h₁ h₂ h₃ h₄ h₅ h₆ =>
        (hinv (by omega) L D D' P P' o o' h₁ h₂ h₃ h₄ h₅ h₆).nonempty_specialHomology_equiv ℚ)
      (fun m w i j => ?_) L P o D hP hD hc i j
    · rwa [Units.val_one, one_mul, one_mul] at h
    · obtain ⟨e₁⟩ := (BraidDrawing.diagram w).nonempty_specialHomology_rat (N := N) i j
      obtain ⟨e₂⟩ := (BraidDrawing.diagram w).nonempty_specialHomology_equiv_cubeHomology N
        i j
      obtain ⟨e₃⟩ := hcube (by omega) m w i j
      rw [Units.val_one, one_mul, one_mul]
      exact ⟨(e₁.trans e₂.symm).trans e₃⟩

end GlFoam
