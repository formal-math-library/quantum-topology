/-
The genus of the torus link of type (2, 4) depends on the directions of its components.
-/
import Canon.Diagram.Alternating
import Canon.Diagram.SeifertResolution
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Knot.CrowellMurasugi.Coefficients
import Canon.Lemmas.Knot.CrowellMurasugi.SurfaceMatrixSize
import Canon.Lemmas.Knot.TwoStrandBand

/-!
# The two orientations of the torus link of type (2, 4)

The closed braid of `σ₁ ^ 4` has genus at least one: its diagram is connected and alternating with
four crossings and two Seifert circles, so the Alexander polynomial of a Seifert matrix has
breadth three and the matrix at least three rows.  With one component turned round the link
bounds an annulus, so its genus is zero.
-/

open scoped Manifold
open Braid Braid.ClosedBraid

noncomputable section

namespace Knot.TorusLink

/-- The word `σ₁ ^ 4` on two strands. -/
def word : List (Fin (2 - 1) × Bool) := List.replicate 4 (⟨0, Nat.one_pos⟩, true)

/-- The permutation of the strands of the word is trivial. -/
theorem strandPerm_word : strandPerm word = 1 := by
  decide +kernel

/-- The components of a closed braid of the word start in the two slots. -/
theorem existsUnique_sameCycle (k : Fin 2) :
    ∃! c : Fin 2, (strandPerm word).SameCycle (id c) k :=
  ⟨k, Equiv.Perm.SameCycle.refl _ _, fun c hc => by simpa [strandPerm_word] using hc⟩

/-- The torus link of type `(2, 4)` as a closed braid, both strands going round the same way. -/
def parallel : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  closedBraid word id existsUnique_sameCycle

/-- Every oriented surface bounded by the closed braid has genus at least one. -/
theorem one_le_of_isOrientedSurface {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {g : ℕ}
    (hF : IsSeifertMatrix.IsOrientedSurface parallel F ν) (hg : Surface.IsOfType F g 2 0) :
    1 ≤ g := by
  have hD : (closureDiagram word).IsDiagramOf (closureOrientation word) parallel :=
    IsClosedBraid.isDiagramOf ⟨id, isClosedBraidFrom_closedBraid word id existsUnique_sameCycle⟩
  obtain ⟨S, hS⟩ := hF.exists_onSurface_of_isOfType (m := 1) hg
  obtain ⟨a, d, hd, ha, had, -, -⟩ := CrowellMurasugi.exists_coeff_seifertAlexander Nat.two_pos
    (V := S) ⟨F, ν, hF, hS⟩ hD (by decide +kernel) (by decide +kernel)
  have hs : Fintype.card ((closureDiagram word).Circle
      ((closureDiagram word).seifertResolution (closureOrientation word))) = 2 := by
    decide +kernel
  have hc : (closureDiagram word).numCrossings = 4 := by decide +kernel
  rw [hs, hc] at hd
  rcases lt_or_ge a 0 with hneg | hpos
  · exact absurd (CrowellMurasugi.coeff_seifertAlexander_eq_zero S (Or.inl hneg)) ha
  · by_contra h
    refine had (CrowellMurasugi.coeff_seifertAlexander_eq_zero S (Or.inr ?_))
    rw [Fintype.card_fin]
    omega

/-- With one component turned round the closed braid bounds an annulus. -/
theorem exists_annulus :
    ∃ F ν, IsSeifertMatrix.IsOrientedSurface (parallel.reorient ![true, false]) F ν ∧
      Surface.IsOfType F 0 2 0 :=
  TwoStrandBand.exists_isOrientedSurface strandPerm_word
    (isClosedBraidFrom_closedBraid word id existsUnique_sameCycle)

end Knot.TorusLink
