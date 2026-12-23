/-
Lemmas only: covering paths of knots give presentations of double grading at least twice the genus.
-/
import Canon.Lemmas.FloerLinks.Detection.Layers.Proofs.PlaneGenus
import Canon.Lemmas.FloerLinks.Detection.Layers.Proofs.SheetEuler
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.PlaneLink
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Knot.SeifertIsotopy

/-!
# The surface of a covering path of a knot

The first level at the end of a covering path of a knot, rounded off, is a sheet with the knot
type as edge and with Euler characteristic one less the double grading of the presentation of the
path.  So that double grading is at least twice the genus.

## Main results

* `FloerLinks.Detection.exists_layeredPresentation_two_mul_genus_le`
-/

noncomputable section

open Grid.Cubical
open scoped Manifold

namespace FloerLinks.Detection

/-- **A covering path of a knot gives a layered presentation whose double grading is at least
twice the genus.** -/
theorem exists_layeredPresentation_two_mul_genus_le
    {L₀ : Knot.Link 𝓘(ℝ, PolyLink.R3) PolyLink.R3 1} {c : ℚ}
    (h : Lattice.HasCoveringPath L₀ c)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hiso : L₀.toSphere.IsotopicB K) :
    ∃ P : LayeredPresentation K, 2 * (Knot.genus K : ℤ) ≤ P.doubleGrading := by
  obtain ⟨κ, _, C, P, -, hC, hP⟩ := GrigsbyNi.exists_presentation_complex h
  obtain ⟨δ, hδ, hδ', L₁, hiso₁, hzero, -⟩ := C.exists_planeMap_link hC
  obtain ⟨r, hr, hr', hedge, hχ⟩ := exists_eulerChar_le_of_planeMap L₁
    (C.contDiff_planeMap hδ hδ') (C.exists_isCompact_planeMap δ) hzero
    (fun x hx => C.surjective_fderiv_planeMap hδ hδ' hx)
    (fun x hi h0 => C.fderiv_im_planeMap_ne_zero hδ hδ' h0 hi le_rfl)
  obtain ⟨hX, χ, hX', hcount⟩ := isConnected_sheet C hδ hδ' hr (hr'.trans (by norm_num)) hedge
  refine ⟨{ P with presents := P.presents.of_isotopic hiso }, ?_⟩
  have hg : Knot.genus L₁.toSphere = Knot.genus K :=
    Knot.genus_eq_of_isotopic_sphere (hiso₁.toSphere.trans hiso)
  have hle := hχ χ hX hX'
  rw [hg] at hle
  show _ ≤ P.doubleGrading
  omega

end FloerLinks.Detection

end
