/-
A disc with holes less a point.
-/
import Canon.Lemmas.Checks.Handlebody
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RimChart
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Lemmas.Surface.Puncture
import Canon.Lemmas.Surface.PuncturedClassification

/-!
# Puncturing a disc with holes

## Main results

* `FurtherTheorems.GraphLikeBasis.nonempty_homeomorph_punctured`: an open disc with `g` holes less a
  point is an open disc with `g + 1` holes.
-/

open scoped Manifold ContDiff
open Set Checks.Handlebody

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- An open disc with `g` holes less a point is an open disc with `g + 1` holes. -/
theorem nonempty_homeomorph_punctured {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) {g : ℕ}
    (h : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g))) (q : F) :
    Nonempty (punctured q ≃ₜ interior (Manifold3.discWithHoles (g + 1))) := by
  obtain ⟨h⟩ := h
  set D : TopologicalSpace.Opens ℂ := ⟨interior (Manifold3.discWithHoles (g + 1)), isOpen_interior⟩
  have hF : Surface.IsOfType F 0 0 (g + 1) :=
    (isOfType_interior_discWithHoles g).of_homeomorph h.symm
  have hq : Surface.IsOfType (punctured q) 0 0 (g + 1 + 1) := by
    have h1 := hF.compl_finset {q}
    rw [Finset.card_singleton] at h1
    refine h1.of_homeomorph (Homeomorph.setCongr (s := {z | z ∉ ({q} : Finset F)}) ?_)
    ext z
    simp [punctured]
  obtain ⟨Φ, -⟩ := Surface.exists_diffeomorph_of_isOfType_punctured (o.restrictOpens (punctured q))
    (PlanarDomain.planeOrientation.restrictOpens D) hq (isOfType_interior_discWithHoles (g + 1))
  exact ⟨Φ.toHomeomorph⟩

end FurtherTheorems.GraphLikeBasis
