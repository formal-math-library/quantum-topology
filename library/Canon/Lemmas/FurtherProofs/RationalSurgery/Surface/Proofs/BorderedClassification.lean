/-
Smooth classification of the compact oriented surfaces with boundary by their type.
-/
import Canon.Lemmas.Bordism.PuncturedPieceDiffeo
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bordism.Proofs.CompactSurfaceDiffeomorph
import Canon.Lemmas.FurtherProofs.RationalSurgery.Surface.EulerType

/-!
# Smooth classification of the compact oriented surfaces

Two compact oriented smooth surfaces of the same type `(g, n, 0)` are diffeomorphic preserving
the orientation: each is the carrier of a bordism from the empty manifold, whose genus and number
of circles are read off from the type of its interior.

## Main results

* `Surface.exists_diffeomorph_of_isOfType_bordered`: the classification.
-/

open scoped Manifold ContDiff

universe u v

noncomputable section

namespace FurtherProofs.RationalSurgery.Surface

open _root_.Surface

/-- **Smooth classification of the compact oriented surfaces.** Two oriented smooth surfaces of
the same type `(g, n, 0)`, over the half-plane, are diffeomorphic preserving orientation. -/
theorem exists_diffeomorph_of_isOfType_bordered
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S]
    {S' : Type v} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
    [IsManifold (𝓡∂ 2) ∞ S']
    (o : Manifold.Orientation (𝓡∂ 2) S) (o' : Manifold.Orientation (𝓡∂ 2) S') {g n : ℕ}
    (h : IsOfType S g n 0) (h' : IsOfType S' g n 0) :
    ∃ Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S', o.Preserves o' Φ := by
  have := h.compactSpace
  have := h.t2Space
  have := h'.compactSpace
  have := h'.t2Space
  obtain ⟨L, W, e, he⟩ := BordismB.exists_bordism_diffeomorph_of_compact o
  obtain ⟨L', W', e', he'⟩ := BordismB.exists_bordism_diffeomorph_of_compact o'
  have hW : IsOfType ((𝓡∂ 2).interior W.carrier) g 0 n := by
    simpa using (h.of_homeomorph e.toHomeomorph.symm).interior (𝓡∂ 2) (by simp)
  have hW' : IsOfType ((𝓡∂ 2).interior W'.carrier) g 0 n := by
    simpa using (h'.of_homeomorph e'.toHomeomorph.symm).interior (𝓡∂ 2) (by simp)
  obtain ⟨hc, hg, hn⟩ :=
    BordismB.connectedSpace_and_genus_eq_and_card_eq_of_homeomorph_interior W hW (Homeomorph.refl _)
  obtain ⟨hc', hg', hn'⟩ :=
    BordismB.connectedSpace_and_genus_eq_and_card_eq_of_homeomorph_interior W' hW'
      (Homeomorph.refl _)
  obtain ⟨ψ, hψ⟩ := BordismB.exists_diffeomorph_of_genus_eq_of_card_eq W W'
    (fun c c' => (hg c).trans (hg' c').symm) (Nat.add_left_cancel (hn.trans hn'.symm))
  exact ⟨(e.symm.trans ψ).trans e', (he.diffeomorph_symm.diffeomorph_trans hψ).diffeomorph_trans
    he'⟩

end FurtherProofs.RationalSurgery.Surface
