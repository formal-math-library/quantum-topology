/-
Isotopic knots of space are ambient isotopic with compact support.
-/
import Canon.KnotContact.Conormal
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Skein.AmbientIsotopyStages

/-!
# Isotopic knots of space are ambient isotopic

## Main results

* `FurtherProofs.ConormalTorus.ambientIsotopic_carrier_of_isotopicB`
-/

open scoped Manifold

namespace FurtherProofs.ConormalTorus

open KnotContact

/-- A smooth isotopy of compact support carries a knot of space onto an isotopic one. -/
theorem ambientIsotopic_carrier_of_isotopicB {K K' : SpaceKnot} (h : K.IsotopicB K') :
    Skein.AmbientIsotopic 𝓘(ℝ, Space) K.carrier K'.carrier := by
  obtain ⟨ψ, hψ, h0, h1, C, hC, hfix⟩ := h.exists_diffeomorph_family
  have h2 : ψ 1 '' K.carrier = K'.carrier := by
    simp only [Knot.Link.carrier, Set.image_iUnion, ← Set.range_comp]
    exact Set.iUnion_congr fun i => congrArg Set.range (funext (h1 i))
  rw [← h2]
  exact Skein.ambientIsotopic_image_of_diffeomorph_family ψ hψ h0 hC hfix _

end FurtherProofs.ConormalTorus
