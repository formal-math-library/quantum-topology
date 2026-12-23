import Canon.Lemmas.Port.Compare.OrientedIsotopy
import Canon.Lemmas.Teichmuller.Penner.IsotopyEnds

/-!
# Ambient isotopy of oriented knots

The ported proofs on peripheral systems compare parametrised knots up to an isotopy of the space
whose inverse stages are continuous too, and up to a change of parameter isotopic to the identity.
In every space whose inverse stages are continuous by themselves, so in every manifold, this is the
official ambient isotopy `Knot.OrientedAmbientIsotopic` of oriented knots.

## Main results

* `Published2.Links.OrientedIsotopy.areIsotopic_iff`: isotopy of homeomorphisms.
* `Published2.Links.OrientedIsotopy.areAmbientIsotopicOriented_iff`: ambient isotopy of oriented
  knots in locally compact, locally connected Hausdorff spaces.
* `Published2.Links.OrientedIsotopy.areAmbientIsotopicOriented_iff_of_compactSpace`: the same in
  compact Hausdorff spaces.
* `Published2.Links.OrientedIsotopy.orientedAmbientIsotopic`: one direction in every space.
-/

namespace Published2.Links.OrientedIsotopy

variable {M : Type*} [TopologicalSpace M]

/-- Two homeomorphisms of a locally compact, locally connected Hausdorff space to itself are
isotopic through a homeomorphism of cylinders exactly when they are officially isotopic. -/
theorem areIsotopic_iff [T2Space M] [LocallyCompactSpace M] [LocallyConnectedSpace M]
    {f g : M ≃ₜ M} : Port.AreIsotopic f g ↔ f.IsotopicB g := by
  refine ⟨Port.AreIsotopic.isotopicB, fun hfg => ?_⟩
  obtain ⟨h, hh, h0, h1⟩ := Port.exists_family_of_isotopicB hfg
  exact Port.areIsotopic_of_family h hh (Teichmuller.continuous_symm_family h hh) h0 h1

/-- In every space two parametrised knots that are ambient isotopic as oriented knots in the sense
of the ported proofs are so officially. -/
theorem orientedAmbientIsotopic {γ γ' : Circle → M} (h : Port.AreAmbientIsotopicOriented γ γ') :
    Knot.OrientedAmbientIsotopic γ γ' := by
  obtain ⟨φ, hφ, g, hg, he⟩ := h
  obtain ⟨F⟩ := hφ.isotopicB
  exact ⟨g, φ, hg.isotopicB, ContinuousMap.Homotopic.symm ⟨F.toHomotopy⟩, he⟩

/-- For all parametrised knots in a locally compact, locally connected Hausdorff space, for example
in a manifold, ambient isotopy of oriented knots in the sense of the ported proofs is the official
one. -/
theorem areAmbientIsotopicOriented_iff [T2Space M] [LocallyCompactSpace M] [LocallyConnectedSpace M]
    {γ γ' : Circle → M} :
    Port.AreAmbientIsotopicOriented γ γ' ↔ Knot.OrientedAmbientIsotopic γ γ' := by
  refine ⟨orientedAmbientIsotopic, fun ⟨g, φ, hg, hφ, he⟩ => ?_⟩
  exact ⟨φ, Port.areIsotopic_iff_isotopicB_of_compactSpace.2
    (Knot.circle_isotopicB_refl_of_homotopic_id' φ hφ), g, areIsotopic_iff.2 hg, he⟩

/-- For all parametrised knots in a compact Hausdorff space, ambient isotopy of oriented knots in
the sense of the ported proofs is the official one. -/
theorem areAmbientIsotopicOriented_iff_of_compactSpace [CompactSpace M] [T2Space M]
    {γ γ' : Circle → M} :
    Port.AreAmbientIsotopicOriented γ γ' ↔ Knot.OrientedAmbientIsotopic γ γ' :=
  Knot.areAmbientIsotopicOriented_iff'

end Published2.Links.OrientedIsotopy
