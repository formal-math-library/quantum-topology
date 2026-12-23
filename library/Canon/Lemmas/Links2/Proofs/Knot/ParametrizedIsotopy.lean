import Canon.Bridge.Proofs.Manifold.Isotopy
import Canon.Lemmas.Teichmuller.Penner.IsotopyEnds
import Canon.Published2.MapIsotopy

/-!
# Ambient isotopy of parametrised knots

The proofs call two parametrised knots ambient isotopic when an isotopy of the space whose inverse
stages are continuous too carries the one parametrisation to the other. In every space whose inverse
stages are continuous by themselves, so in every manifold, this is the official relation
`Published2.MapIsotopy.AmbientlyIsotopicRel`, relative to no point.

## Main results

* `Published2.Links.ParametrizedIsotopy.areAmbientIsotopicParametrized_iff`: the two relations agree
  in locally compact, locally connected Hausdorff spaces.
* `Published2.Links.ParametrizedIsotopy.areAmbientIsotopicParametrized_iff_of_compactSpace`: the
  same in compact Hausdorff spaces.
* `Published2.Links.ParametrizedIsotopy.ambientlyIsotopicRel`: one direction in every space.
-/

open scoped unitInterval

namespace Published2.Links.ParametrizedIsotopy

variable {X : Type*} [TopologicalSpace X] {γ γ' : Circle → X}

/-- In every space, parametrised knots that are ambient isotopic in the sense of the proofs are
officially ambiently isotopic. -/
theorem ambientlyIsotopicRel (h : Canon.AreAmbientIsotopicParametrized γ γ') :
    MapIsotopy.AmbientlyIsotopicRel ∅ γ γ' := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨H, hH, h0, h1⟩ := Canon.exists_family_of_isotopicB hg.isotopicB
  exact ⟨H, hH, Homeomorph.ext h0, fun _ _ hz => hz.elim, funext fun z => (h1 _).trans (he z)⟩

/-- If the inverse stages of every isotopy of the space are continuous in the time and the point
together, officially ambiently isotopic knots are ambient isotopic in the sense of the proofs. -/
private theorem of_ambientlyIsotopicRel (hX : ∀ H : I → X ≃ₜ X,
    (Continuous fun p : I × X => H p.1 p.2) → Continuous fun p : I × X => (H p.1).symm p.2)
    (h : MapIsotopy.AmbientlyIsotopicRel ∅ γ γ') : Canon.AreAmbientIsotopicParametrized γ γ' := by
  obtain ⟨H, hH, h0, -, h1⟩ := h
  exact ⟨H 1, Canon.areIsotopic_of_family H hH (hX H hH) (fun x => by rw [h0]) fun _ => rfl,
    congrFun h1⟩

/-- **Ambient isotopy of parametrised knots in the sense of the proofs is the official relation**,
for all parametrised knots in a locally compact, locally connected Hausdorff space, for example in
a manifold. -/
theorem areAmbientIsotopicParametrized_iff [T2Space X] [LocallyCompactSpace X]
    [LocallyConnectedSpace X] :
    Canon.AreAmbientIsotopicParametrized γ γ' ↔ MapIsotopy.AmbientlyIsotopicRel ∅ γ γ' :=
  ⟨ambientlyIsotopicRel, of_ambientlyIsotopicRel Teichmuller.continuous_symm_family⟩

/-- The two relations agree for all parametrised knots in a compact Hausdorff space. -/
theorem areAmbientIsotopicParametrized_iff_of_compactSpace [CompactSpace X] [T2Space X] :
    Canon.AreAmbientIsotopicParametrized γ γ' ↔ MapIsotopy.AmbientlyIsotopicRel ∅ γ γ' :=
  ⟨ambientlyIsotopicRel, of_ambientlyIsotopicRel Canon.continuous_symm_family_of_compactSpace⟩

end Published2.Links.ParametrizedIsotopy
