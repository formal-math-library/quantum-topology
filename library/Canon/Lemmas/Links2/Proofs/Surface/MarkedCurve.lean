import Canon.Lemmas.Links2.Proofs.Surface.SimpleElement
import Canon.Lemmas.Links2.Proofs.Topology.LoopRepresents
import Canon.Surface.ConjugacyProblem.Proofs.Model.Curves

/-!
# Curves of a marked surface and simple elements

A curve of a marked closed surface (`NormalSurfaces.Conjugacy.MarkedSurface.Curve`) is, in the
proofs, a class of elements of the surface group, up to conjugation and inversion, that a smooth
simple closed curve carries. These are the classes of the elements that are simple in the official
sense (`Surface.IsSimpleElement`): not trivial and freely homotopic to an embedded circle.

## Main results

* `Published2.Links.MarkedCurve.exists_carries_elementClass_iff`
* `Published2.Links.MarkedCurve.range_val`
-/

open NormalSurfaces.Conjugacy
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)
open scoped Manifold ContDiff

namespace Published2.Links.MarkedCurve

variable {G : ℕ} (M : MarkedSurface G)

/-- A curve of the marked surface that carries the class of an element runs along it, in one of its
two directions. -/
theorem exists_loopRepresents {x : SurfaceGroup G} {γ : Canon.SimpleClosedCurve (𝓡 2) M.carrier}
    (h : M.Carries γ (elementClass x)) :
    x ≠ 1 ∧ ∃ c : Canon.SimpleClosedCurve (𝓡 2) M.carrier,
      Canon.LoopRepresents c.toFun (M.elt x) := by
  obtain ⟨y, hy, he, hrep⟩ := h
  rcases elementClass_eq_iff.1 he with h | h
  · exact ⟨fun hx => hy (isConj_one_left.1 (hx ▸ h)), γ, hrep.of_isConj (M.isConj_elt_iff.2 h)⟩
  · refine ⟨fun hx => hy (isConj_one_left.1 (by simpa [hx] using h)),
      γ.reparam (fun t => -t) ⟨contDiff_neg, fun t => by simp, ⟨-1, .inr rfl, fun t => by
        push_cast
        ring⟩⟩, ?_⟩
    refine (hrep.reverse γ.periodic).of_isConj ?_
    rw [← M.elt_inv]
    exact M.isConj_elt_iff.2 (by simpa using isConj_inv_iff.2 h)

/-- **The class of an element is a curve of the marked surface exactly when the element is simple**,
for all elements of the surface group. -/
theorem exists_carries_elementClass_iff (x : SurfaceGroup G) :
    (∃ γ, M.Carries γ (elementClass x)) ↔ Surface.IsSimpleElement (M.elt x) := by
  constructor
  · rintro ⟨γ, h⟩
    obtain ⟨hx, c, hc⟩ := exists_loopRepresents M h
    obtain ⟨η, hη⟩ := Surface.exists_circleMap_of_periodic c.contMDiff_toFun.continuous c.periodic
    obtain ⟨p, ℓ, hg, hp, hℓ⟩ := FundamentalGroup.representsLoop_iff_exists_homotopic.1
      ((Topology.loopRepresents_iff_representsLoop hη).1 hc)
    refine ⟨fun h1 => hx (M.elt_eq_one_iff.1 h1), p, ℓ, η, hg, hp, hℓ,
      (η.continuous.isClosedEmbedding fun z w h => ?_).isEmbedding⟩
    obtain ⟨s, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
    obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq w
    obtain ⟨m, hm⟩ := c.injective_mod s t (by rw [← hη, ← hη, h])
    exact Circle.exp_eq_exp.2 ⟨-m, by rw [hm]; push_cast; ring⟩
  · intro h
    obtain ⟨hne, p, c, F, hp, hF0, hF1, hF⟩ := (SimpleElement.isSimpleElement_iff _).2 h
    obtain ⟨η, hη⟩ := Surface.exists_circleMap_of_periodic c.contMDiff_toFun.continuous c.periodic
    obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap p
    refine ⟨c, x, fun hx => hne (M.elt_eq_one_iff.2 hx), rfl,
      (Topology.loopRepresents_iff_representsLoop hη).2
        (FundamentalGroup.representsLoop_iff_exists_homotopic.2
          ⟨p, ℓ, hp.symm, fun t => (hℓ t).symm, FundamentalGroup.homotopic_of_square F hF
            (fun t => (hℓ t).trans (hF0 t).symm) fun t => (hη t).trans (hF1 t).symm⟩)⟩

/-- **The curves of a marked surface are the classes of the simple elements.** -/
theorem range_val : Set.range (Subtype.val : M.Curve → ElementClass G) =
    elementClass '' {x | Surface.IsSimpleElement (M.elt x)} := by
  refine Set.ext fun q => ⟨?_, ?_⟩
  · rintro ⟨⟨q, hq⟩, rfl⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact ⟨x, (exists_carries_elementClass_iff M x).1 hq, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨_, (exists_carries_elementClass_iff M x).2 hx⟩, rfl⟩

end Published2.Links.MarkedCurve
