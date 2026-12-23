/-
The maps of state spaces induced by decorated cobordisms.
-/
import Canon.Bridge.Proofs.CGP.State.Functor.Maps
import Canon.Bridge.Proofs.CGP.State.Translation

/-!
# State spaces of decorated surfaces and their maps

In the proofs the vector space of a decorated surface is the universal construction of a pairing of
the decorated cobordisms to the empty surface with those from it.  It is the official vector space,
class by class, and a decorated cobordism induces the same map of both.

The level `r` is at least `2` and not divisible by `4`, as in the source.

## Main results

* `Published2.Links.StateMap.stateSpaceEquiv`, `Published2.Links.StateMap.stateSpaceEquiv_of`: the
  isomorphism of the vector spaces and its value on the class of a cobordism.
* `Published2.Links.StateMap.isStateMap_iff`: the induced maps agree.
-/

noncomputable section

open CGP
open scoped Manifold ContDiff

namespace Published2.Links.StateMap

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {P : Canon.StatePairing r}
  (hP : Canon.IsStatePairing P) (hr : ¬ 4 ∣ r) {E S T : DecoratedSurface r}

/-- The official vector space of a decorated surface is the state space of the proofs. -/
def stateSpaceEquiv (S : DecoratedSurface r) :
    StateSpace r S ≃ₗ[ℂ] Canon.decoratedStateSpace P S.toOther :=
  ((isMonoidalTranslation_toOther hr).exists_equiv hP hr S).choose

/-- The isomorphism of the vector spaces takes the class of a decorated cobordism from a surface
without points to the class of the same cobordism. -/
theorem stateSpaceEquiv_of [IsEmpty E.surface.carrier] (W : DecoratedCobordism E S) :
    stateSpaceEquiv hP hr S (StateSpace.of W) =
      Canon.universalSpace.vector (P S.toOther) W.toOther.changeEmptyIn :=
  ((isMonoidalTranslation_toOther hr).exists_equiv hP hr S).choose_spec E W

/-- **Induced maps.**  A linear map is the map that a decorated cobordism induces in the official
sense exactly when it is the map of state spaces that the same cobordism induces in the proofs. -/
theorem isStateMap_iff {M : DecoratedCobordism S T} {f : StateSpace r S →ₗ[ℂ] StateSpace r T} :
    IsStateMap M f ↔ Canon.IsStateSpaceMap P M.toOther ((stateSpaceEquiv hP hr T).toLinearMap ∘ₗ
      f ∘ₗ (stateSpaceEquiv hP hr S).symm.toLinearMap) := by
  have hF := (isMonoidalTranslation_toOther (r := r) hr).toIsTranslation
  constructor
  · intro hf
    obtain ⟨g, hg⟩ := hP.exists_isStateSpaceMap_of_not_dvd hr M.toOther
    have h := hF.comp_eq_of_isStateMap hP hr (fun _ _ => stateSpaceEquiv_of hP hr)
      (fun _ _ => stateSpaceEquiv_of hP hr) hf hg
    rwa [← LinearMap.comp_assoc, h, LinearMap.comp_assoc, LinearEquiv.comp_symm, LinearMap.comp_id]
  · intro hf
    have h := hF.isStateMap_conj (fun _ _ => stateSpaceEquiv_of hP hr)
      (fun _ _ => stateSpaceEquiv_of hP hr) hf
    convert h
    ext x
    simp

end Published2.Links.StateMap
