/-
The map of state spaces of a decorated cobordism in the proofs and the official one.
-/
import Canon.Bridge.Proofs.CGP.State.Product.InducedMap
import Canon.CGP.TqftMap
import Canon.Lemmas.Links2.Proofs.CGP.StateMap
import Canon.Lemmas.Links2.Proofs.DecoratedCobordism.DisjointUnion

/-!
# The map of a decorated cobordism

At a level not divisible by `4` the proofs choose the linear map that a decorated cobordism induces
between the state spaces.  It is the official map `tqftMap` under the isomorphism of the official
vector spaces with these state spaces.

## Main statements

* `Published2.Links.StateMap.inducedMap_toOther`: the map of an official decorated cobordism.
* `Published2.Links.StateMap.exists_inducedMap_eq`: all cobordisms of the proofs are covered.
-/

noncomputable section

open CGP

namespace Published2.Links.StateMap

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {P : Canon.StatePairing r}
  (hP : Canon.IsStatePairing P) (hr : ¬ 4 ∣ r) {S T : DecoratedSurface r}

/-- The map that the proofs attach to a decorated cobordism is the official one, for every official
decorated cobordism. -/
theorem inducedMap_toOther (M : DecoratedCobordism S T) :
    hP.inducedMap hr M.toOther = (stateSpaceEquiv hP hr T).toLinearMap ∘ₗ
      tqftMap M ∘ₗ (stateSpaceEquiv hP hr S).symm.toLinearMap :=
  Canon.IsStatePairing.isStateSpaceMap_unique (Canon.DecoratedCobordism.isDiffeomorphic_refl _)
    (hP.isStateSpaceMap_inducedMap hr _) ((isStateMap_iff hP hr).1 (isStateMap_tqftMap M))

/-- Every decorated cobordism of the proofs between official surfaces is diffeomorphic to an
official one, and the map attached to it is the official map of the latter. -/
theorem exists_inducedMap_eq (K : Canon.DecoratedCobordism S.toOther T.toOther) :
    ∃ M : DecoratedCobordism S T, K.IsDiffeomorphic M.toOther ∧
      hP.inducedMap hr K = (stateSpaceEquiv hP hr T).toLinearMap ∘ₗ
        tqftMap M ∘ₗ (stateSpaceEquiv hP hr S).symm.toLinearMap := by
  obtain ⟨M, hM⟩ := DecoratedCobordism.exists_isDiffeomorphic_toOther K
  exact ⟨M, hM, (hP.inducedMap_congr hr hM).trans (inducedMap_toOther hP hr M)⟩

end Published2.Links.StateMap
