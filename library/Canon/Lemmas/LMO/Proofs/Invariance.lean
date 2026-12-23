/-
The series of Le, Murakami and Ohtsuki is an invariant of closed oriented 3-manifolds.
-/
import Canon.Lemmas.Links2.Proofs.LMO.Invariant

/-!
# The series `Ω(M)` depends on the oriented manifold alone

Le, Murakami and Ohtsuki compute `Ω(M)` from a framed link on which surgery gives `M`, and prove
that all such links give the same series.

## Main results

* `LMO.omegaSeries_eq`: the series is an invariant of oriented manifolds.
* `LMO.existsUnique_isValue`: every connected closed oriented 3-manifold has exactly one value.
-/

open scoped Manifold

namespace LMO

/-- **The series `Ω(M)` does not depend on the link.**  Let surgery on `L` give `M` and surgery on
`L'` give `M'`.  If an orientation-preserving diffeomorphism carries `M` to `M'`, then the series
that are computed from `L` and from `L'` are equal. -/
theorem omegaSeries_eq {M M' : BordismB.ClosedOrientedManifold 3}
    (h : M.orientation.Diffeomorphic M'.orientation) {k k' : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k'}
    (hL : L.toLink.IsMorse) (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation)
    (hL' : L'.toLink.IsMorse) (hM' : Kirby.IsSurgery L'.toSphere M'.carrier M'.orientation) :
    omegaSeries M L hL hM = omegaSeries M' L' hL' hM' := by
  have : ConnectedSpace M'.toOther.carrier := hM'.connectedSpace
  obtain ⟨F, hF⟩ := M'.toOther.exists_isSurgeryPresentation_of_connected
  obtain ⟨z, hz⟩ := Canon.ClosedOrientedManifold.exists_isLMOInvariant hF
  have key := @baseChange_ofTrivalentParts_eq_omegaSeries
    (@isIotaValue_iotaClass_modifiedIntegral) M' z hz
  exact (key hL (hM.of_diffeomorphic h)).symm.trans (key hL' hM')

/-- **Every connected closed oriented 3-manifold has exactly one value** of the invariant of Le,
Murakami and Ohtsuki. -/
theorem existsUnique_isValue (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃! z, IsValue M z := by
  have : ConnectedSpace M.toOther.carrier := ‹ConnectedSpace M.carrier›
  obtain ⟨F, hF⟩ := M.toOther.exists_isSurgeryPresentation_of_connected
  obtain ⟨z, hz⟩ := Canon.ClosedOrientedManifold.exists_isLMOInvariant hF
  obtain ⟨k, L, hL, hM, h⟩ := (Published2.Links.LMO.isValue_iff M _).2 ⟨z, hz, rfl⟩
  refine ⟨_, ⟨k, L, hL, hM, rfl⟩, ?_⟩
  rintro _ ⟨k', L', hL', hM', rfl⟩
  exact omegaSeries_eq ⟨.refl _ _ _, M.orientation.preserves_diffeomorph_refl⟩ hL' hM' hL hM

end LMO
