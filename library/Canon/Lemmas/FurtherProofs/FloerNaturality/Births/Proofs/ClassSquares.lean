/-
Classes of maps to the circle under surgery on two circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ClassLifts

/-!
# Classes of maps to the circle under surgery on two circles

A class of maps to the circle on the surface without two disjoint circles lifts to one and the same
class of the surface in both orders.

## Main definitions

* `FurtherProofs.FloerNaturality.BasedSurface.Diffeo.pullback`: classes under a diffeomorphism.

## Main results

* `FurtherProofs.FloerNaturality.Cut.IsSquare.exists_liftsClass`: lifts over two circles.
-/

noncomputable section

open Set Filter Topology Canon Bruschlinsky
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- The classes of maps to the circle under a diffeomorphism. -/
def BasedSurface.Diffeo.pullback {F F' : BasedSurface} (g : Diffeo F F') : H1 F' →ₗ[ℤ] H1 F :=
  Bruschlinsky.pullback ⟨g, g.toDiffeomorph.continuous⟩

namespace Cut

variable {F : BasedSurface}

/-- A map to the circle that is one near all points that are new after two surgeries is a map of the
old surface. -/
private theorem exists_comp_comp (K : Cut F) (L : Cut K.base) {A : Set F}
    (hA : Disjoint K.curve.range A) (hL : K.cap.toFun '' A = L.curve.range) {u : C(L.base, Circle)}
    (hu : ∀ z, (∀ x ∉ K.curve.range ∪ A, L.cap.toFun (K.cap.toFun x) ≠ z) → ∀ᶠ y in 𝓝 z, u y = 1) :
    ∃ (u₁ : C(K.base, Circle)) (u' : C(F, Circle)), L.LiftsClass (cls u) (cls u₁) ∧
      K.LiftsClass (cls u₁) (cls u') ∧ (∀ x ∈ K.curve.range ∪ A, u' x = 1) ∧
        ∀ x ∉ K.curve.range ∪ A, u' x = u (L.cap.toFun (K.cap.toFun x)) := by
  have hoff : ∀ x ∉ K.curve.range ∪ A, K.cap.toFun x ∉ L.curve.range := fun x hx h => by
    obtain ⟨y, hy, hyx⟩ := hL ▸ h
    exact hx (.inr (K.cap.leftInvOn.injOn (disjoint_right.1 hA hy) (fun h => hx (.inl h)) hyx ▸ hy))
  have hcentre : ∀ z ∈ K.cap.centres, z ∉ L.curve.range := fun z hz h => by
    obtain ⟨y, hy, rfl⟩ := hL ▸ h
    exact K.cap.mapsTo_toFun (disjoint_right.1 hA hy) hz
  obtain ⟨u₁, h₁, h₁'⟩ := L.exists_comp_toFun (u := u) fun z hz => hu z fun x hx h =>
    L.cap.mapsTo_toFun (hoff x hx) (h ▸ hz)
  obtain ⟨u', h, h'⟩ := K.exists_comp_toFun (u := u₁) fun z hz => by
    have hz' := hu (L.cap.toFun z) fun x hx h => K.cap.mapsTo_toFun (fun h => hx (.inl h))
      (L.cap.leftInvOn.injOn (hoff x hx) (hcentre z hz) h ▸ hz)
    filter_upwards [(SimpleClosedCurve.CutAndCap.contMDiffAt_toFun
      (hcentre z hz)).continuousAt.eventually hz',
      L.curve.isCompact_range.isClosed.isOpen_compl.mem_nhds (hcentre z hz)] with y hy hy'
    rw [h₁' y hy', hy]
  refine ⟨u₁, u', ⟨u, u₁, rfl, rfl, h₁'⟩, ⟨u₁, u', rfl, rfl, h'⟩, fun x hx => ?_, fun x hx => ?_⟩
  · rcases hx with hx | hx
    · exact h x hx
    · exact (h' x (disjoint_right.1 hA hx)).trans (h₁ _ (hL ▸ mem_image_of_mem _ hx))
  · rw [h' x fun h => hx (.inl h), h₁' _ (hoff x hx)]

/-- **Classes and surgery on two circles**: a class of the surface without two circles lifts to one
and the same class in both orders. -/
theorem IsSquare.exists_liftsClass {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
    {h : Diffeo L'.base L.base} (hK : K.IsSquare K' L' L h) (κ : H1 L.base) :
    ∃ κ₁ κ₂ κ', L'.LiftsClass (h.pullback κ) κ₁ ∧ K.LiftsClass κ₁ κ' ∧ L.LiftsClass κ κ₂ ∧
      K'.LiftsClass κ₂ κ' := by
  obtain ⟨u, rfl⟩ := cls_surjective κ
  obtain ⟨v, hv, hv1⟩ := exists_eventually_eq_one_of_finite u
    (S := {z | ∀ x ∉ K'.curve.range ∪ K.curve.range, L.cap.toFun (K'.cap.toFun x) ≠ z}) (by
      refine (L.cap.finite_centres.union (K'.cap.finite_centres.image L.cap.toFun)).subset
        fun z hz => or_iff_not_imp_left.2 fun h => ?_
      have hy := L.cap.mapsTo_invFun h
      by_contra h'
      have hx : L.cap.invFun z ∉ K'.cap.centres := fun hy' => h' ⟨_, hy', L.cap.rightInvOn h⟩
      refine hz (K'.cap.invFun (L.cap.invFun z)) (fun hx' => hx'.elim (K'.cap.mapsTo_invFun hx)
        fun hx' => hy ?_) ?_
      · rw [← hK.image_curve]
        exact ⟨_, hx', K'.cap.rightInvOn hx⟩
      · rw [K'.cap.rightInvOn hx, L.cap.rightInvOn h])
  rw [← hv]
  obtain ⟨v₂, v', h₂, h₂', h₂1, h₂v⟩ := K'.exists_comp_comp L hK.disjoint.symm hK.image_curve hv1
  obtain ⟨v₁, w', h₁, h₁', h₁1, h₁v⟩ := K.exists_comp_comp L' hK.disjoint hK.image_curve'
    (u := v.comp ⟨h, h.toDiffeomorph.continuous⟩) fun z hz => by
      refine h.toDiffeomorph.continuous.continuousAt.eventually (hv1 (h z) fun x hx hxz => ?_)
      rw [union_comm] at hx
      exact hz x hx (h.toDiffeomorph.injective ((hK.apply_toFun x hx).trans hxz))
  obtain rfl : w' = v' := ContinuousMap.ext fun x => by
    by_cases hx : x ∈ K.curve.range ∪ K'.curve.range
    · rw [h₁1 x hx, h₂1 x (union_comm _ _ ▸ hx)]
    · rw [h₁v x hx, h₂v x (union_comm _ _ ▸ hx)]
      exact congrArg v (hK.apply_toFun x hx)
  exact ⟨_, _, _, h₁, h₁', h₂, h₂'⟩

end Cut

end FurtherProofs.FloerNaturality

end
