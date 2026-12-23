/-
Two handles of a pair of handlebodies in the other order.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.HandleSquares
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.LiftedCuts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ModelTransport
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SecondCuts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.BodySurgeries

/-!
# Two handles in the other order

Two handles are attached to a pair of handlebodies. The circle of the first one and a dual circle
can be moved off the feet of the second one, so the handles can also be attached in the other order.

## Main results

* `FurtherProofs.FloerNaturality.BodyPair.exists_sum_sum`.
-/

open Set Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {K : Cut F}

/-- A circle with a dual circle on the surface after surgery is moved off the two new points. -/
private theorem Cut.Dual.exists_moved {L : Cut K.base} (d : L.Dual) :
    ∃ (g : Diffeo K.base K.base) (L₁ : Cut K.base) (h : Diffeo L.base L₁.base) (d₁ : L₁.Dual),
      g.IsTrivial ∧ L.Induces L₁ g h ∧ g '' d.curve.range = d₁.curve.range ∧
        Disjoint K.cap.centres L₁.curve.range ∧ Disjoint K.cap.centres d₁.curve.range := by
  obtain ⟨e⟩ := K.nonempty_dual
  have hC : IsClosed (L.curve.range ∪ d.curve.range) :=
    L.curve.isCompact_range.isClosed.union d.curve.isCompact_range.isClosed
  have hd : Dense (L.curve.range ∪ d.curve.range)ᶜ := by
    rw [compl_union]
    exact (dense_compl_range_curve L.curve).inter_of_isOpen_left (dense_compl_range_curve d.curve)
      L.curve.isCompact_range.isClosed.isOpen_compl
  obtain ⟨k, hk, hkC⟩ := e.exists_diffeo_disjoint_arc hC hd
  have hr := L.curve.range_mapDiffeomorph k.toDiffeomorph
  have hc : IsConnected (k '' L.curve.range)ᶜ := by
    have h : (k '' L.curve.range)ᶜ = k '' L.curve.rangeᶜ :=
      (image_compl_eq k.toDiffeomorph.bijective).symm
    exact h ▸ L.isConnected.image _ k.toDiffeomorph.continuous.continuousOn
  let L₁ : Cut K.base := ⟨L.curve.mapDiffeomorph k.toDiffeomorph, fun h => by
    rw [hr] at h
    obtain ⟨x, hx, h⟩ := h
    exact L.notMem (k.toDiffeomorph.injective (h.trans k.map_point.symm) ▸ hx), hr ▸ hc,
    (L.curve.mapDiffeomorph k.toDiffeomorph).nonempty_cutAndCap.some⟩
  have hL₁ : k '' L.curve.range = L₁.curve.range := hr.symm
  have hoff : Disjoint K.cap.centres L₁.curve.range :=
    (hkC.mono (hL₁ ▸ image_mono subset_union_left) subset_union_left).symm
  obtain ⟨f, h, hf, hfU, hh⟩ := Cut.exists_induces k hL₁ (U := K.cap.centresᶜ)
    CutAndCap.isOpen_compl_centres fun x hx hx' => disjoint_left.1 hoff hx' hx
  obtain ⟨d₁, hd₁⟩ := d.exists_image_of_image_curve hh.image_curve
  refine ⟨k.trans f, L₁, h, d₁, (k.isTrivial_of_loops_eq hk).trans hf, hh, hd₁, hoff,
    disjoint_left.2 fun z hz hzd => ?_⟩
  rw [← hd₁] at hzd
  obtain ⟨x, hx, hxz⟩ := hzd
  have hkx : k x = z := f.toDiffeomorph.injective (hxz.trans (hfU z fun h => h hz).symm)
  exact disjoint_left.1 hkC ⟨x, .inr hx, hkx⟩ (.inl hz)

/-- **Two handles in the other order**: the last one becomes the first one. -/
theorem BodyPair.exists_sum_sum {L : Cut K.base} (d : L.Dual) (P : BodyPair L.base) :
    ∃ (K' : Cut F) (e : K'.Dual) (P' : BodyPair K'.base), (P.IsTorsion → P'.IsTorsion) ∧
      (P.sum L).sum K = P'.sum K' ∧ (P.bend L d).sum K = P'.bend K' e := by
  obtain ⟨g, L₁, h, d₁, hg, hh, hd₁, hL, hdK⟩ := d.exists_moved
  obtain ⟨K', r, hK'⟩ := Cut.exists_isAlong_of_disjoint L₁ hL
  obtain ⟨L₂, s, hL₂⟩ := Cut.exists_isAlong hK'.disjoint.symm
    (by rw [union_comm]; exact hK'.isConnected)
  obtain ⟨σ, hσ⟩ := hK'.exists_isSquare hL₂
  obtain ⟨e, he⟩ := Cut.Dual.exists_isCarried_of_disjoint (K := K') hK'.disjoint.symm
    hK'.range_curve d₁ hdK
  have h1 : P.sum L = (P.move h).sum L₁ :=
    (bodyPairs.move_of_isTrivial g hg _).symm.trans (bodyPairs.move_sum hh P)
  have h2 : P.bend L d = (P.move h).bend L₁ d₁ :=
    (bodyPairs.move_of_isTrivial g hg _).symm.trans (bodyPairs.move_bend hh hd₁ P)
  refine ⟨K', e, ((P.move h).move σ).sum L₂, fun hP => ((hP.move h).move σ).sum L₂, ?_, ?_⟩
  · rw [h1]
    exact bodyPairs.sum_sum hσ _
  · have h3 : ((P.move h).move σ).move σ.symm = P.move h := bodyPairs.move_symm_eq rfl
    rw [h2]
    exact (congrArg (fun Q : BodyPair L₁.base => (Q.bend L₁ d₁).sum K) h3).symm.trans
      (bodyPairs.bend_sum hσ.symm he _).symm

end FurtherProofs.FloerNaturality
