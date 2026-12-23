/-
Surfaces after surgery on either of two dual circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ChangeOfCoordinates
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.LiftedHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SurgeryLifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryTheory
import Canon.Lemmas.Topology.PathAvoidBall

/-!
# Crossed cuts

After surgery on either of two circles that are dual to each other a surface is the same: a disc
takes the place of the torus about the two circles.

## Main result

* `FurtherProofs.FloerNaturality.Cut.exists_isCrossed`: the diffeomorphism of the two surfaces.
-/

noncomputable section

open Set Filter Topology Metric Canon FundamentalGroup
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {K : Cut F}

/-- A neighbourhood of a circle and a dual circle which loops can avoid after surgery. -/
theorem Cut.Dual.exists_nhds (e : K.Dual) : ∃ U : Set F, IsOpen U ∧ F.point ∉ U ∧
    K.curve.range ∪ e.curve.range ⊆ U ∧ ∀ x : FundamentalGroup K.base K.base.point,
      ∃ (p : Path F.point F.point) (q : Path K.base.point K.base.point), (∀ t, p t ∉ U) ∧
        (∀ t, q t = K.cap.toFun (p t)) ∧ fromPath (.mk q) = x := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) K.base
  have : PathConnectedSpace K.base := .of_locallyPathConnectedSpace
  obtain ⟨s, γ, -, -, hc, hi, -, himg⟩ := e.exists_param
  have hX : ∀ x : K.base, ∃ φ : OpenPartialHomeomorph K.base ℂ, x ∈ φ.source := fun x =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph, by simp⟩
  have hwe : K.base.point ∉ e.arc := by
    rintro (h | ⟨x, ⟨hx, hxK⟩, h⟩)
    · exact K.cap.mapsTo_toFun K.notMem h
    · exact e.notMem (K.cap.leftInvOn.injOn hxK K.notMem h ▸ hx)
  obtain ⟨f, hf, hfw, -, -, hfγ⟩ := Surface.exists_segmentChart hX hc hi
    (isOpen_compl_singleton (x := K.base.point)) fun t ht h =>
      hwe (himg ▸ mem_singleton_iff.1 h ▸ mem_image_of_mem γ ht)
  have harc : e.arc ⊆ f '' ball 0 2 := himg ▸ hfγ ▸ image_mono (by
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2.trans_lt one_lt_two)
  have hO : IsOpen (f '' ball 0 2) := hf.isOpenMap _ isOpen_ball
  refine ⟨{x | x ∈ K.curve.range ∨ K.cap.toFun x ∈ f '' ball 0 2}, ?_, ?_, ?_, fun x => ?_⟩
  · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    by_cases hxK : x ∈ K.curve.range
    · filter_upwards [eventually_toFun_mem
        (fun z hz => hO.mem_nhds (harc (.inl hz))) hxK] with y hy
      exact or_iff_not_imp_left.2 hy
    · exact mem_of_superset ((SimpleClosedCurve.CutAndCap.contMDiffAt_toFun hxK).continuousAt
        (hO.mem_nhds (hx.resolve_left hxK))) fun y hy => .inr hy
  · rintro (h | ⟨z, -, hz⟩)
    exacts [K.notMem h, hfw (mem_range_self z) hz]
  · rintro x (hx | hx)
    · exact .inl hx
    · exact or_iff_not_imp_left.2 fun h => harc (.inr ⟨x, ⟨hx, h⟩, rfl⟩)
  · obtain ⟨q₀, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
    have hw : K.base.point ∉ f '' closedBall 0 2 := fun ⟨z, _, hz⟩ => hfw (mem_range_self z) hz
    obtain ⟨q, hq, h⟩ := q₀.exists_homotopic_forall_notMem_image_closedBall (by simp) hf zero_le_two
      hw hw
    have hq' : ∀ t, q t ∉ f '' ball 0 2 := fun t ht => hq t (image_mono ball_subset_closedBall ht)
    have hqc : ∀ t, q t ∉ K.cap.centres := fun t ht => hq' t (harc (.inl ht))
    obtain ⟨p, hp⟩ := K.exists_preimage q hqc
    have hwp : F.point = K.cap.invFun K.base.point := (K.cap.leftInvOn K.notMem).symm
    have hpq : ∀ t, q t = K.cap.toFun (p t) := fun t => by rw [hp, K.cap.rightInvOn (hqc t)]
    refine ⟨p.cast hwp hwp, q, fun t => ?_, hpq, (Path.Homotopic.Quotient.eq.2 h).symm⟩
    rintro (ht | ht)
    · exact K.cap.mapsTo_invFun (hqc t) (hp t ▸ ht)
    · exact hq' t (hpq t ▸ ht)

/-- **Surgery on either of two dual circles** gives the same surface. -/
theorem Cut.exists_isCrossed (K L : Cut F) (ht : K.curve.IsTransverse L.curve)
    (hx : ∃ x, K.curve.range ∩ L.curve.range = {x}) :
    ∃ θ : Diffeo K.base L.base, K.IsCrossed L θ := by
  obtain ⟨U, hU, hw, hKU, hloop⟩ := Cut.Dual.exists_nhds (K := K) ⟨L.curve, L.notMem, ht, hx⟩
  have hx' : ∃ x, L.curve.range ∩ K.curve.range = {x} := inter_comm _ _ ▸ hx
  -- the diffeomorphism
  obtain ⟨T, hT, hTU, hTK⟩ := isTwistEquivalentIn_of_ncard_eq_one F.surface.orientation hU
    (subset_union_left.trans hKU) (subset_union_right.trans hKU) ht (ncard_eq_one.2 hx)
  obtain ⟨S, hS, hl, hr⟩ := hT.exists_inverse
  let g : Diffeo F F := ⟨⟨⟨T, S, hl, hr⟩, hT.contMDiff, hS.contMDiff⟩, hT.preservesOrientation _,
    hTU hw⟩
  obtain ⟨k, θ, -, hk, hθ⟩ := Cut.exists_induces (K := K) (K' := L) g hTK hU
    (subset_union_right.trans hKU)
  -- its action on loops
  obtain ⟨ρ, hρ, hρK⟩ := Cut.Dual.exists_lifts (K := L) ⟨K.curve, K.notMem, ht.symm, hx'⟩
    (MonoidHom.id _)
  obtain ⟨φ, hφ⟩ := K.exists_lifts hρK
  have key : θ.loops = φ := by
    refine MonoidHom.ext fun x => ?_
    obtain ⟨p, q, hp, hq, rfl⟩ := hloop x
    have hpK : ∀ t, p t ∉ K.curve.range := fun t h => hp t (hKU (.inl h))
    have hpL : ∀ t, p t ∉ L.curve.range := fun t h => hp t (hKU (.inr h))
    rw [← hφ.apply_eq p q hpK hq, hρ.apply_eq p (L.loop p hpL) hpL fun _ => rfl]
    refine θ.loops_eq fun t => ?_
    rw [hq, hθ.apply_toFun _ (hpK t)]
    exact congrArg L.cap.toFun ((congrArg k (hTU (hp t))).trans (hk _ (hp t))).symm
  refine ⟨θ, ht, hx, fun {p q q'} hp hq hq' => ?_⟩
  rw [key, ← hφ.apply_eq p q (fun t h => hp t (.inl h)) hq]
  exact hρ.apply_eq p q' (fun t h => hp t (.inr h)) hq'

end FurtherProofs.FloerNaturality

end
