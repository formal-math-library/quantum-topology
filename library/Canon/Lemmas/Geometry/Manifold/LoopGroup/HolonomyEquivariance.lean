import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicAction

/-!
# Equivariance of the transport and the structure equation of the logarithmic derivative

The right logarithmic derivative is a cocycle for the adjoint action, with differential at the
unit the derivative of the velocity.  The transport at every time is equivariant, the based loops
act freely on the connections and their orbits are the fibres of the holonomy, which is onto a
connected group.

## Main results

* `LieGroup.SobolevLoop.rightLogDeriv_mul`: the structure equation.
* `LieGroup.SobolevLoop.mfderiv_rightLogDeriv_one`: the differential at the unit.
* `LieGroup.loopHolonomy_gaugeAction_apply`: equivariance at every time.
* `LieGroup.loopHolonomy_eq_iff`, `LieGroup.eq_one_of_gaugeAction_eq`,
  `LieGroup.surjective_loopHolonomy`: the bundle of the holonomy.
-/

open Filter Function Topology SobolevCircle Set LoopGauge
open scoped ContDiff Manifold Matrix.Norms.L2Operator

noncomputable section

set_option maxSynthPendingDepth 3

namespace LieGroup

open ChartCalculus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

namespace SobolevLoop

/-- The gauge transform of the zero connection is minus the logarithmic derivative. -/
theorem gaugeAction_zero (γ : SobolevLoop E G s) : γ.gaugeAction 0 = -γ.rightLogDeriv := by
  rw [gaugeAction, map_zero, zero_sub]

/-- **The structure equation**: `(γ δ)' (γ δ)⁻¹ = γ' γ⁻¹ + Ad γ (δ' δ⁻¹)`. -/
theorem rightLogDeriv_mul (γ δ : SobolevLoop E G s) :
    (γ * δ).rightLogDeriv = γ.rightLogDeriv +
      Vec.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hs.out (LoopGauge.abs_sub_one_le hs.out)
        (γ.comp (adjointMap E) contMDiff_adjointMap) δ.rightLogDeriv := by
  have h := gaugeAction_mul γ δ 0
  rw [gaugeAction_zero, gaugeAction_zero, gaugeAction, map_neg, ← neg_add', neg_inj] at h
  rw [h, add_comm]

/-- The logarithmic derivative of the inverse. -/
theorem rightLogDeriv_inv (γ : SobolevLoop E G s) :
    γ⁻¹.rightLogDeriv =
      -Vec.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hs.out (LoopGauge.abs_sub_one_le hs.out)
        (γ⁻¹.comp (adjointMap E) contMDiff_adjointMap) γ.rightLogDeriv := by
  have h := rightLogDeriv_mul γ⁻¹ γ
  have h1 := gaugeAction_zero (E := E) (G := G) (s := s) 1
  rw [gaugeAction_one, zero_eq_neg] at h1
  rw [inv_mul_cancel, h1] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- A loop with one value has logarithmic derivative zero. -/
theorem rightLogDeriv_of_forall_eq {γ : SobolevLoop E G s} {g : G} (h : ∀ x, γ x = g) :
    γ.rightLogDeriv = 0 :=
  ((existsUnique_isRightLogDeriv γ).choose_spec.2 0 fun V _ _ _ f hf => by
    have hc : γ.comp f hf = Vec.const (1 : ℝ) (f g) :=
      Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => by simp [h]
    rw [map_zero, hc, Vec.deriv_const _ hs.out (LoopGauge.abs_sub_one_le hs.out)]).symm

/-- A constant factor on the left acts by its adjoint action. -/
theorem rightLogDeriv_mul_of_forall_eq_left {γ : SobolevLoop E G s} {g : G} (h : ∀ x, γ x = g)
    (δ : SobolevLoop E G s) :
    (γ * δ).rightLogDeriv = Vec.map (adjointMap E g) δ.rightLogDeriv := by
  rw [rightLogDeriv_mul, rightLogDeriv_of_forall_eq h, zero_add]
  refine congrFun (Vec.eq_of_forall_incl (ContinuousLinearMap.continuous _)
    (Vec.map (adjointMap E g)).continuous (sub_le_self s zero_le_one) fun c => ?_) δ.rightLogDeriv
  rw [← Vec.incl_bilin _ hs.out (LoopGauge.abs_sub_one_le hs.out) (LoopGauge.abs_self_le hs.out),
    ← Vec.incl_map]
  exact congrArg _ (Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => by simp [h])

/-- A constant factor on the right does not matter. -/
theorem rightLogDeriv_mul_of_forall_eq_right (γ : SobolevLoop E G s) {δ : SobolevLoop E G s}
    {g : G} (h : ∀ x, δ x = g) : (γ * δ).rightLogDeriv = γ.rightLogDeriv := by
  rw [rightLogDeriv_mul, rightLogDeriv_of_forall_eq h, map_zero, add_zero]

/-- **The differential at the unit** of the logarithmic derivative is the derivative of the
velocity. -/
theorem mfderiv_rightLogDeriv_one
    (ξ : TangentSpace 𝓘(ℝ, LoopAlgebra E s) (1 : SobolevLoop E G s)) :
    mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopConnection E s)
      (fun γ : SobolevLoop E G s => γ.rightLogDeriv) 1 ξ = Vec.deriv (1 : ℝ) (velocity ξ) := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, hAd⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  obtain ⟨D, hD, hgen⟩ := exists_velocityEquiv (s := s) hι hinj hu h𝔤 he hAd
  have hfun : (fun γ : SobolevLoop E G s => γ.rightLogDeriv) =
      -fun γ : SobolevLoop E G s => γ.gaugeAction 0 := funext fun γ => by
    rw [Pi.neg_apply, gaugeAction_zero, neg_neg]
  refine (toLieVec e (s - 1)).injective ?_
  rw [hfun, mfderiv_neg]
  simp only [toLieVec_apply]
  refine (map_neg (Vec.map (e : E →L[ℝ] 𝔤)) _).trans ?_
  rw [neg_eq_iff_eq_neg]
  refine (hgen 0 ξ).trans ((congrArg (fun w : LoopAlgebra E s =>
    gaugeDirection hs.out (Vec.map (e : E →L[ℝ] 𝔤) 0) (Vec.map (e : E →L[ℝ] 𝔤) w)) (hD ξ)).trans ?_)
  rw [map_zero, ← Vec.deriv_map, gaugeDirection]
  simp only [ContinuousLinearMap.comp_apply, infAct_apply, map_zero, zero_add, zero_sub, map_neg,
    Vec.deriv_map, Vec.map_map]
  rw [show (WittenVolume.proj 𝔤).comp (𝔤.subtypeL.comp (e : E →L[ℝ] 𝔤)) = (e : E →L[ℝ] 𝔤) from
    ContinuousLinearMap.ext fun v => WittenVolume.proj_apply 𝔤 (e v)]

end SobolevLoop

open SobolevLoop

/-- **Equivariance at every time**: `Hol_t (γ • a) = γ 0 Hol_t a (γ t)⁻¹`. -/
theorem loopHolonomy_gaugeAction_apply (γ : SobolevLoop E G s) (a : LoopConnection E s) (t : ℝ) :
    loopHolonomy (γ.gaugeAction a) t =
      γ (0 : AddCircle (1 : ℝ)) * loopHolonomy a t * (γ (t : AddCircle (1 : ℝ)))⁻¹ := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, hAd⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  refine hinj ?_
  rw [map_mul, map_mul, rep_loopHolonomy hι hinj hu h𝔤 he, rep_loopHolonomy hι hinj hu h𝔤 he,
    map_gaugeAction hι hinj hu h𝔤 he hAd,
    transport_actLie hι hinj hu h𝔤 (fun x => ⟨γ x, (vals_comp hs.out γ ι _ x).symm⟩),
    vals_comp, vals_comp, ← star_apply_eq_inv hu]

/-- **The based loops act freely.** -/
theorem eq_one_of_gaugeAction_eq {γ : SobolevLoop E G s} (hγ : γ ∈ basedSubgroup E G s)
    {a : LoopConnection E s} (h : γ.gaugeAction a = a) : γ = 1 :=
  SobolevLoop.ext fun x => QuotientAddGroup.induction_on x fun t => by
    have ht := loopHolonomy_gaugeAction_apply γ a t
    rw [h, show γ (0 : AddCircle (1 : ℝ)) = 1 from hγ, one_mul] at ht
    rw [one_apply]
    exact inv_eq_one.1 (mul_left_cancel (ht.symm.trans (mul_one _).symm))

/-- **The fibres of the holonomy** are the orbits of the based loops. -/
theorem loopHolonomy_eq_iff (a b : LoopConnection E s) :
    (loopHolonomy a 1 : G) = loopHolonomy b 1 ↔
      ∃ γ ∈ basedSubgroup E G s, γ.gaugeAction a = b := by
  refine ⟨fun h => ?_, fun ⟨γ, hγ, h⟩ => ?_⟩
  · obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, hAd⟩ :=
      exists_unitary_lieAlgebra (E := E) (G := G)
    have h' := congrArg ι h
    rw [rep_loopHolonomy hι hinj hu h𝔤 he, rep_loopHolonomy hι hinj hu h𝔤 he] at h'
    obtain ⟨u, hur, hu0, hact⟩ :=
      exists_act_eq_of_transport_eq (T := (1 : ℝ)) hι hu h𝔤 hs.out h'
    obtain ⟨θ, hθ⟩ := exists_homeomorph_basedLoops (E := E) (s := s) hι hinj
    have hγ := hθ (θ.symm ⟨u, hur, hu0⟩)
    rw [θ.apply_symm_apply] at hγ
    refine ⟨_, (θ.symm ⟨u, hur, hu0⟩).2, (toLieVec e _).injective ?_⟩
    rw [toLieVec_apply, toLieVec_apply, map_gaugeAction hι hinj hu h𝔤 he hAd, ← hγ]
    refine (congrArg (Vec.map (WittenVolume.proj 𝔤)) hact).trans ?_
    rw [Vec.map_map]
    exact Vec.map_eq_self (fun Y => WittenVolume.proj_apply 𝔤 Y) _
  · rw [← h, loopHolonomy_gaugeAction_apply, AddCircle.coe_period,
      show γ (0 : AddCircle (1 : ℝ)) = 1 from hγ]
    simp

/-- **The holonomy is onto** a connected group. -/
theorem surjective_loopHolonomy [ConnectedSpace G] :
    Surjective fun a : LoopConnection E s => (loopHolonomy a 1 : G) := fun k => by
  let := gaugeMulAction (E := E) (G := G) (s := s)
  obtain ⟨U, σ, g, hc⟩ := exists_gaugeCover (E := E) (G := G) (s := s)
  obtain ⟨i, hi⟩ := hc.exists_mem k
  exact ⟨σ i k, hc.hol_section i k hi⟩

end LieGroup

end
