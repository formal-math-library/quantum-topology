/-
Trajectories on the blow-up between irreducible critical points are the flow lines of pairs.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Continuation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SmoothLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Tangent

/-!
# Flow lines of pairs

A trajectory of monopole Floer theory that has an irreducible limit stays off the boundary of the
blow-up, and the pairs below it form a flow line of the perturbed gradient.  Every flow line of
pairs with such limits arises in this way.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsFlowLine he u q x y z`: the flow lines from `x` to `y`.

## Main results

* `FurtherProofs.MonopoleKnot.IsFlowLine.spinor_ne_zero`: their spinors never vanish.
* `FurtherProofs.MonopoleKnot.isFlowLine_blowDown`: the pairs below a trajectory.
* `FurtherProofs.MonopoleKnot.isTrajectory_blowUp`: the trajectory over a flow line.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)

variable (e) in
/-- The pairs `z t` tend to `x` along `l`, smoothly along the manifold. -/
def TendsToField (l : Filter ℝ) (z : ℝ → MonopoleFloer.Field Y) (x : MonopoleFloer.Field Y) :
    Prop :=
  TendsSmoothly e l (fun t => (z t).1) x.1 ∧ TendsSmoothly e l (fun t => (z t).2) x.2

/-- A *flow line* from the pair `x` to the pair `y`: a smooth path `z` of pairs with
`dz/dt = -grad` that tends to `x` at `-∞` and to `y` at `+∞`. -/
structure IsFlowLine (x y : MonopoleFloer.Field Y) (z : ℝ → MonopoleFloer.Field Y) : Prop where
  smooth : IsSmoothFamily z
  flow : ∀ t, timeDeriv 1 z t = -gradient he u q (z t)
  tendsto_atBot : TendsToField e atBot z x
  tendsto_atTop : TendsToField e atTop z y

variable {he u q}

/-- The velocity of the pairs below a path in the blow-up. -/
theorem timeDeriv_blowDown {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {γ : ℝ → BlownUp Y}
    (hγ : IsSmoothTangentPath (coordinates γ)) (t : ℝ) :
    timeDeriv 1 (fun t => (γ t).blowDown) t =
      pushTangent (γ t) (tangentTimeDeriv (coordinates γ) t) := by
  have h := contDiff_of_isSmoothFamily hγ.1
  rw [timeDeriv_one]
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · exact deriv_pi fun k => ((contDiff_pi.1 (h y).1 k).differentiable (by simp) t)
  · have h1 := ((hγ.2.differentiable (by simp) t).hasDerivAt.smul
      (((h y).2.differentiable (by simp) t).hasDerivAt)).deriv
    refine h1.trans ?_
    simp only [pushTangent, tangentTimeDeriv, coordinates, Pi.add_apply, Pi.smul_apply]
    abel

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq in
/-- The vector field on the blow-up lies over the gradient, also on the boundary. -/
theorem pushTangent_blownGradient_of_isTame {c : BlownUp Y}
    (hc : IsSmoothField (c.form, c.spinor)) :
    pushTangent c (blownGradient he u q c) = gradient he u q c.blowDown := by
  by_cases hr : c.radius = 0
  · have h1 : c.blowDown = (c.form, 0) := by simp [BlownUp.blowDown, hr]
    have h2 := apply_snd_eq_zero hq hu0 (contMDiff_direction he u hu hu0) hc.1
    have h3 : diracOperator he u c.form 0 = 0 := funext fun y => by
      simpa using diracOperator_smul (he := he) (u := u) c.form 0
        (φ := (0 : Y → ℍ[ℝ])) contMDiff_const y
    refine Prod.ext rfl (funext fun y => ?_)
    simp [pushTangent, blownGradient, hr, h1, gradient, h2, h3]
  · exact pushTangent_blownGradient hr hc.2

include hu hu0 hq in
/-- The pair below a critical point is stationary. -/
theorem isStationary_blowDown {c : BlownUp Y} (hc : IsCriticalPoint he u q c) :
    IsStationary he u q c.blowDown where
  smooth := ⟨hc.1.1.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.1.2⟩
  gradient_eq_zero := by
    rw [← pushTangent_blownGradient_of_isTame hu hu0 hq hc.1.1, hc.2]
    exact Prod.ext rfl (by simp [pushTangent])

include hu hu0 hq in
/-- **The spinor of a flow line with an irreducible limit never vanishes.** -/
theorem IsFlowLine.spinor_ne_zero {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsFlowLine he u q x y z) (hx : x.2 ≠ 0) (t : ℝ) : (z t).2 ≠ 0 := fun h => hx <| by
  have h1 := spinor_eq_zero_of_flow he hu hu0 hq hz.smooth hz.flow h
  refine funext fun p => tendsto_nhds_unique (tendsto_of_tendsSmoothly hz.tendsto_atBot.2 p) ?_
  simp [h1]

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] in
/-- The pairs below points of the blow-up that converge. -/
theorem tendsToField_blowDown (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {l : Filter ℝ} {γ : ℝ → BlownUp Y} {c : BlownUp Y}
    (hγ : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor)) (hc : IsSmoothField (c.form, c.spinor))
    (h : TendsToPoint e l γ c) : TendsToField e l (fun t => (γ t).blowDown) c.blowDown :=
  ⟨h.1, tendsSmoothly_smul he (fun t => (hγ t).2) hc.2 h.2.1 h.2.2⟩

omit [T2Space Y] in
/-- The points of the blow-up over pairs that converge to an irreducible pair. -/
theorem tendsToPoint_blowUp (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {l : Filter ℝ} [l.IsCountablyGenerated] {z : ℝ → MonopoleFloer.Field Y}
    {x : MonopoleFloer.Field Y} (hz : ∀ t, IsSmoothField (z t)) (hx : IsSmoothField x)
    (h0 : x.2 ≠ 0) (h : TendsToField e l z x) :
    TendsToPoint e l (fun t => blowUp e (z t)) (blowUp e x) := by
  have h1 := tendsto_integral_inner he (fun t => (hz t).2.continuous) (fun t => (hz t).2.continuous)
    hx.2.continuous hx.2.continuous h.2 h.2
  simp only [real_inner_self_eq_norm_sq] at h1
  have h2 := (Real.continuous_sqrt.tendsto _).comp h1
  have h3 := (Real.sqrt_pos.2 (integral_norm_sq_pos he hx.2.continuous h0)).ne'
  exact ⟨h.1, h2, tendsSmoothly_smul he (fun t => (hz t).2) hx.2 (h2.inv₀ h3) h.2⟩

include hu hu0 hq in
/-- **The pairs below a trajectory form a flow line.** -/
theorem isFlowLine_blowDown {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (h : IsTrajectory he u q a b γ) {c c' : BlownUp Y} (hc : IsConfiguration e c)
    (hc' : IsConfiguration e c') (h1 : TendsToPoint e atBot γ c)
    (h2 : TendsToPoint e atTop γ c') :
    IsFlowLine he u q c.blowDown c'.blowDown fun t => (γ t).blowDown where
  smooth := ⟨h.1.1.1, (h.1.2.contMDiff.comp contMDiff_fst).smul h.1.1.2⟩
  flow t := by
    rw [timeDeriv_blowDown h.1, h.2.2.1 t,
      ← pushTangent_blownGradient_of_isTame hu hu0 hq (h.2.1 t).1]
    refine Prod.ext rfl ?_
    simp [pushTangent, neg_add_rev, add_comm]
  tendsto_atBot := tendsToField_blowDown he (fun t => (h.2.1 t).1) hc.1 h1
  tendsto_atTop := tendsToField_blowDown he (fun t => (h.2.1 t).1) hc'.1 h2

include hu hu0 hq in
/-- **A trajectory with an irreducible limit stays off the boundary.** -/
theorem radius_pos_of_isTrajectory {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (h : IsTrajectory he u q a b γ) {c : BlownUp Y} (hc : IsConfiguration e c)
    (hr : c.radius ≠ 0) (h1 : TendsToPoint e atBot γ c) (t : ℝ) : 0 < (γ t).radius := by
  obtain ⟨c', ⟨hc', -⟩, h2⟩ := h.2.2.2.2
  have h3 := (isFlowLine_blowDown hu hu0 hq h hc hc'.1 h1 h2).spinor_ne_zero hu hu0 hq
    (smul_ne_zero hr (MonopoleKnot.spinor_ne_zero hc)) t
  exact (h.2.1 t).2.1.lt_of_ne fun h0 => h3 (by simp [BlownUp.blowDown, ← h0])

omit [T2Space Y] in
/-- The points over a smooth path of pairs without zeros of the spinor form a smooth path. -/
theorem isSmoothTangentPath_blowUp (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (h0 : ∀ t, (z t).2 ≠ 0) :
    IsSmoothTangentPath (coordinates fun t => blowUp e (z t)) := by
  have hpos : ∀ t, 0 < ∫ y, ‖(z t).2 y‖ ^ 2 ∂frameVolume e := fun t =>
    integral_norm_sq_pos he (isSmoothField_slice hz t).2.continuous (h0 t)
  have h1 : ContDiff ℝ ∞ fun t => ∫ y, ‖(z t).2 y‖ ^ 2 ∂frameVolume e := by
    have hw : IsSmoothFamily fun t => ((0, (z t).2) : MonopoleFloer.Field Y) :=
      ⟨contMDiff_const, hz.2⟩
    simpa [fieldInner] using contDiff_fieldInner he hw hw
  have h2 : ContDiff ℝ ∞ fun t => √(∫ y, ‖(z t).2 y‖ ^ 2 ∂frameVolume e) :=
    h1.sqrt fun t => (hpos t).ne'
  exact ⟨⟨hz.1, ((h2.inv fun t => (Real.sqrt_pos.2 (hpos t)).ne').contMDiff.comp
    contMDiff_fst).smul hz.2⟩, h2⟩

omit [T2Space Y] in
/-- The velocity of a path in the blow-up is tangent to it. -/
theorem isTangent_tangentTimeDeriv
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {γ : ℝ → BlownUp Y}
    (hγ : IsSmoothTangentPath (coordinates γ)) (hc : ∀ t, IsConfiguration e (γ t)) (t : ℝ) :
    IsTangent e (γ t) (tangentTimeDeriv (coordinates γ) t) := by
  have h1 := isSmoothField_slice (isSmoothFamily_timeDeriv hγ.1 1) t
  rw [timeDeriv_one] at h1
  refine ⟨⟨h1.1.congr fun y => ?_, h1.2⟩, ?_⟩
  · exact (deriv_pi fun k => ((contDiff_pi.1 (contDiff_of_isSmoothFamily hγ.1 y).1 k).differentiable
      (by simp) t)).symm
  · have hw : IsSmoothFamily fun t => ((0, (γ t).spinor) : MonopoleFloer.Field Y) :=
      ⟨contMDiff_const, hγ.1.2⟩
    have h2 : (fun s => fieldInner e ((0, (γ s).spinor) : MonopoleFloer.Field Y)
        (0, (γ s).spinor)) = fun _ => 1 := funext fun s => by
      simpa [fieldInner] using (hc s).2.2
    have h3 := hasDerivAt_fieldInner_path he hw hw t
    rw [h2] at h3
    have h4 := h3.unique (hasDerivAt_const t (1 : ℝ))
    simp only [timeDeriv_one, fieldInner, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero, real_inner_comm] at h4
    simp only [tangentTimeDeriv, coordinates]
    linarith

omit [T2Space Y] in
/-- Off the boundary the vector field on the blow-up is tangent to it. -/
theorem isTangent_neg_blownGradient
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : IsSmoothMap q) {c : BlownUp Y}
    (hc : IsConfiguration e c) (hr : c.radius ≠ 0) :
    IsTangent e c (-blownGradient he u q c) := by
  have hx : IsSmoothField c.blowDown :=
    ⟨hc.1.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2⟩
  have h1 := contMDiff_spinorGradient hn hq hc.1 hr
  refine ⟨⟨(isSmoothField_apply (isSmoothMap_gradient hn hq) hx).1.neg,
    (h1.sub ((rate he u q c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2)).neg⟩, ?_⟩
  have i1 : Integrable (fun y => ⟪c.spinor y, spinorGradient he u q c y⟫) (frameVolume e) :=
    integrable_frameVolume he (hc.1.2.continuous.inner h1.continuous)
  have i2 : Integrable (fun y => ‖c.spinor y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hc.1.2.continuous.norm.pow 2)
  have h2 : ∀ y, ⟪c.spinor y, (-blownGradient he u q c).2.2 y⟫ =
      rate he u q c * ‖c.spinor y‖ ^ 2 - ⟪c.spinor y, spinorGradient he u q c y⟫ := fun y => by
    simp [blownGradient, inner_sub_right, real_inner_smul_right]
  simp_rw [h2]
  rw [integral_sub (i2.const_mul _) i1, integral_const_mul, hc.2.2, mul_one]
  exact sub_self _

include hu hu0 hq in
/-- **The points over a flow line form a trajectory.** -/
theorem isTrajectory_blowUp {a b : CriticalClass he u q} {x y : MonopoleFloer.Field Y}
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsFlowLine he u q x y z) (hx : IsMonopole he u q x)
    (hy : IsMonopole he u q y) (ha : a.IsRepresentedBy he u q (blowUp e x))
    (hb : b.IsRepresentedBy he u q (blowUp e y)) :
    IsTrajectory he u q a b fun t => blowUp e (z t) := by
  have h0 := hz.spinor_ne_zero hu hu0 hq hx.spinor_ne_zero
  have hs := isSmoothTangentPath_blowUp he hz.smooth h0
  have hzs := isSmoothField_slice hz.smooth
  have hc := fun t => isConfiguration_blowUp he (hzs t) (h0 t)
  refine ⟨hs, fun t => (hc t).1, fun t => ?_,
    ⟨_, ha, tendsToPoint_blowUp he hzs hx.smooth hx.spinor_ne_zero hz.tendsto_atBot⟩,
    ⟨_, hb, tendsToPoint_blowUp he hzs hy.smooth hy.spinor_ne_zero hz.tendsto_atTop⟩⟩
  set γ : ℝ → BlownUp Y := fun t => blowUp e (z t) with hγ
  have hr := (hc t).2.ne'
  -- both sides are tangent to the blow-up and lie over the same variation
  have h1 := isTangent_tangentTimeDeriv he hs (fun t => (hc t).1) t
  have h2 := isTangent_neg_blownGradient (contMDiff_direction he u hu hu0) hq.smooth (hc t).1 hr
  have h3 : pushTangent (γ t) (tangentTimeDeriv (coordinates γ) t) =
      pushTangent (γ t) (-blownGradient he u q (γ t)) := by
    have h4 : (fun t => (γ t).blowDown) = z := funext fun t => blowDown_blowUp he (hzs t) (h0 t)
    rw [← timeDeriv_blowDown hs, h4, hz.flow, ← congrFun h4 t,
      ← pushTangent_blownGradient hr (hc t).1.1.2]
    refine Prod.ext rfl ?_
    simp [pushTangent, add_comm]
    rfl
  rw [← liftTangent_pushTangent he (hc t).1 hr h1.1.2.continuous h1.2, h3,
    liftTangent_pushTangent he (hc t).1 hr h2.1.2.continuous h2.2]

end FurtherProofs.MonopoleKnot
