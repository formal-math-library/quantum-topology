/-
The linearised flow equation of monopole Floer theory in terms of pairs.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.FlowLines

/-!
# The linearised flow on the blow-up and below

Along a trajectory off the boundary of the blow-up the tangent vectors are the variations of the
pairs below.  The linearised flow equation, decay at the ends, regularity of a trajectory and the
dimension of its moduli space are the same on both sides.

## Main definitions

* `FurtherProofs.MonopoleKnot.pairFlow he u q z h`: the linearised equation along a flow line.
* `FurtherProofs.MonopoleKnot.DecaysBetween he u x y h`: decay modulo gauge at the ends.

## Main results

* `FurtherProofs.MonopoleKnot.pushTangent_linearisedFlow`: the linearised equations.
* `FurtherProofs.MonopoleKnot.isRegularWithin_univ_iff`: regularity in terms of pairs.
* `FurtherProofs.MonopoleKnot.hasDimension_iff`: dimensions in terms of pairs.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

section Definitions

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)

/-- The linearised flow equation along the path `z` of pairs: `h ↦ dh/dt + D(grad) h`. -/
def pairFlow (z h : ℝ → MonopoleFloer.Field Y) (t : ℝ) : MonopoleFloer.Field Y :=
  timeDeriv 1 h t + fieldDerivative (gradient he u q) ![h t] (z t)

/-- The smooth path `h` of variations *decays modulo gauge* between the pairs `x` and `y`: at each
end it tends to a gauge direction. -/
def DecaysBetween (x y : MonopoleFloer.Field Y) (h : ℝ → MonopoleFloer.Field Y) : Prop :=
  IsSmoothFamily h ∧
    (∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      TendsToField e atBot h (orbitDirection he u x f)) ∧
    ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ TendsToField e atTop h (orbitDirection he u y f)

end Definitions

/-- The variation below a sum. -/
theorem pushTangent_add {Y : Type*} (c : BlownUp Y) (v w : Tangent Y) :
    pushTangent c (v + w) = pushTangent c v + pushTangent c w := by
  refine Prod.ext rfl ?_
  simp only [pushTangent, Prod.snd_add, Prod.fst_add]
  module

/-- The velocity of the variations below a path of variations along a path in the blow-up. -/
theorem timeDeriv_pushTangent {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {γ : ℝ → BlownUp Y}
    (hγ : IsSmoothTangentPath (coordinates γ)) {v : ℝ → Tangent Y} (hv : IsSmoothTangentPath v)
    (t : ℝ) : timeDeriv 1 (fun t => pushTangent (γ t) (v t)) t =
      pushTangent (γ t) (tangentTimeDeriv v t) +
        (0, (v t).2.1 • (tangentTimeDeriv (coordinates γ) t).2.2 +
          (tangentTimeDeriv (coordinates γ) t).2.1 • (v t).2.2) := by
  have h := contDiff_of_isSmoothFamily hγ.1
  have h' := contDiff_of_isSmoothFamily hv.1
  rw [timeDeriv_one]
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · refine (deriv_pi fun k => ((contDiff_pi.1 (h' y).1 k).differentiable (by simp) t)).trans ?_
    simp [pushTangent, tangentTimeDeriv]
  · have h1 := (((hv.2.differentiable (by simp) t).hasDerivAt.smul
      (((h y).2.differentiable (by simp) t).hasDerivAt)).add
        ((hγ.2.differentiable (by simp) t).hasDerivAt.smul
          (((h' y).2.differentiable (by simp) t).hasDerivAt))).deriv
    refine h1.trans ?_
    simp only [pushTangent, tangentTimeDeriv, coordinates, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply]
    module

/-- The variations below a smooth path of variations form a smooth path. -/
theorem isSmoothFamily_pushTangent {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {γ : ℝ → BlownUp Y}
    (hγ : IsSmoothTangentPath (coordinates γ)) {v : ℝ → Tangent Y} (hv : IsSmoothTangentPath v) :
    IsSmoothFamily fun t => pushTangent (γ t) (v t) :=
  ⟨hv.1.1, ((hv.2.contMDiff.comp contMDiff_fst).smul hγ.1.2).add
    ((hγ.2.contMDiff.comp contMDiff_fst).smul hv.1.2)⟩

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

section Paths

variable {γ : ℝ → BlownUp Y}
  (hγ : IsSmoothTangentPath (coordinates γ)) (hc : ∀ t, IsConfiguration e (γ t))
  (hr : ∀ t, (γ t).radius ≠ 0)

include he hγ hc hr in
/-- The tangent vectors over a smooth path of variations form a smooth path. -/
theorem isTangentAlong_liftTangent {h : ℝ → MonopoleFloer.Field Y} (hh : IsSmoothFamily h) :
    IsTangentAlong e γ fun t => liftTangent e (γ t) (h t) := by
  have h1 : ContDiff ℝ ∞ fun t => ∫ y, ⟪(γ t).spinor y, (h t).2 y⟫ ∂frameVolume e := by
    have h2 := contDiff_fieldInner he
      (z := fun t => ((0, (γ t).spinor) : MonopoleFloer.Field Y)) (w := fun t => (0, (h t).2))
      ⟨contMDiff_const, hγ.1.2⟩ ⟨contMDiff_const, hh.2⟩
    simpa [fieldInner] using h2
  refine ⟨⟨⟨hh.1, ?_⟩, h1⟩, fun t => isTangent_liftTangent he (hc t) (isSmoothField_slice hh t)⟩
  exact ((hγ.2.inv hr).contMDiff.comp contMDiff_fst).smul
    (hh.2.sub ((h1.contMDiff.comp contMDiff_fst).smul hγ.1.2))

variable {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : IsSmoothMap q)
  (hf : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t))

include hγ hc hr hn hq hf in
/-- The linearised flow equation on the blow-up lies over the one for pairs. -/
theorem pushTangent_linearisedFlow {v : ℝ → Tangent Y} (hv : IsTangentAlong e γ v) (t : ℝ) :
    pushTangent (γ t) (linearisedFlow he u q γ v t) =
      pairFlow he u q (fun t => (γ t).blowDown) (fun t => pushTangent (γ t) (v t)) t := by
  rw [linearisedFlow, pushTangent_add, pairFlow, timeDeriv_pushTangent hγ hv.1, hf,
    ← pushTangent_hessian hn hq (hc t).1 (hr t) (hv.2 t).1, add_assoc]
  refine congrArg (_ + ·) ?_
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_add, Prod.snd_neg, Prod.fst_neg]
    module

include hγ hc hr hn hq hf in
/-- The linearised flow equation has tangent values. -/
theorem isTangent_linearisedFlow {v : ℝ → Tangent Y} (hv : IsTangentAlong e γ v) (t : ℝ) :
    Continuous (linearisedFlow he u q γ v t).2.2 ∧
      ∫ y, ⟪(γ t).spinor y, (linearisedFlow he u q γ v t).2.2 y⟫ ∂frameVolume e = 0 := by
  have h1 := isSmoothField_slice (isSmoothFamily_timeDeriv hv.1.1 1) t
  have h2 := isSmoothField_hessian hn hq (hc t).1 (hr t) (hv.2 t).1
  have h3 := integral_inner_hessian hn hq (hc t).1 (hr t) (hv.2 t).1 (hc t).2.2 (hv.2 t).2
  rw [timeDeriv_one] at h1
  refine ⟨h1.2.continuous.add h2.2.continuous, ?_⟩
  have h4 := hasDerivAt_fieldInner_path he
    (z := fun t => ((0, (γ t).spinor) : MonopoleFloer.Field Y)) (w := fun t => (0, (v t).2.2))
      ⟨contMDiff_const, hγ.1.2⟩ ⟨contMDiff_const, hv.1.1.2⟩ t
  have h5 : (fun s => fieldInner e ((0, (γ s).spinor) : MonopoleFloer.Field Y)
      (0, (v s).2.2)) = fun _ => 0 := funext fun s => by
    simpa [fieldInner] using (hv.2 s).2
  rw [h5] at h4
  have h6 := h4.unique (hasDerivAt_const t (0 : ℝ))
  have h7 : ∀ y, deriv (fun s => (γ s).spinor y) t =
      rate he u q (γ t) • (γ t).spinor y - spinorGradient he u q (γ t) y := fun y => by
    refine (congrFun (congrArg (fun w : Tangent Y => w.2.2) (hf t)) y).trans ?_
    simp [blownGradient]
  have hS := (contMDiff_spinorGradient hn hq (hc t).1 (hr t)).continuous
  have hφ := (hc t).1.2.continuous
  have hη := (hv.2 t).1.2.continuous
  have i1 : Integrable (fun y => ⟪(γ t).spinor y, (v t).2.2 y⟫) (frameVolume e) :=
    integrable_frameVolume he (hφ.inner hη)
  have i2 : Integrable (fun y => ⟪(v t).2.2 y, spinorGradient he u q (γ t) y⟫) (frameVolume e) :=
    integrable_frameVolume he (hη.inner hS)
  have i3 : Integrable (fun y => ⟪(γ t).spinor y, deriv (fun s => (v s).2.2 y) t⟫)
    (frameVolume e) := integrable_frameVolume he (hφ.inner h1.2.continuous)
  have i4 : Integrable (fun y => ⟪(γ t).spinor y, (hessian he u q (γ t) (v t)).2.2 y⟫)
    (frameVolume e) := integrable_frameVolume he (hφ.inner h2.2.continuous)
  simp only [timeDeriv_one, fieldInner, h7, inner_sub_left, real_inner_smul_left] at h6
  simp only [linearisedFlow, tangentTimeDeriv, Prod.snd_add, Pi.add_apply, inner_add_right]
  rw [integral_add i3 i4, h3]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_mul,
    real_inner_comm ((v t).2.2 _) (spinorGradient he u q (γ t) _)] at h6
  rw [integral_sub (i1.const_mul _) i2, integral_const_mul, (hv.2 t).2] at h6
  linarith

section Ends

variable {l : Filter ℝ} {c : BlownUp Y}

omit [MeasurableSpace Y] [BorelSpace Y] in
include he in
/-- Variations below variations that converge. -/
theorem tendsToField_pushTangent (hs : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor))
    (hs' : IsSmoothField (c.form, c.spinor)) (h : TendsToPoint e l γ c) {v : ℝ → Tangent Y}
    {w : Tangent Y} (hv : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (v t).2.2)
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ w.2.2) (h' : TendsToTangent e l v w) :
    TendsToField e l (fun t => pushTangent (γ t) (v t)) (pushTangent c w) := by
  have hsmul : ∀ (r : ℝ) {a : Y → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ a →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (r • a) := fun r a ha =>
    (r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp ha
  exact ⟨h'.1, tendsSmoothly_add he (fun t => hsmul _ (hs t).2) (fun t => hsmul _ (hv t))
    (hsmul _ hs'.2) (hsmul _ hw) (tendsSmoothly_smul he (fun t => (hs t).2) hs'.2 h'.2.1 h.2.2)
      (tendsSmoothly_smul he hv hw h.2.1 h'.2.2)⟩

include he in
/-- Tangent vectors over variations that converge. -/
theorem tendsToTangent_liftTangent [l.IsCountablyGenerated]
    (hs : ∀ t, IsSmoothField ((γ t).form, (γ t).spinor)) (hs' : IsSmoothField (c.form, c.spinor))
    (hr : c.radius ≠ 0) (h : TendsToPoint e l γ c) {k : ℝ → MonopoleFloer.Field Y}
    {k₀ : MonopoleFloer.Field Y} (hk : ∀ t, IsSmoothField (k t)) (hk₀ : IsSmoothField k₀)
    (h' : TendsToField e l k k₀) :
    TendsToTangent e l (fun t => liftTangent e (γ t) (k t)) (liftTangent e c k₀) := by
  have hsmul : ∀ (r : ℝ) {a : Y → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ a →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (r • a) := fun r a ha =>
    (r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp ha
  have h1 := tendsto_integral_inner he (fun t => (hs t).2.continuous)
    (fun t => (hk t).2.continuous) hs'.2.continuous hk₀.2.continuous h.2.2 h'.2
  refine ⟨h'.1, h1, ?_⟩
  have h2 := tendsSmoothly_smul he (fun t => (hs t).2) hs'.2 h1.neg h.2.2
  have h3 := tendsSmoothly_add he (fun t => (hk t).2) (fun t => hsmul _ (hs t).2) hk₀.2
    (hsmul _ hs'.2) h'.2 h2
  have h4 := tendsSmoothly_smul he (fun t => (hk t).2.add (hsmul _ (hs t).2))
    (hk₀.2.add (hsmul _ hs'.2)) (h.2.1.inv₀ hr) h3
  simpa only [liftTangent, neg_smul, ← sub_eq_add_neg] using h4

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
include hn in
/-- The infinitesimal gauge transformations of a smooth point of the blow-up are smooth. -/
theorem isSmoothField_gaugeDirection (hs : IsSmoothField (c.form, c.spinor)) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    IsSmoothField ((gaugeDirection (e := e) he u c f).1, (gaugeDirection (e := e) he u c f).2.2) :=
  ⟨contMDiff_pi_space.2 fun k => contMDiff_const.mul (contMDiff_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he k) hf),
    hf.smul (contMDiff_spinorSMul hn contMDiff_const hs.2)⟩

include hc hr hn in
/-- At an end a path of variations tends to a gauge direction exactly when the tangent vectors over
it do. -/
theorem exists_tendsToTangent_iff [l.NeBot] [l.IsCountablyGenerated] (hc₀ : IsConfiguration e c)
    (hr₀ : c.radius ≠ 0) (hl : TendsToPoint e l γ c) {h : ℝ → MonopoleFloer.Field Y}
    (hh : ∀ t, IsSmoothField (h t)) :
    (∃ c' w, TendsToPoint e l γ c' ∧ IsOrbitTangent he u c' w ∧
        TendsToTangent e l (fun t => liftTangent e (γ t) (h t)) w) ↔
      ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
        TendsToField e l h (orbitDirection he u c.blowDown f) := by
  have hg := fun f hf => isSmoothField_gaugeDirection he hn hc₀.1 (f := f) hf
  have hs := fun t => (hc t).1
  constructor
  · rintro ⟨c', w, h1, ⟨f, hf, rfl⟩, h2⟩
    obtain rfl : c' = c := BlownUp.ext
      (funext fun y => tendsto_nhds_unique (tendsto_of_tendsSmoothly h1.1 y)
        (tendsto_of_tendsSmoothly hl.1 y)) (tendsto_nhds_unique h1.2.1 hl.2.1)
      (funext fun y => tendsto_nhds_unique (tendsto_of_tendsSmoothly h1.2.2 y)
        (tendsto_of_tendsSmoothly hl.2.2 y))
    have h3 := tendsToField_pushTangent he hs hc₀.1 hl
      (fun t => (isTangent_liftTangent he (hc t) (hh t)).1.2) (hg f hf).2 h2
    simp only [pushTangent_liftTangent (hr _), pushTangent_gaugeDirection] at h3
    exact ⟨f, hf, h3⟩
  · rintro ⟨f, hf, h1⟩
    refine ⟨c, _, hl, ⟨f, hf, rfl⟩, ?_⟩
    have h2 : IsSmoothField (orbitDirection he u c.blowDown f) := by
      rw [← pushTangent_gaugeDirection]
      exact isSmoothField_pushTangent hc₀.1 (hg f hf)
    rw [← liftTangent_pushTangent he hc₀ hr₀ (hg f hf).2.continuous
      (integral_inner_gaugeDirection c f), pushTangent_gaugeDirection]
    exact tendsToTangent_liftTangent he hs hc₀.1 hr₀ hl hh h2 h1

include he in
/-- Sums of variations tangent to the blow-up are tangent to it. -/
theorem isTangent_add_smul (hc : IsConfiguration e c) {v w : Tangent Y} (hv : IsTangent e c v)
    (hw : IsTangent e c w) (r : ℝ) : IsTangent e c (v + r • w) := by
  refine ⟨⟨hv.1.1.add ((r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hw.1.1),
    hv.1.2.add ((r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hw.1.2)⟩, ?_⟩
  have i1 : Integrable (fun y => ⟪c.spinor y, v.2.2 y⟫) (frameVolume e) :=
    integrable_frameVolume he (hc.1.2.continuous.inner hv.1.2.continuous)
  have i2 : Integrable (fun y => ⟪c.spinor y, w.2.2 y⟫) (frameVolume e) :=
    integrable_frameVolume he (hc.1.2.continuous.inner hw.1.2.continuous)
  simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, inner_add_right,
    real_inner_smul_right]
  rw [integral_add i1 (i2.const_mul _), integral_const_mul, hv.2, hw.2]
  simp

include he hn in
/-- Linear combinations of tangent variations modulo gauge, on the blow-up and below. -/
theorem eq_sum_add_gaugeDirection_iff (hc₀ : IsConfiguration e c) (hr₀ : c.radius ≠ 0) {n : ℕ}
    {v : Fin n → Tangent Y} {w : Tangent Y} (hv : ∀ i, IsTangent e c (v i)) (hw : IsTangent e c w)
    (a : Fin n → ℝ) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    w = ∑ i, a i • v i + gaugeDirection (e := e) he u c f ↔
      pushTangent c w = ∑ i, a i • pushTangent c (v i) + orbitDirection he u c.blowDown f := by
  let P : Tangent Y →ₗ[ℝ] MonopoleFloer.Field Y :=
    { toFun := pushTangent c
      map_add' := pushTangent_add c
      map_smul' := fun r v => Prod.ext rfl (by
        simp only [pushTangent, Prod.smul_snd, Prod.smul_fst, RingHom.id_apply]
        module) }
  have hP : pushTangent c (∑ i, a i • v i + gaugeDirection (e := e) he u c f) =
      ∑ i, a i • pushTangent c (v i) + orbitDirection he u c.blowDown f := by
    rw [pushTangent_add, pushTangent_gaugeDirection]
    exact congrArg (· + _) ((map_sum P _ _).trans (Finset.sum_congr rfl fun i _ => map_smul P _ _))
  have hsum : IsTangent e c (∑ i, a i • v i + gaugeDirection (e := e) he u c f) := by
    have h1 : IsTangent e c (gaugeDirection (e := e) he u c f) :=
      ⟨isSmoothField_gaugeDirection he hn hc₀.1 hf, integral_inner_gaugeDirection c f⟩
    rw [add_comm]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using h1
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, add_comm (a i • v i), ← add_assoc]
      exact isTangent_add_smul he hc₀ ih (hv i) (a i)
  refine ⟨fun h => h ▸ hP, fun h => ?_⟩
  rw [← liftTangent_pushTangent he hc₀ hr₀ hw.1.2.continuous hw.2, h, ← hP,
    liftTangent_pushTangent he hc₀ hr₀ hsum.1.2.continuous hsum.2]

end Ends

end Paths

section FlowLines

variable {he} [T2Space Y] {u : (x : Y) → TangentSpace (𝓡 3) x}
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y} (hz : IsFlowLine he u q x y z)
  (hx : IsMonopole he u q x) (hy : IsMonopole he u q y)

include hu hu0 hq hz hx hy in
/-- The path on the blow-up over a flow line between monopoles. -/
theorem IsFlowLine.blowUp_path :
    IsSmoothTangentPath (coordinates fun t => blowUp e (z t)) ∧
      (∀ t, IsConfiguration e (blowUp e (z t))) ∧ (∀ t, (blowUp e (z t)).radius ≠ 0) ∧
      (∀ t, tangentTimeDeriv (coordinates fun t => blowUp e (z t)) t =
        -blownGradient he u q (blowUp e (z t))) ∧ ∀ t, (blowUp e (z t)).blowDown = z t := by
  have h0 := hz.spinor_ne_zero hu hu0 hq hx.spinor_ne_zero
  have hs := isSmoothField_slice hz.smooth
  have h := isTrajectory_blowUp hu hu0 hq hz hx hy ⟨hx.isCriticalPoint, rfl⟩
    ⟨hy.isCriticalPoint, rfl⟩
  exact ⟨h.1, h.2.1, fun t => (isConfiguration_blowUp he (hs t) (h0 t)).2.ne', h.2.2.1,
    fun t => blowDown_blowUp he (hs t) (h0 t)⟩

include hu hu0 hq hz hx hy in
/-- Decay on the blow-up is decay below. -/
theorem isDecaying_liftTangent_iff {h : ℝ → MonopoleFloer.Field Y} (hh : IsSmoothFamily h) :
    IsDecaying he u (fun t => blowUp e (z t)) (fun t => liftTangent e (blowUp e (z t)) (h t)) ↔
      DecaysBetween he u x y h := by
  obtain ⟨hγ, hc, hr, -, -⟩ := hz.blowUp_path hu hu0 hq hx hy
  have hn := contMDiff_direction he u hu hu0
  have hs := isSmoothField_slice hh
  have hzs := isSmoothField_slice hz.smooth
  have hcx := isConfiguration_blowUp he hx.smooth hx.spinor_ne_zero
  have hcy := isConfiguration_blowUp he hy.smooth hy.spinor_ne_zero
  rw [IsDecaying, DecaysBetween, and_iff_right (isTangentAlong_liftTangent he hγ hc hr hh),
    and_iff_right hh, exists_tendsToTangent_iff he hc hr hn hcx.1 hcx.2.ne'
      (tendsToPoint_blowUp he hzs hx.smooth hx.spinor_ne_zero hz.tendsto_atBot) hs,
    exists_tendsToTangent_iff he hc hr hn hcy.1 hcy.2.ne'
      (tendsToPoint_blowUp he hzs hy.smooth hy.spinor_ne_zero hz.tendsto_atTop) hs,
    blowDown_blowUp he hx.smooth hx.spinor_ne_zero, blowDown_blowUp he hy.smooth hy.spinor_ne_zero]

include hu hu0 hq hz hx hy in
/-- The variations below a decaying path decay, with the linearised equation below it. -/
theorem decaysBetween_pushTangent {v : ℝ → Tangent Y}
    (hv : IsDecaying he u (fun t => blowUp e (z t)) v) :
    DecaysBetween he u x y (fun t => pushTangent (blowUp e (z t)) (v t)) ∧
      pairFlow he u q z (fun t => pushTangent (blowUp e (z t)) (v t)) = fun t =>
        pushTangent (blowUp e (z t)) (linearisedFlow he u q (fun t => blowUp e (z t)) v t) := by
  obtain ⟨hγ, hc, hr, hf, hz'⟩ := hz.blowUp_path hu hu0 hq hx hy
  have h1 := pushTangent_linearisedFlow he hγ hc hr (contMDiff_direction he u hu hu0) hq.smooth hf
    hv.1
  have h2 : ∀ t, liftTangent e (blowUp e (z t)) (pushTangent (blowUp e (z t)) (v t)) = v t :=
    fun t => liftTangent_pushTangent he (hc t) (hr t) (hv.1.2 t).1.2.continuous (hv.1.2 t).2
  simp only [hz'] at h1
  exact ⟨(isDecaying_liftTangent_iff hu hu0 hq hz hx hy
    (isSmoothFamily_pushTangent hγ hv.1.1)).1 (by simpa only [h2] using hv),
    funext fun t => (h1 t).symm⟩

include hu hu0 hq hz hx hy in
/-- The tangent vectors over a decaying path of variations decay, with the linearised equation over
it. -/
theorem isDecaying_liftTangent {h : ℝ → MonopoleFloer.Field Y} (hh : DecaysBetween he u x y h) :
    IsDecaying he u (fun t => blowUp e (z t)) (fun t => liftTangent e (blowUp e (z t)) (h t)) ∧
      linearisedFlow he u q (fun t => blowUp e (z t))
          (fun t => liftTangent e (blowUp e (z t)) (h t)) =
        fun t => liftTangent e (blowUp e (z t)) (pairFlow he u q z h t) := by
  obtain ⟨hγ, hc, hr, hf, hz'⟩ := hz.blowUp_path hu hu0 hq hx hy
  have hn := contMDiff_direction he u hu hu0
  have h1 := isTangentAlong_liftTangent he hγ hc hr hh.1
  refine ⟨(isDecaying_liftTangent_iff hu hu0 hq hz hx hy hh.1).2 hh, funext fun t => ?_⟩
  have h3 := isTangent_linearisedFlow he hγ hc hr hn hq.smooth hf h1 t
  have h4 := pushTangent_linearisedFlow he hγ hc hr hn hq.smooth hf h1 t
  simp only [pushTangent_liftTangent (hr _), hz'] at h4
  rw [← h4, liftTangent_pushTangent he (hc t) (hr t) h3.1 h3.2]

include hu hu0 hq hz hx hy in
/-- **Regularity in terms of pairs.** -/
theorem isRegularWithin_univ_iff :
    IsRegularWithin he u q univ (fun t => blowUp e (z t)) ↔
      ∀ k : ℝ → MonopoleFloer.Field Y, IsSmoothFamily k → (∃ R : ℝ, ∀ t, R ≤ |t| → k t = 0) →
        ∃ h, DecaysBetween he u x y h ∧ pairFlow he u q z h = k := by
  obtain ⟨hγ, hc, hr, -, -⟩ := hz.blowUp_path hu hu0 hq hx hy
  constructor
  · rintro H k hk ⟨R, hR⟩
    obtain ⟨v, -, hv, h1⟩ := H _ trivial (isTangentAlong_liftTangent he hγ hc hr hk)
      ⟨R, fun t ht => by simp [hR t ht, liftTangent]⟩
    obtain ⟨h2, h3⟩ := decaysBetween_pushTangent hu hu0 hq hz hx hy hv
    exact ⟨_, h2, h3.trans (by simp only [h1, pushTangent_liftTangent (hr _)])⟩
  · rintro H w - hw ⟨R, hR⟩
    obtain ⟨h, h1, h2⟩ := H (fun t => pushTangent (blowUp e (z t)) (w t))
      (isSmoothFamily_pushTangent hγ hw.1) ⟨R, fun t ht => by simp [hR t ht, pushTangent]⟩
    obtain ⟨h3, h4⟩ := isDecaying_liftTangent hu hu0 hq hz hx hy h1
    refine ⟨_, trivial, h3, h4.trans (funext fun t => ?_)⟩
    rw [h2, liftTangent_pushTangent he (hc t) (hr t) (hw.2 t).1.2.continuous (hw.2 t).2]

include hu hu0 hq hz hx hy in
/-- **The dimension of a moduli space in terms of pairs.** -/
theorem hasDimension_iff (n : ℕ) :
    HasDimension he u q (fun t => blowUp e (z t)) n ↔
      ∃ v : Fin n → ℝ → MonopoleFloer.Field Y,
        (∀ i, DecaysBetween he u x y (v i) ∧ pairFlow he u q z (v i) = 0) ∧
        ∀ w, DecaysBetween he u x y w → pairFlow he u q z w = 0 →
          ∃! a : Fin n → ℝ, ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
            ∀ t, w t = ∑ i, a i • v i t + orbitDirection he u (z t) f := by
  obtain ⟨hγ, hc, hr, -, hz'⟩ := hz.blowUp_path hu hu0 hq hx hy
  set γ : ℝ → BlownUp Y := fun t => blowUp e (z t) with hγ'
  -- the solutions on the blow-up and below
  have hA : ∀ v, IsDecaying he u γ v → linearisedFlow he u q γ v = 0 →
      DecaysBetween he u x y (fun t => pushTangent (γ t) (v t)) ∧
        pairFlow he u q z (fun t => pushTangent (γ t) (v t)) = 0 := fun v hv h0 => by
    have h := decaysBetween_pushTangent hu hu0 hq hz hx hy hv
    exact ⟨h.1, h.2.trans (funext fun t => by simp [← hγ', h0, pushTangent])⟩
  have hB : ∀ h, DecaysBetween he u x y h → pairFlow he u q z h = 0 →
      IsDecaying he u γ (fun t => liftTangent e (γ t) (h t)) ∧
        linearisedFlow he u q γ (fun t => liftTangent e (γ t) (h t)) = 0 := fun h hh h0 => by
    have h := isDecaying_liftTangent hu hu0 hq hz hx hy hh
    exact ⟨h.1, h.2.trans (funext fun t => by simp [h0, liftTangent])⟩
  have key : ∀ (v : Fin n → ℝ → Tangent Y) (w : ℝ → Tangent Y), (∀ i, IsTangentAlong e γ (v i)) →
      IsTangentAlong e γ w → ((∃! a : Fin n → ℝ, ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
          ∀ t, w t = ∑ i, a i • v i t + gaugeDirection (e := e) he u (γ t) f) ↔
        ∃! a : Fin n → ℝ, ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
          ∀ t, pushTangent (γ t) (w t) = ∑ i, a i • pushTangent (γ t) (v i t) +
            orbitDirection he u (z t) f) := fun v w hv hw =>
    existsUnique_congr fun a => exists_congr fun f => and_congr_right fun hf =>
      forall_congr' fun t => by
        rw [eq_sum_add_gaugeDirection_iff he (contMDiff_direction he u hu hu0) (hc t) (hr t)
          (fun i => (hv i).2 t) (hw.2 t) a hf, hz' t]
  have hp : ∀ t h, pushTangent (γ t) (liftTangent e (γ t) h) = h := fun t =>
    pushTangent_liftTangent (hr t)
  constructor
  · rintro ⟨v, hv, H⟩
    refine ⟨fun i t => pushTangent (γ t) (v i t), fun i => hA _ (hv i).2.1 (hv i).2.2,
      fun w hw hw0 => ?_⟩
    obtain ⟨h1, h2⟩ := hB w hw hw0
    have h3 := (key v _ (fun i => (hv i).2.1.1) h1.1).1 (H _ trivial h1 h2)
    simpa only [hp] using h3
  · rintro ⟨v, hv, H⟩
    have h1 := fun i => hB (v i) (hv i).1 (hv i).2
    refine ⟨fun i t => liftTangent e (γ t) (v i t), fun i => ⟨trivial, h1 i⟩,
      fun w _ hw hw0 => (key _ w (fun i => (h1 i).1.1) hw.1).2 ?_⟩
    obtain ⟨h2, h3⟩ := hA w hw hw0
    simpa only [hp] using H _ h2 h3

end FlowLines

end FurtherProofs.MonopoleKnot
