/-
The gradient of the cylinder functions of the axis loops on the flat torus.
-/
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.AxisAverage
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.Profile
import Canon.Lemmas.InstantonFloer.Closed.HolonomyVariation
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity

/-!
# The gradient of an axis function

The cylinder function of the loops along the axis `a` with the function `H` of the trace has at
every connection `A` the gradient whose only component is the `a`-th, `H' (re U) Im U`, where `U`
is the holonomy of the loop along the axis based at the point.

## Main definitions

* `GaugeAnalysis.TorusTrajectory.axisDatum a`: the cylinder data.
* `GaugeAnalysis.TorusTrajectory.traceField`: the map `U ↦ H' (re U) Im U`.
* `GaugeAnalysis.TorusTrajectory.axisHolonomy A a x`: the holonomy based at `x`.

## Main results

* `GaugeAnalysis.TorusTrajectory.grad_axisDatum`: the gradient.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open MeasureTheory Set
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj haar)
open InstantonFloer.Closed

noncomputable section

namespace GaugeAnalysis.TorusTrajectory

/-- The map to the real part. -/
def reMap : ℍ[ℝ] →L[ℝ] ℝ := innerSL ℝ (1 : ℍ[ℝ])

/-- It is the real part. -/
theorem reMap_apply (q : ℍ[ℝ]) : reMap q = q.re := by
  simp [reMap, Quaternion.inner_def]

/-- The cylinder data of the loops along the axis `a`. -/
def axisDatum (a : Fin 3) : CylinderData (FlatTorus 3) where
  l := 1
  q _ τ y := axisLoopMap a (τ, y)
  h w := profileFun (reMap (w 0))
  μ := axisDensity
  contMDiff_q _ := contMDiff_axisLoopMap a
  periodic_q _ y := periodic_axisLoopMap a y
  immersion_q _ τ y _ := injective_mfderiv_axisLoopMap a (τ, y)
  base_q := ⟨1, one_pos, fun j j' τ y _ _ => rfl⟩
  contDiff_h := contDiff_profileFun.comp (reMap.contDiff.comp (contDiff_apply ℝ ℍ[ℝ] 0))
  invariant_h g w hg := by
    have hg' : g.re ^ 2 + g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2 = 1 := by
      rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hg, one_mul]
    simp only [reMap_apply]
    congr 1
    simp
    linear_combination (w 0).re * hg'
  contDiff_μ := contDiff_axisDensity
  nonneg_μ := axisDensity_nonneg
  support_μ := ⟨3 / 4, by norm_num, fun _ hy => axisDensity_eq_zero hy⟩
  integral_μ := integral_axisDensity

/-- The map `U ↦ H' (re U) Im U`. -/
def traceField (q : ℍ[ℝ]) : ℍ[ℝ] := deriv profileFun q.re • imPart q

/-- Its values are imaginary. -/
theorem re_traceField (q : ℍ[ℝ]) : (traceField q).re = 0 := by
  simp [traceField, re_imPart]

/-- The holonomy of the loop along the axis `a` based at `x`. -/
def axisHolonomy (A : Form (FlatTorus 3)) (a : Fin 3) (x : FlatTorus 3) : ℍ[ℝ] :=
  holonomy torusModel A (basedLoop a x)

/-- A connection along a based loop. -/
theorem alongCurve_basedLoop (A : Form (FlatTorus 3)) (a : Fin 3) (x : FlatTorus 3) (r : ℝ) :
    alongCurve torusModel A (basedLoop a x) r = (2 * Real.pi)⁻¹ • A a (basedLoop a x r) := by
  obtain ⟨z, rfl⟩ := Manifold.FlatTorus.proj_surjective x
  set line : ℝ → EuclideanSpace ℝ (Fin 3) := fun s =>
    z + (s / (2 * Real.pi)) • EuclideanSpace.single a (1 : ℝ) with hline
  have hc : basedLoop a (proj z) = proj ∘ line :=
    funext fun s => (Manifold.FlatTorus.proj_add _ _).symm
  have hd : HasDerivAt line ((2 * Real.pi)⁻¹ • EuclideanSpace.single a (1 : ℝ)) r :=
    ((((hasDerivAt_id r).div_const _).smul_const _).const_add z).congr_deriv (by simp)
  have h1 := mfderiv_comp r
    ((Manifold.FlatTorus.contMDiff_proj (d := 3) 1 (line r)).mdifferentiableAt one_ne_zero)
    hd.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv, Manifold.FlatTorus.mfderiv_proj] at h1
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (proj ∘ line) r (1 : ℝ) =
      ((2 * Real.pi)⁻¹ • EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) :=
    (congrFun (congrArg DFunLike.coe h1) (1 : ℝ)).trans (one_smul ℝ _)
  suffices h : alongCurve torusModel A (proj ∘ line) r =
      (2 * Real.pi)⁻¹ • A a ((proj ∘ line) r) by rwa [← hc] at h
  simp only [alongCurve, h2]
  have hk : ∀ k, torusModel.isFrame.coeff k ((proj ∘ line) r)
      ((2 * Real.pi)⁻¹ • torusModel.toFun a ((proj ∘ line) r)) =
      if a = k then (2 * Real.pi)⁻¹ else 0 := fun k => by
    rw [map_smul, coeff_torusModel, smul_eq_mul]
    split_ifs <;> simp
  refine (Finset.sum_congr rfl fun k _ =>
    congrArg (· • A k ((proj ∘ line) r)) (hk k)).trans ?_
  simp [ite_smul]

variable {A : Form (FlatTorus 3)}

/-- The transport along a loop, based at a later point of it, is conjugate to the holonomy. -/
theorem axisHolonomy_axisLoopMap (hA : IsConnection A) (a : Fin 3) (L : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    axisHolonomy A a (axisLoopMap a p) =
      LinearTransport.transport L (loopPullback torusModel (axisLoopMap a) A) p *
        LinearTransport.transport L (loopPullback torusModel (axisLoopMap a) A)
          (2 * Real.pi, p.2) *
        star (LinearTransport.transport L (loopPullback torusModel (axisLoopMap a) A) p) := by
  obtain ⟨τ, y⟩ := p
  set c := loopPullback torusModel (axisLoopMap a) A
  have hc := contDiff_loopPullback torusModel (contMDiff_axisLoopMap a) hA
  have hr := re_loopPullback torusModel (q := axisLoopMap a) hA
  set T : ℝ → ℍ[ℝ] := fun r => LinearTransport.transport L c (r, y)
  have hT : ∀ r, T r * star (T r) = 1 := fun r =>
    (LinearTransport.star_mul_self_of_norm_eq_one (LinearTransport.norm_transport L hc hr _)).2
  have hcd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 (basedLoop a (axisLoopMap a (τ, y))) := by
    rw [show basedLoop a (axisLoopMap a (τ, y)) = fun r => axisLoopMap a (τ + r, y) from
      funext (basedLoop_eq a (τ, y))]
    exact ((contMDiff_axisLoopMap a).comp
      ((contDiff_const.add contDiff_id).prodMk contDiff_const).contMDiff).of_le (by simp)
  refine (holonomy_eq_of_isTransport torusModel (fun k => (hA k).1.continuous) hcd
    (u := fun r => T (τ + r) * star (T τ)) ⟨by simp [hT], fun r _ => ?_⟩).trans ?_
  · have h := ((LinearTransport.hasDerivAt_transport L hc (τ + r) y).comp_const_add τ r).mul_const
      (star (T τ))
    refine (h.congr_deriv ?_).hasDerivWithinAt
    rw [alongCurve_basedLoop, basedLoop_eq, mul_assoc]
    simp only [loopPullback_axisLoopMap]
    rfl
  · congr 1
    exact LinearTransport.transport_add_period L hc hr y
      (fun r => loopPullback_periodic torusModel (contMDiff_axisLoopMap a)
        (fun s => periodic_axisLoopMap a y s) A r) τ

/-- The gradient of a function of the real part. -/
theorem partialGradient_profileFun (u : Fin 1 → ℍ[ℝ]) :
    partialGradient (fun w : Fin 1 → ℍ[ℝ] => profileFun (reMap (w 0))) 0 u =
      deriv profileFun (u 0).re • (1 : ℍ[ℝ]) := by
  set L : (Fin 1 → ℍ[ℝ]) →L[ℝ] ℝ := reMap.comp (ContinuousLinearMap.proj 0)
  have hd : HasFDerivAt (fun w : Fin 1 → ℍ[ℝ] => profileFun (reMap (w 0)))
      (deriv profileFun (L u) • L) u :=
    (contDiff_profileFun.differentiable (by simp) (L u)).hasDerivAt.comp_hasFDerivAt u
      L.hasFDerivAt
  have h := fderiv_eq_sum_inner_partialGradient
    (fun w : Fin 1 → ℍ[ℝ] => profileFun (reMap (w 0))) u
  refine ext_inner_right ℝ fun v => ?_
  have hv := h fun _ => v
  rw [hd.fderiv, Fin.sum_univ_one] at hv
  rw [← hv, real_inner_smul_left]
  show deriv profileFun (reMap (u 0)) * reMap v = deriv profileFun (u 0).re * ⟪(1 : ℍ[ℝ]), v⟫
  rw [reMap_apply, reMap]
  rfl

/-- The weight in terms of the conjugate holonomy. -/
theorem neg_imPart_weight {T : ℍ[ℝ]} (hT : ‖T‖ = 1) (U : ℍ[ℝ]) :
    -imPart (T * (star U * partialGradient (fun w : Fin 1 → ℍ[ℝ] => profileFun (reMap (w 0))) 0
        fun _ => U) * star T) = traceField (T * U * star T) := by
  have hre : (T * U * star T).re = U.re := by
    have hn : T.re ^ 2 + T.imI ^ 2 + T.imJ ^ 2 + T.imK ^ 2 = 1 := by
      rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hT, one_mul]
    simp
    linear_combination U.re * hn
  rw [partialGradient_profileFun, traceField, hre, mul_smul_comm, mul_one, mul_smul_comm,
    smul_mul_assoc, show T * star U * star T = star (T * U * star T) by simp [mul_assoc]]
  simp only [imPart, Quaternion.star_smul, star_star]
  module

/-- The weight of an axis datum is the field of the based holonomy. -/
theorem weightFun_axisDatum (hA : IsConnection A) (a : Fin 3) (L : ℝ) (j : Fin (axisDatum a).l)
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    weightFun (axisDatum a).h j
        (loopArg torusModel L (fun k t => (axisDatum a).q k t.1 t.2) j A p) =
      traceField (axisHolonomy A a (axisLoopMap a p)) := by
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  set c := loopPullback torusModel (axisLoopMap a) A
  have hc := contDiff_loopPullback torusModel (contMDiff_axisLoopMap a) hA
  have hr := re_loopPullback torusModel (q := axisLoopMap a) hA
  set U := LinearTransport.transport L c (2 * Real.pi, p.2)
  set T := LinearTransport.transport L c p
  have hw : weightFun (axisDatum a).h (0 : Fin 1)
      (loopArg torusModel L (fun k t => (axisDatum a).q k t.1 t.2) (0 : Fin 1) A p) =
      -imPart (T * (star U * partialGradient (fun w : Fin 1 → ℍ[ℝ] => profileFun (reMap (w 0))) 0
        fun _ => U) * star T) :=
    rfl
  rw [hw, axisHolonomy_axisLoopMap hA a L,
    neg_imPart_weight (LinearTransport.norm_transport L hc hr _) U]

/-- The field of the based holonomy is smooth. -/
theorem contMDiff_traceField_axisHolonomy (hA : IsConnection A) (a : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => traceField (axisHolonomy A a x) := by
  refine (Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj _).2 ?_
  set q : Fin (axisDatum a).l → ℝ × EuclideanSpace ℝ (Fin 2) → FlatTorus 3 :=
    fun k t => (axisDatum a).q k t.1 t.2
  have hw : ContDiff ℝ ∞ fun t => weightFun (axisDatum a).h (0 : Fin 1)
      (loopArg torusModel 7 q (0 : Fin 1) A t) := by
    have h := (contDiff_loopArg_family torusModel (q := q) (fun _ => contMDiff_axisLoopMap a) 7
      (0 : Fin 1) (n := 0) hA (b := Fin.elim0) fun i => i.elim0).comp
      (f := fun t : ℝ × EuclideanSpace ℝ (Fin 2) => ((fun i => i.elim0 : Fin 0 → ℝ), t))
      (contDiff_const.prodMk contDiff_id)
    simpa [Function.comp_def] using
      (contDiff_weightFun (axisDatum a).contDiff_h (0 : Fin 1)).comp h
  convert hw.comp (contDiff_axisCoord a) using 1
  funext z
  simp only [Function.comp_apply]
  rw [weightFun_axisDatum hA a 7 (0 : Fin 1), axisLoopMap_axisCoord]

/-- The gradient field of an axis datum. -/
def axisGradient (a : Fin 3) (A : Form (FlatTorus 3)) : Form (FlatTorus 3) :=
  fun c x => if c = a then traceField (axisHolonomy A a x) else 0

/-- It is a connection form. -/
theorem isConnection_axisGradient (hA : IsConnection A) (a : Fin 3) :
    IsConnection (axisGradient a A) := fun c => by
  by_cases h : c = a
  · subst h
    have e : axisGradient c A c = fun x => traceField (axisHolonomy A c x) := by
      simp [funext_iff, axisGradient]
    exact e ▸ ⟨contMDiff_traceField_axisHolonomy hA c, fun x => re_traceField _⟩
  · have e : axisGradient a A c = fun _ => 0 := by simp [funext_iff, axisGradient, h]
    exact e ▸ ⟨contMDiff_const, fun x => rfl⟩

/-- **The derivative of an axis function.** -/
theorem hasDerivAt_eval_axisDatum (hA : IsConnection A) {b : Form (FlatTorus 3)}
    (hb : IsConnection b) (a : Fin 3) :
    HasDerivAt (fun s : ℝ => (axisDatum a).eval torusModel (A + s • b))
      (l2Inner torusModel (axisGradient a A) b) 0 := by
  have hπ := Real.pi_gt_three
  have h7 : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
  refine (hasDerivAt_eval_eq_integral torusModel (axisDatum a) (η := 1) (L := 7) one_pos
    (by linarith) (fun _ _ _ _ _ _ => rfl) h7 hA hb).congr_deriv ?_
  set f : FlatTorus 3 → ℝ := fun x => ⟪traceField (axisHolonomy A a x), b a x⟫ with hf
  have hfc : Continuous f :=
    (contMDiff_traceField_axisHolonomy hA a).continuous.inner (hb a).1.continuous
  have hrhs : l2Inner torusModel (axisGradient a A) b = ∫ x, f x ∂haar 3 := by
    show ∫ x, _ ∂Manifold.frameVolume torusModel.toFun = _
    rw [show torusModel.toFun = Manifold.FlatTorus.torusFrame from rfl,
      Manifold.FlatTorus.frameVolume_torusFrame_eq_haar]
    refine integral_congr_ae (.of_forall fun x => ?_)
    refine (Finset.sum_eq_single a (fun c _ hc => ?_) (by simp)).trans ?_ <;>
      simp [axisGradient, f, *]
  have hpt : ∀ t : ℝ × EuclideanSpace ℝ (Fin 2),
      ∑ k : Fin (axisDatum a).l, timeCut 1 t.1 * (axisDatum a).μ t.2 *
        ⟪weightFun (axisDatum a).h k
            (loopArg torusModel 7 (fun k p => (axisDatum a).q k p.1 p.2) k A t),
          loopPullback torusModel (fun p => (axisDatum a).q k p.1 p.2) b t⟫ =
      (2 * Real.pi)⁻¹ * (timeCut 1 t.1 * axisDensity t.2 * f (axisLoopMap a t)) := fun t => by
    refine (Fin.sum_univ_one _).trans ?_
    refine (congrArg (fun v => timeCut 1 t.1 * axisDensity t.2 *
      ⟪v, loopPullback torusModel (axisLoopMap a) b t⟫)
        (weightFun_axisDatum hA a 7 (0 : Fin 1) t)).trans ?_
    rw [loopPullback_axisLoopMap, real_inner_smul_right]
    ring
  set g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun t =>
    timeCut 1 t.1 * axisDensity t.2 * f (axisLoopMap a t) with hg
  have hgc : Continuous g :=
    (((contDiff_timeCut 1).continuous.comp continuous_fst).mul
      (contDiff_axisDensity.continuous.comp continuous_snd)).mul
      (hfc.comp (contMDiff_axisLoopMap a).continuous)
  have hgz : ∀ t ∉ Icc (-7 : ℝ) 7 ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      g t = 0 := fun t ht => by
    rw [mem_prod, not_and_or] at ht
    rcases ht with ht | ht
    · simp [g, timeCut_eq_zero one_pos fun h => ht ⟨by linarith [h.1], h.2.trans h7⟩]
    · rw [mem_closedBall_zero_iff, not_le] at ht
      simp [g, axisDensity_eq_zero (y := t.2) (by linarith)]
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc.prod (isCompact_closedBall 0 1)) hgz)
  have hone : ∀ (F : Fin (axisDatum a).l → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ),
      ∑ k, ∫ t, F k t = ∫ t, ∑ k, F k t := fun F =>
    (Fin.sum_univ_one _).trans
      (integral_congr_ae (.of_forall fun t => (Fin.sum_univ_one (fun k => F k t)).symm))
  rw [hone, hrhs]
  simp only [hpt, integral_const_mul]
  rw [inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne', ← integral_axisLoopMap a hfc]
  rw [Measure.volume_eq_prod] at hgi
  rw [Measure.volume_eq_prod, integral_prod_symm _ hgi]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have hper := periodic_axisLoopMap a y
  have hsum := sum_integral_timeCut (l := 1) (η := 1) (L := 7) one_pos (by linarith)
    (by norm_num) h7 (f := fun _ τ => f (axisLoopMap a (τ, y)))
    (fun _ => hfc.comp ((contMDiff_axisLoopMap a).continuous.comp (by fun_prop)))
    fun τ _ => by simp [hper τ]
  simp only [Fin.sum_univ_one] at hsum
  show ∫ x, g (x, y) = axisDensity y * ∫ τ in (0 : ℝ)..2 * Real.pi, f (axisLoopMap a (τ, y))
  rw [hsum, intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ => ?_, ← integral_const_mul]
  · exact integral_congr_ae (.of_forall fun τ => by simp only [g]; ring)
  · rw [timeCut_eq_zero one_pos fun h => hτ ⟨by linarith [h.1], h.2.trans h7⟩, zero_mul]

/-- **The gradient of an axis datum** in every family. -/
theorem grad_axisDatum {P : PerturbationFamily torusModel} {i : ℕ} {a : Fin 3}
    (hi : P.data i = axisDatum a) (hA : IsConnection A) :
    P.grad i A = axisGradient a A := by
  obtain ⟨hν, hd⟩ := P.isGradient i A hA
  have hν' := isConnection_axisGradient hA a
  set b : Form (FlatTorus 3) := P.grad i A - axisGradient a A with hbdef
  have hb : IsConnection b := fun c =>
    ⟨(hν c).1.sub (hν' c).1, fun x => by simp [b, (hν c).2 x, (hν' c).2 x]⟩
  have h1 := hd b hb fun c => .of_compactSpace _
  rw [hi] at h1
  have heq := h1.unique (hasDerivAt_eval_axisDatum hA hb a)
  have hc : ∀ {v : Form (FlatTorus 3)}, IsConnection v → ∀ c, Continuous (v c) :=
    fun hv c => (hv c).1.continuous
  have hz : ∫ x, ∑ c, ⟪b c x, b c x⟫ ∂Manifold.frameVolume torusModel.toFun = 0 := by
    refine Eq.trans ?_ (sub_eq_zero.2 heq)
    rw [l2Inner, l2Inner, ← integral_sub (FarTopology.InstantonClosed.integrable_inner_forms _ (hc hν) (hc hb))
      (FarTopology.InstantonClosed.integrable_inner_forms _ (hc hν') (hc hb))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [b, ← Finset.sum_sub_distrib, ← inner_sub_left, Pi.sub_apply]
  have h0 := eq_zero_of_integral_eq_zero (e := torusModel)
    (continuous_finsetSum _ fun c _ => (hc hb c).inner (hc hb c))
    (fun x => Finset.sum_nonneg fun c _ => real_inner_self_nonneg)
    (FarTopology.InstantonClosed.integrable_inner_forms _ (hc hb) (hc hb)) hz
  refine sub_eq_zero.1 (funext fun c => funext fun x => inner_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun c _ => real_inner_self_nonneg).1 (congrFun h0 x) c
      (Finset.mem_univ c)))

end GaugeAnalysis.TorusTrajectory

end
