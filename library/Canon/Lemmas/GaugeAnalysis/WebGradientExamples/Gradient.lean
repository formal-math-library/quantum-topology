/-
The gradient of the cylinder function of the linking torus at the winding connections.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Canon.Lemmas.GaugeAnalysis.WebConnection
import Canon.Lemmas.GaugeAnalysis.WebFrameFamily
import Canon.Lemmas.GaugeAnalysis.WebGradientUnique
import Canon.Lemmas.GaugeAnalysis.WebGradientExamples.CircleTransport
import Canon.Lemmas.GaugeAnalysis.WebGradientExamples.TorusIntegral

/-!
# A gradient that is not zero

At the connection with winding `c` the cylinder function of the linking torus changes in the
direction `b` by `sin (π c) / 2` times the mean of the circle integrals of the component of `b`
along the axis of the connection.  So in a constant metric `a² δ` its gradient is the tube of
density around the core, pointing along the circles, times `sin (π c) / (2 a)`: the inner product
of 1-forms scales by `a` in dimension three.

## Main results

* `GaugeAnalysis.GradientExamples.isGradient_linkingDatum`: the gradient.
* `GaugeAnalysis.GradientExamples.gradient_linkingDatum_core`: its value on the core.
-/

noncomputable section

namespace GaugeAnalysis.GradientExamples

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory
open InstantonWeb InstantonWeb.FlatModel CylinderExamples FarTopology.Excision.CircleModel

/-! ### The metric `a² δ` -/

/-- The flat metric at the scale `a`. -/
def scaledMetric (a : ℝ) (ha : a ≠ 0) : BifoldMetric (smoothAtlas 3) where
  gram i x := a ^ 2 • flatMetric.gram i x
  contDiffOn_gram i k l := by
    simp only [Matrix.smul_apply]
    exact (flatMetric.contDiffOn_gram i k l).const_smul _
  posDef_gram i x hx := (flatMetric.posDef_gram i x hx).smul (by positivity)
  gram_lift i j U ψ hl r hr := by
    rw [Matrix.mul_smul, Matrix.smul_mul, flatMetric.gram_lift i j U ψ hl r hr]

/-- In dimension three the density of two 1-forms in the metric `a² δ` is `a` times the sum of
the inner products of their components. -/
theorem innerDensity_scaled {a : ℝ} (ha : 0 < a) (g : BifoldMetric (smoothAtlas 3))
    (hg : ∀ i x, g.gram i x = a ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (u v : FrameOneForm (smoothAtlas 3)) (i : (smoothAtlas 3).Index) (x : Coord 3) :
    Perturbation.innerDensity g i u v x = a * ∑ μ, innerEnd (u i x μ) (v i x μ) := by
  have hi : (a ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ = (a ^ 2)⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
        mul_inv_cancel₀ (by positivity), one_smul])
  have hd : Real.sqrt (a ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = a ^ 3 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← pow_mul,
      show 2 * 3 = 3 * 2 by rfl, pow_mul, Real.sqrt_sq (by positivity)]
  simp only [Perturbation.innerDensity, hg, hi, hd, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, ← Finset.mul_sum]
  rw [← mul_assoc]
  congr 1
  field_simp

/-! ### The derivative along a direction -/

/-- The half angle as a path of quaternions. -/
theorem contDiff_halfAngle : ContDiff ℝ ∞ halfAngle := by
  have e : halfAngle = fun s => Real.cos (s / 2) • (1 : ℍ[ℝ]) + Real.sin (s / 2) • unitI := by
    funext s
    ext <;> simp [halfAngle_re, halfAngle_imI, halfAngle_imJ, halfAngle_imK, unitI_re, unitI_imI,
      unitI_imJ, unitI_imK]
  rw [e]
  fun_prop

/-- The half angle has norm one. -/
theorem norm_halfAngle (θ : ℝ) : ‖halfAngle θ‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self (halfAngle θ)
  rw [Quaternion.normSq_def', halfAngle_re, halfAngle_imI, halfAngle_imJ, halfAngle_imK] at h
  have := Real.cos_sq_add_sin_sq (θ / 2)
  nlinarith [norm_nonneg (halfAngle θ)]

/-- The conjugate of a half angle is the opposite half angle. -/
theorem star_halfAngle (θ : ℝ) : star (halfAngle θ) = halfAngle (-θ) := by
  ext <;> simp [halfAngle_re, halfAngle_imI, halfAngle_imJ, halfAngle_imK, neg_div]

/-- The first imaginary unit commutes with the half angles. -/
theorem unitI_mul_halfAngle (θ : ℝ) : unitI * halfAngle θ = halfAngle θ * unitI := by
  ext <;> simp [halfAngle_re, halfAngle_imI, halfAngle_imJ, halfAngle_imK, unitI_re, unitI_imI,
    unitI_imJ, unitI_imK, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]

/-- The inner product with the generator reads the component along the axis. -/
theorem innerEnd_generator_eq {v : End3} (hv : star v = -v) :
    innerEnd generator v = v (EuclideanSpace.single 1 1) 2 := by
  have h := ContinuousLinearMap.adjoint_inner_left v
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (EuclideanSpace.single (2 : Fin 3) 1)
  rw [← ContinuousLinearMap.star_eq_adjoint, hv, neg_apply] at h
  simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] at h
  simp [innerEnd, generator, ofMatrix_apply, Fin.sum_univ_three, PiLp.inner_apply]
  linarith

/-- The quaternion over an element of `so(3)` is smooth in it. -/
theorem contDiff_spinValue {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → End3}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun z => spinValue (f z) :=
  ({ toFun := spinValue
     map_add' := fun u v => by ext <;> simp [spin_re, spin_imI, spin_imJ, spin_imK, add_div]
     map_smul' := fun c u => by
       ext <;> simp [spin_re, spin_imI, spin_imJ, spin_imK, mul_div_assoc] }
    : End3 →ₗ[ℝ] ℍ[ℝ]).toContinuousLinearMap.contDiff.comp hf

variable {b : FrameOneForm (smoothAtlas 3)} (hb : trivialBundle.IsOneForm b) (c : ℝ)

include hb in
/-- Components of a 1-form read along the circles are smooth in the time and the circle. -/
theorem contDiff_component (μ : Fin 3) :
    ContDiff ℝ ∞ fun p : ℝ × Disc => b () (linkingTorus p.1 p.2) μ :=
  (contDiffOn_univ.1 (hb.1 () μ)).comp contDiff_linkingTorus

/-- The velocity field of the circles is smooth. -/
theorem contDiff_turnField (μ : Fin 3) : ContDiff ℝ ∞ fun x : Coord 3 => turnField x μ := by
  have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun x : Coord 3 => x k := fun k =>
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)
  fin_cases μ
  exacts [contDiff_const, (hk 2).neg, hk 1]

include hb in
/-- The coefficient of the direction is smooth. -/
theorem contDiff_spinCoeff : ContDiff ℝ ∞ fun p : ℝ × Disc => spinCoeff b p.2 p.1 :=
  ContDiff.sum fun μ _ => ((contDiff_turnField μ).comp contDiff_linkingTorus).smul
    (contDiff_spinValue (contDiff_component hb μ))

include hb in
/-- The coefficient of the direction in `SO(3)` is smooth. -/
theorem contDiff_frameCoeff : ContDiff ℝ ∞ fun p : ℝ × Disc => frameCoeff b p.2 p.1 :=
  ContDiff.sum fun μ _ => ((contDiff_turnField μ).comp contDiff_linkingTorus).smul
    (contDiff_component hb μ)

/-- Along a circle the winding connection is `c J`, in `SO(3)` and in the lift. -/
theorem coeff_windingConnection {y : Disc} (hy : -1 ≤ y 0) (t : ℝ) :
    frameCoeff (windingConnection c) y t = c • generator ∧
      spinCoeff (windingConnection c) y t = (c / 2) • unitI := by
  have ht : t ∈ Ioo (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
  obtain ⟨h1, h2⟩ := winding_coefficient c hy ht (γ := fun s => linkingTorus s y)
    (fun _ _ => rfl) ()
  simp only [deriv_eq_turnField ht (γ := fun s => linkingTorus s y) fun _ _ => rfl] at h1 h2
  exact ⟨neg_inj.1 (h1.trans (neg_smul c generator)),
    neg_inj.1 (h2.trans (by rw [neg_div, neg_smul]))⟩

/-- A component of a line of components. -/
theorem add_smul_component (B B' : FrameOneForm (smoothAtlas 3)) (s : ℝ) (x : Coord 3)
    (μ : Fin 3) : (B + s • B') () x μ = B () x μ + s • B' () x μ := rfl

/-- The coefficient of transport in `SO(3)` is affine in the components. -/
theorem frameCoeff_add_smul (B B' : FrameOneForm (smoothAtlas 3)) (s : ℝ) (y : Disc) (t : ℝ) :
    frameCoeff (B + s • B') y t = frameCoeff B y t + s • frameCoeff B' y t := by
  simp only [frameCoeff, Finset.smul_sum, ← Finset.sum_add_distrib, add_smul_component,
    smul_add, smul_comm s]

/-- The coefficient of transport in the lift is affine in the components. -/
theorem spinCoeff_add_smul (B B' : FrameOneForm (smoothAtlas 3)) (s : ℝ) (y : Disc) (t : ℝ) :
    spinCoeff (B + s • B') y t = spinCoeff B y t + s • spinCoeff B' y t := by
  simp only [spinCoeff, Finset.smul_sum, ← Finset.sum_add_distrib,
    add_smul_component]
  refine Finset.sum_congr rfl fun μ _ => ?_
  ext <;> simp [spin_re, spin_imI, spin_imJ, spin_imK] <;> ring

/-- The path of half angles moves by half the imaginary unit. -/
theorem hasDerivAt_halfAngle_mul (t : ℝ) :
    HasDerivAt (fun s => halfAngle (c * s)) ((c / 2) • (halfAngle (c * t) * unitI)) t := by
  have h := (hasDerivAt_halfAngle (c * t)).scomp t ((hasDerivAt_id t).const_mul c)
  refine h.congr_deriv ?_
  rw [smul_smul, unitI_mul_halfAngle, mul_one, mul_one_div]

/-- **Variation of constants**: a transport with coefficient `(c / 2) I + s β`, undone by the
transport of the winding, moves by `-s` times the conjugate of `β`. -/
theorem hasDerivAt_halfAngle_mul_transport {β : ℍ[ℝ]} {s t : ℝ} {U : ℝ → ℍ[ℝ]}
    (hU : HasDerivAt U (-((c / 2) • unitI + s • β) * U t) t) :
    HasDerivAt (fun r => halfAngle (c * r) * U r) (-(s • (halfAngle (c * t) * (β * U t)))) t := by
  refine ((hasDerivAt_halfAngle_mul c t).mul hU).congr_deriv ?_
  simp only [add_mul, neg_mul, mul_neg, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
  abel

/-- The transports with coefficient `k + s β` exist, continuously in time, parameter and circle. -/
theorem exists_transport {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸]
    [CompleteSpace 𝔸] (k : 𝔸) {β : ℝ × Disc → 𝔸} (hβ : ContDiff ℝ ∞ β) :
    ∃ Φ : ℝ × ℝ × Disc → 𝔸, Continuous Φ ∧ ∀ z : ℝ × Disc, Φ (0, z) = 1 ∧
      ∀ t, HasDerivAt (fun r => Φ (r, z)) (-(k + z.1 • β (t, z.2)) * Φ (t, z)) t := by
  obtain ⟨Φ, hΦ, h⟩ := exists_contDiff_solution (X := ℝ × Disc)
    (a := fun p : ℝ × ℝ × Disc => k + p.2.1 • β (p.1, p.2.2))
    (contDiff_const.add (contDiff_snd.fst.smul
      (hβ.comp (contDiff_fst.prodMk contDiff_snd.snd)))) 0
  exact ⟨Φ, hΦ.continuous, h⟩

include hb in
/-- The component of the direction along the axis, read in the half angle of the winding. -/
theorem re_mul_spinCoeff (y : Disc) (t : ℝ) :
    (halfAngle (-(c * (2 * Real.pi))) * spinCoeff b y t).re = Real.sin (Real.pi * c) / 2 *
      ∑ μ, turnField (linkingTorus t y) μ * innerEnd generator (b () (linkingTorus t y) μ) := by
  rw [Quaternion.re_mul, halfAngle_imI, halfAngle_imJ, halfAngle_imK,
    show -(c * (2 * Real.pi)) / 2 = -(Real.pi * c) by ring, Real.sin_neg]
  simp only [innerEnd_generator_eq (hb.2.2.1 () (linkingTorus t y) _)]
  simp [spinCoeff, Fin.sum_univ_three, spin_re, spin_imI]
  ring

include hb in
/-- The value near the winding connection in the direction `b`: it is affine in `s` up to a
continuous factor, whose value at `s = 0` is the circle integral of the component along the
axis. -/
theorem exists_value_variation :
    ∃ L : ℝ × Disc → ℝ, Continuous L ∧
      (∀ s y, ‖y‖ ≤ 1 → linkingDatum.value twistedLift (windingConnection c + s • b) y =
        -Real.cos (Real.pi * c) + s * L (s, y)) ∧
      ∀ y, L (0, y) = ∫ t in (0 : ℝ)..2 * Real.pi, Real.sin (Real.pi * c) / 2 *
        ∑ μ, turnField (linkingTorus t y) μ * innerEnd generator (b () (linkingTorus t y) μ) := by
  have hsp : Continuous fun p : ℝ × Disc => spinCoeff b p.2 p.1 :=
    (contDiff_spinCoeff hb).continuous
  obtain ⟨Φ, hΦ, hΦs⟩ := exists_transport ((c / 2) • unitI) (contDiff_spinCoeff hb)
  obtain ⟨Ψ, -, hΨs⟩ := exists_transport (c • generator) (contDiff_frameCoeff hb)
  set A : ℍ[ℝ] := halfAngle (-(c * (2 * Real.pi))) with hA
  set T : ℝ × Disc → ℝ → ℍ[ℝ] := fun z t =>
    halfAngle (c * t) * (spinCoeff b z.2 t * Φ (t, z)) with hTdef
  have hT : Continuous (Function.uncurry T) := by
    have hp : Continuous fun q : (ℝ × Disc) × ℝ => (q.2, q.1.2) :=
      continuous_snd.prodMk (continuous_snd.comp continuous_fst)
    have hq : Continuous fun q : (ℝ × Disc) × ℝ => (q.2, q.1) :=
      continuous_snd.prodMk continuous_fst
    have h1 : Continuous fun q : (ℝ × Disc) × ℝ => halfAngle (c * q.2) :=
      contDiff_halfAngle.continuous.comp (continuous_const.mul continuous_snd)
    have h2 := h1.mul ((hsp.comp hp).mul (hΦ.comp hq))
    exact h2
  have hTz : ∀ z, Continuous (T z) := fun z => hT.uncurry_left z
  set L : ℝ × Disc → ℝ := fun z => (A * ∫ t in (0 : ℝ)..2 * Real.pi, T z t).re with hLdef
  have hLc : Continuous L := by
    have h := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hT 0 (2 * Real.pi)).const_mul A
    have h' := CylinderExamples.contDiff_re.continuous.comp h
    exact h'
  refine ⟨L, hLc, ?_, ?_⟩
  · intro s y hy
    have hy' := neg_one_le hy
    have hBs : trivialBundle.IsConnection (windingConnection c + s • b) :=
      isConnection_add (isConnection_windingConnection c) (isOneForm_smul s hb)
    rw [value_linkingDatum_of_transport hBs hy (hΦs (s, y)).1
      (fun t => by
        rw [spinCoeff_add_smul, (coeff_windingConnection c hy' t).2]
        exact (hΦs (s, y)).2 t) (hΨs (s, y)).1
      (fun t => by
        rw [frameCoeff_add_smul, (coeff_windingConnection c hy' t).1]
        exact (hΨs (s, y)).2 t)]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_halfAngle_mul_transport c ((hΦs (s, y)).2 t))
      (((hTz (s, y)).const_smul s).neg.intervalIntegrable 0 (2 * Real.pi))
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_smul, mul_zero, halfAngle_zero,
      one_mul, (hΦs (s, y)).1] at h
    have e : Φ (2 * Real.pi, (s, y)) = A * (1 - s • ∫ t in (0 : ℝ)..2 * Real.pi, T (s, y) t) := by
      simp only [hTdef]
      rw [sub_eq_add_neg (1 : ℍ[ℝ]), h, add_sub_cancel, ← mul_assoc, hA, ← halfAngle_add,
        neg_add_cancel, halfAngle_zero, one_mul]
    simp only [hLdef]
    rw [e, mul_sub, mul_one, mul_smul_comm, Quaternion.re_sub, Quaternion.re_smul, smul_eq_mul, hA,
      halfAngle_re, show -(c * (2 * Real.pi)) / 2 = -(Real.pi * c) by ring, Real.cos_neg]
    ring
  · intro y
    have h0 : ∀ t, Φ (t, ((0 : ℝ), y)) = halfAngle (-(c * t)) := fun t => by
      have hd : ∀ r, HasDerivAt (fun r => halfAngle (c * r) * Φ (r, ((0 : ℝ), y))) 0 r :=
        fun r => (hasDerivAt_halfAngle_mul_transport c ((hΦs ((0 : ℝ), y)).2 r)).congr_deriv
          (by simp)
      have h := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
        (fun r => (hd r).deriv) t 0
      rw [mul_zero, halfAngle_zero, one_mul, (hΦs ((0 : ℝ), y)).1] at h
      calc Φ (t, ((0 : ℝ), y))
          = halfAngle (-(c * t)) * (halfAngle (c * t) * Φ (t, ((0 : ℝ), y))) := by
            rw [← mul_assoc, ← halfAngle_add, neg_add_cancel, halfAngle_zero, one_mul]
        _ = halfAngle (-(c * t)) := by rw [h, mul_one]
    let reA : ℍ[ℝ] →L[ℝ] ℝ :=
      ({ toFun := fun q => (A * q).re
         map_add' := fun u v => by rw [mul_add, Quaternion.re_add]
         map_smul' := fun r u => by simp } : ℍ[ℝ] →ₗ[ℝ] ℝ).toContinuousLinearMap
    have hi : IntervalIntegrable (T ((0 : ℝ), y)) volume 0 (2 * Real.pi) :=
      (hTz _).intervalIntegrable _ _
    have hL0 : L ((0 : ℝ), y) = reA (∫ t in (0 : ℝ)..2 * Real.pi, T ((0 : ℝ), y) t) := rfl
    rw [hL0, ← reA.intervalIntegral_comp_comm hi]
    refine intervalIntegral.integral_congr fun t _ => ?_
    show (A * T (0, y) t).re = _
    have comm : A * halfAngle (c * t) = halfAngle (c * t) * A := by
      simp only [hA, ← halfAngle_add, add_comm]
    calc (A * T (0, y) t).re
        = (halfAngle (c * t) * (A * spinCoeff b y t) * star (halfAngle (c * t))).re := by
          simp only [hTdef, h0, star_halfAngle, ← mul_assoc, comm]
      _ = (A * spinCoeff b y t).re := re_conj (norm_halfAngle _) _
      _ = _ := re_mul_spinCoeff hb c y t

include hb in
/-- **The derivative of the cylinder function** at the winding connection. -/
theorem hasDerivAt_eval_linkingDatum :
    HasDerivAt (fun s : ℝ => linkingDatum.eval twistedLift (windingConnection c + s • b))
      (∫ y, densityBump.normed volume y * ∫ t in (0 : ℝ)..2 * Real.pi,
        Real.sin (Real.pi * c) / 2 *
          ∑ μ, turnField (linkingTorus t y) μ * innerEnd generator (b () (linkingTorus t y) μ))
      0 := by
  obtain ⟨L, hL, hval, hL0⟩ := exists_value_variation hb c
  set m : Disc → ℝ := densityBump.normed volume
  have hm : Continuous m := (densityBump.contDiff_normed (n := 0)).continuous
  have hm0 : ∀ y : Disc, ¬ ‖y‖ ≤ 1 → m y = 0 := fun y hy =>
    density_eq_zero (by linarith [not_le.1 hy])
  set J : ℝ → ℝ := fun s => ∫ y, m y * L (s, y)
  have hJ : Continuous J := by
    have hc : Continuous (Function.uncurry fun (s : ℝ) (y : Disc) => m y * L (s, y)) :=
      (hm.comp continuous_snd).mul hL
    refine (continuous_parametric_integral_of_continuous (μ := (volume : Measure Disc)) hc
      (isCompact_closedBall (0 : Disc) 1)).congr fun s => ?_
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    rw [hm0 y (fun h => hy (by simpa using h)), zero_mul]
  have heval : ∀ s : ℝ, linkingDatum.eval twistedLift (windingConnection c + s • b) =
      -Real.cos (Real.pi * c) + s * J s := fun s => by
    have e : (fun y => linkingDatum.value twistedLift (windingConnection c + s • b) y * m y) =
        fun y => -Real.cos (Real.pi * c) * m y + s * (m y * L (s, y)) := funext fun y => by
      by_cases hy : ‖y‖ ≤ 1
      · rw [hval s y hy]
        ring
      · rw [hm0 y hy, mul_zero, mul_zero, zero_mul, mul_zero, add_zero]
    show ∫ y, linkingDatum.value twistedLift (windingConnection c + s • b) y * m y = _
    have hi : Integrable fun y => m y * L (s, y) :=
      (hm.mul (hL.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        densityBump.hasCompactSupport_normed.mul_right
    rw [e, integral_add (densityBump.integrable_normed.const_mul _) (hi.const_mul s),
      integral_const_mul, integral_const_mul, densityBump.integral_normed, mul_one]
  have hd : HasDerivAt (fun s : ℝ => -Real.cos (Real.pi * c) + s * J s) (J 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((hJ.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    replace hs : s ≠ 0 := hs
    simp [slope_def_field, hs]
  simp only [heval]
  exact hd.congr_deriv (integral_congr_ae (Eventually.of_forall fun y => by simp only [hL0]))

/-! ### The gradient -/

/-- The tube of density along the circles, times `sin (π c) / 2`, about the axis of the
connection. -/
def torusGradient (c : ℝ) : FrameOneForm (smoothAtlas 3) := fun _ x μ =>
  (Real.sin (Real.pi * c) / 2 * tubeWeight x * turnField x μ) • generator

/-- A multiple of it is a 1-form of the trivial bundle. -/
theorem isOneForm_torusGradient (r : ℝ) : trivialBundle.IsOneForm (r • torusGradient c) := by
  refine ⟨fun i μ => ?_, fun i x hx => absurd (mem_univ _) hx, fun i x μ => ?_, ?_⟩
  · exact ((((contDiff_const.mul contDiff_tubeWeight).mul (contDiff_turnField μ)).smul
      contDiff_const).const_smul r).contDiffOn
  · simp only [Pi.smul_apply, torusGradient, star_smul, star_trivial, star_generator, smul_neg]
  · intro i j U ψ hl x hx _ μ
    obtain ⟨e, he⟩ := smoothAtlas_lift hl hx
    have hj : jacobian ψ x = 1 := by
      rw [← jacobian_id x]
      ext k l
      simp [jacobian, e.fderiv_eq]
    fin_cases μ <;> simp [hj, he, trivialBundle, torusGradient, Matrix.one_apply, zero_smul_end]

/-- **The gradient of the cylinder function of the linking torus** at the connection with winding
`c`, in the metric `a² δ`. -/
theorem isGradient_linkingDatum {a : ℝ} (ha : 0 < a) (g : BifoldMetric (smoothAtlas 3))
    (hg : ∀ i x, g.gram i x = a ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    Perturbation.IsGradient [(1, linkingDatum)] g twistedLift (windingConnection c)
      (a⁻¹ • torusGradient c) := by
  refine ⟨isOneForm_torusGradient c _, fun i K _ _ _ b hb hK0 => ?_⟩
  cases i
  set F : Coord 3 → ℝ := fun x =>
    Real.sin (Real.pi * c) / 2 * ∑ μ, turnField x μ * innerEnd generator (b () x μ)
  have hc : ∀ μ, Continuous fun x => innerEnd generator (b () x μ) := fun μ => by
    have hcb : Continuous fun x => b () x μ := (contDiffOn_univ.1 (hb.1 () μ)).continuous
    have h := (continuous_const (y := generator)).prodMk hcb
    have h' := continuous_innerEnd.comp h
    exact h'
  have hF : Continuous F :=
    (continuous_finsetSum Finset.univ fun μ _ =>
      ((contDiff_turnField μ).continuous).mul (hc μ)).const_mul _
  have e : (fun s : ℝ => Perturbation.eval [(1, linkingDatum)] twistedLift
      (windingConnection c + s • b)) =
      fun s => linkingDatum.eval twistedLift (windingConnection c + s • b) := by
    funext s
    simp only [Perturbation.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul,
      add_zero]
  rw [e]
  refine (hasDerivAt_eval_linkingDatum hb c).congr_deriv ?_
  rw [show (∫ y, densityBump.normed volume y * ∫ t in (0 : ℝ)..2 * Real.pi,
      Real.sin (Real.pi * c) / 2 * ∑ μ, turnField (linkingTorus t y) μ *
        innerEnd generator (b () (linkingTorus t y) μ)) = ∫ x, tubeWeight x * F x from
    integral_linkingTorus hF]
  have hsupp : ∀ x ∉ K, tubeWeight x * F x = 0 := fun x hx => by
    have h0 : b () x = 0 := hK0 () x (mem_univ _) fun ⟨z, hz, hzx⟩ =>
      hx ((show z = x from hzx) ▸ hz)
    simp [F, h0, innerEnd]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine Eq.trans ?_ (innerDensity_scaled ha g hg (a⁻¹ • torusGradient c) b () x).symm
  show tubeWeight x * F x = a * ∑ μ, innerEnd
    (a⁻¹ • ((Real.sin (Real.pi * c) / 2 * tubeWeight x * turnField x μ) • generator)) (b () x μ)
  simp only [innerEnd_smul_left, F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  field_simp

/-- The perturbation by the cylinder function of the linking torus has this gradient. -/
theorem gradient_linkingDatum {a : ℝ} (ha : 0 < a) (g : BifoldMetric (smoothAtlas 3))
    (hg : ∀ i x, g.gram i x = a ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    Perturbation.gradient [(1, linkingDatum)] g twistedLift (windingConnection c) =
      a⁻¹ • torusGradient c :=
  gradient_eq_of_isGradient (isGradient_linkingDatum c ha g hg)

/-- At winding one half the gradient on the core points along the circle, the faster the finer
the metric, and it is not zero. -/
theorem gradient_linkingDatum_core {a : ℝ} (ha : 0 < a) (g : BifoldMetric (smoothAtlas 3))
    (hg : ∀ i x, g.gram i x = a ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    ∃ k > 0, Perturbation.gradient [(1, linkingDatum)] g twistedLift (windingConnection (1 / 2))
      () (pt 0 2 0) 2 = (a⁻¹ * k) • generator := by
  refine ⟨densityBump.normed volume (0 : Disc) / 2, ?_, ?_⟩
  · have h : (0 : Disc) ∈ Function.support (densityBump.normed volume) := by
      rw [densityBump.support_normed_eq]
      exact Metric.mem_ball_self (by norm_num [densityBump])
    exact div_pos (lt_of_le_of_ne (densityBump.nonneg_normed _) (Ne.symm h)) two_pos
  · rw [gradient_linkingDatum (1 / 2) ha g hg]
    have hp : discPoint 0 0 = 0 := by ext k; fin_cases k <;> rfl
    show a⁻¹ • ((Real.sin (Real.pi * (1 / 2)) / 2 * tubeWeight (pt 0 2 0) *
      turnField (pt 0 2 0) 2) • generator) = _
    rw [smul_smul, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    congr 1
    simp [tubeWeight, turnField, hp]
    ring_nf
    simp

/-- In the flat metric at any scale the gradient is not zero on the core. -/
theorem gradient_scaledMetric_ne_zero {a : ℝ} (ha : 0 < a) :
    Perturbation.gradient [(1, linkingDatum)] (scaledMetric a ha.ne') twistedLift
      (windingConnection (1 / 2)) () (pt 0 2 0) 2 ≠ 0 := by
  obtain ⟨k, hk, h⟩ := gradient_linkingDatum_core ha (scaledMetric a ha.ne') fun _ _ => rfl
  rw [h]
  intro h0
  have := congrArg (fun v : End3 => v (EuclideanSpace.single 1 1) 2) h0
  simp [generator, ofMatrix_apply] at this
  rcases this with h | h <;> linarith

end GaugeAnalysis.GradientExamples

end
