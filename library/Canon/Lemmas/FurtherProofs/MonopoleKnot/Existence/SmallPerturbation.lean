/-
Small perturbations which vanish at the critical points create no others.
-/
import Canon.Lemmas.MonopoleFloer.SectionDeriv
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trapezoid
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.ConstantPhases
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.GradientLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Sum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.SliceEnergy
import Canon.Lemmas.SeibergWitten.Generic.Phase

/-!
# Small perturbations which vanish at the critical points

Let all critical points of an exact perturbation of the Chern-Simons-Dirac functional be
non-degenerate. A family of tame perturbations which vanish to second order at these critical points
creates no others if its parameter is small. Otherwise new critical points would subconverge modulo
gauge to an old one, and near this one the gradient bounds the distance.

## Main results

* `FurtherProofs.MonopoleKnot.exists_phase_tendsto`: pairs near a pair with spinor `Φ₀ ≠ 0` are
  turned by constants so that their spinors become orthogonal to `i Φ₀`.
* `FurtherProofs.MonopoleKnot.exists_forall_gradient_eq_zero`: **small perturbations which vanish
  at the critical points have no others**.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory SeibergWitten Filter
open MonopoleFloer (IsSmoothField gradient gaugeGroup gaugeField fieldNorm HasFlatConnection)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {ξ : Y → Fin 3 → ℝ}

variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]

/-- The configuration of a pair turned by a constant phase, for an operator `S` which multiplies
the spinor by `i` and removes the one-form. -/
theorem pairJet_gaugeField_const (hu : ∀ y, u y ≠ 0) {S : Configuration he →L[ℝ] Configuration he}
    (hS : ∀ c, ∀ᵐ p ∂frameVolume e,
      ((S c).1 p).1 = (spinorSMul (direction he u p) Complex.I (c.1 p).1.1, 0))
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) {z : ℂ}
    (hz : IsSmoothField (gaugeField he u (fun _ => z) x)) :
    pairJet he hz = pairJet he hx +
      ((1 - z.re) • S (S (pairJet he hx)) + z.im • S (pairJet he hx)) := by
  refine (eq_pairJet hz ?_).symm
  have h0 (a b : ℝ) (c d d' : Configuration he) : ∀ᵐ p ∂frameVolume e,
      (c + (a • d + b • d')).1 p = c.1 p + (a • d.1 p + b • d'.1 p) := by
    filter_upwards [Lp.coeFn_add c.1 (a • d.1 + b • d'.1), Lp.coeFn_add (a • d.1) (b • d'.1),
      Lp.coeFn_smul a d.1, Lp.coeFn_smul b d'.1] with p h1 h2 h3 h4
    exact h1.trans (congrArg (c.1 p + ·) (h2.trans (congrArg₂ (· + ·) h3 h4)))
  filter_upwards [h0 (1 - z.re) z.im (pairJet he hx) (S (S (pairJet he hx))) (S (pairJet he hx)),
    hS (pairJet he hx), hS (S (pairJet he hx)), coeFn_pairJet (he := he) hx] with p h1 h2 h3 h4
  rw [h1, Prod.fst_add, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, h3, h2, h4, gaugeField_const]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, doubledJet, doubledPair, spinorSMul_smul,
      MonopoleFloer.spinorSMul_re_add_im _ z,
      spinorSMul_I_I_of_sum_sq (sum_sq_direction he u (hu p))]
    module
  · simp [doubledJet, doubledPair]

/-- **Rotation into the slice.**  Pairs which tend to a pair with spinor `Φ₀ ≠ 0` can be turned by
constants so that their spinors become orthogonal to `i Φ₀` and they still tend to this pair. -/
theorem exists_phase_tendsto (hu : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (h0 : x.2 ≠ 0) {y : ℕ → MonopoleFloer.Field Y}
    (hy : ∀ n, IsSmoothField (y n))
    (h : Tendsto (fun n => pairJet he (hy n)) atTop (𝓝 (pairJet he hx))) :
    ∃ (θ : ℕ → ℂ) (hz : ∀ n, IsSmoothField (gaugeField he u (fun _ => θ n) (y n))),
      (∀ n, ‖θ n‖ = 1) ∧ (∀ n, pairJet he (hz n) - pairJet he (hy n) ∈ coclosedSlice he) ∧
      (∀ n, ∫ p, ⟪spinorSMul (direction he u p) Complex.I (x.2 p),
        (gaugeField he u (fun _ => θ n) (y n)).2 p⟫ ∂frameVolume e = 0) ∧
      Tendsto (fun n => pairJet he (hz n)) atTop (𝓝 (pairJet he hx)) := by
  obtain ⟨T, hT⟩ := exists_jetPhase he hn
  obtain ⟨π, hπ⟩ := exists_phaseFunctional (he := he) hn hx
  obtain ⟨S, hS, hmem⟩ : ∃ S : Configuration he →L[ℝ] Configuration he, (∀ c, ∀ᵐ p ∂frameVolume e,
      ((S c).1 p).1 = (spinorSMul (direction he u p) Complex.I (c.1 p).1.1, 0)) ∧
      ∀ c, S c ∈ coclosedSlice he := ⟨(coclosedSlice he).subtypeL ∘L T, hT, fun c => (T c).2⟩
  have hπS : ∀ c, π (S (S c)) = -π c := fun c => by
    rw [hπ, hπ, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hS c, hS (S c)] with p h1 h2
    rw [h2, h1, spinorSMul_I_I_of_sum_sq (sum_sq_direction he u (hu p)), inner_neg_right]
  have hA : 0 < π (S (pairJet he hx)) := by
    have := isFiniteMeasure_frameVolume he
    have := isOpenPosMeasure_frameVolume he
    have h1 : π (S (pairJet he hx)) = 2 * ∫ p, ⟪x.2 p, x.2 p⟫ ∂frameVolume e := by
      rw [hπ, ← integral_inner_pairJet hx]
      refine integral_congr_ae ((hS (pairJet he hx)).mono fun p h1 => ?_)
      simp only [h1]
      exact inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu p)) (by simp) _ _
    obtain ⟨p, hp⟩ := Function.ne_iff.1 h0
    rw [h1]
    exact mul_pos two_pos ((hx.2.continuous.inner hx.2.continuous
      ).integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _)
        (fun p => real_inner_self_nonneg) (x := p) (inner_self_ne_zero.2 hp))
  have hB : π (pairJet he hx) = 0 := by
    rw [hπ, integral_inner_pairJet]
    simp only [real_inner_comm, inner_spinorSMul_I, integral_zero, mul_zero]
  obtain ⟨θ, hθ1, hθ, hθl⟩ := exists_phase_seq hA (((π.comp S).continuous.tendsto _).comp h)
    (hB ▸ (π.continuous.tendsto _).comp h)
  have hz : ∀ n, IsSmoothField (gaugeField he u (fun _ => θ n) (y n)) := fun n =>
    isSmoothField_gaugeField hn (const_mem_gaugeGroup (hθ1 n)) (hy n)
  have hzJ := fun n => pairJet_gaugeField_const hu hS (hy n) (hz n)
  refine ⟨θ, hz, hθ1, fun n => ?_, fun n => ?_, ?_⟩
  · rw [hzJ, add_sub_cancel_left]
    exact add_mem (Submodule.smul_mem _ _ (hmem _)) (Submodule.smul_mem _ _ (hmem _))
  · have h1 := (hπ _).symm.trans (congrArg π (hzJ n))
    rw [integral_inner_pairJet, map_add, map_add, map_smul, map_smul, hπS] at h1
    have h2 := hθ n
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply] at h2
    simp only [smul_eq_mul] at h1
    linarith
  · simp only [hzJ]
    have h1 : Tendsto (fun n => 1 - (θ n).re) atTop (𝓝 0) := by
      simpa using ((Complex.continuous_re.tendsto _).comp hθl).const_sub 1
    have h2 : Tendsto (fun n => (θ n).im) atTop (𝓝 0) := (Complex.continuous_im.tendsto _).comp hθl
    simpa using h.add ((h1.smul (((S.comp S).continuous.tendsto _).comp h)).add
      (h2.smul ((S.continuous.tendsto _).comp h)))

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y] in
/-- Without flat connections the zeros of the gradient have a spinor. -/
theorem spinor_ne_zero_of_gradient_eq_zero (hflat : ¬ HasFlatConnection he u)
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (h : gradient he u (exactPerturbation he ξ) x = 0) : x.2 ≠ 0 := fun h0 => by
  refine hflat ⟨x.1 + ξ, hx.1.add hξ, funext fun y => funext fun k => ?_⟩
  have h1 := congrFun (congrFun (congrArg Prod.fst h) y) k
  have hd : ∀ i j, frameDeriv e i (fun z => x.1 z j + ξ z j) y =
      frameDeriv e i (fun z => x.1 z j) y + frameDeriv e i (fun z => ξ z j) y := fun i j =>
    frameDeriv_fun_add e i ((contMDiff_pi_space.1 hx.1 j).mdifferentiableAt (by simp))
      ((contMDiff_pi_space.1 hξ j).mdifferentiableAt (by simp))
  have hq : (quadratic (direction he u y) 0 (Pi.single k 1)).im = 0 := by
    simp [quadratic, spinorInner, spinorSMul]
  simp only [MonopoleFloer.gradient, h0, Pi.zero_apply, hq, exactPerturbation, exactForm, frameCurl,
    MonopoleFloer.starCurvature, curvature, mul_zero, sub_zero, Prod.fst_zero] at h1
  simp only [MonopoleFloer.starCurvature, curvature, Pi.add_apply, hd, mul_add,
    Finset.sum_add_distrib, Pi.zero_apply]
  linarith

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [BorelSpace Y] [T2Space Y] [CompactSpace Y] in
/-- On a finite measure space the integral of the fourth power bounds that of the square. -/
theorem integral_sq_le_add {μ : Measure Y} [IsFiniteMeasure μ] {f : Y → ℝ}
    (h2 : Integrable (fun y => f y ^ 2) μ) (h4 : Integrable (fun y => f y ^ 4) μ) :
    ∫ y, f y ^ 2 ∂μ ≤ μ.real univ + ∫ y, f y ^ 4 ∂μ := by
  have h := integral_mono h2 ((integrable_const (1 : ℝ)).add h4) fun y =>
    show f y ^ 2 ≤ 1 + f y ^ 4 by nlinarith [sq_nonneg (f y ^ 2 - 1)]
  rw [integral_add' (integrable_const 1) h4] at h
  simpa using h

/-- The zeros of the gradient for small members of a family have bounded spinors. -/
theorem TameFamily.exists_integral_norm_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Q : TameFamily he u E)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ) : ∃ K : ℝ, ∀ ε, ‖ε‖ ≤ 1 → ∀ x, IsSmoothField x →
      gradient he u (exactPerturbation he ξ + Q.map ε) x = 0 →
        ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e ≤ K := by
  obtain ⟨B, hB⟩ := Q.exists_fieldNorm_le
  set b := fieldNorm e 0 ((exactForm he ξ, 0) : MonopoleFloer.Field Y)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  obtain ⟨C, hC0, hC⟩ := exists_sliceEnergy_le_of_linear he u hu hu0 (b + |B|)
  have := isFiniteMeasure_frameVolume he
  refine ⟨(frameVolume e).real univ + C, fun ε hε x hx h => ?_⟩
  have hn := contMDiff_direction he u hu hu0
  have hξs : IsSmoothField ((exactForm he ξ, 0) : MonopoleFloer.Field Y) :=
    ⟨contMDiff_exactForm hξ, contMDiff_const⟩
  have hQ := Q.isSmoothField ε hx
  have h1 := hC x ((exactForm he ξ, 0) + Q.map ε x) hx ⟨hξs.1.add hQ.1, hξs.2.add hQ.2⟩ (by
    have h2 : B * ‖ε‖ ≤ |B| := (mul_le_mul_of_nonneg_right (le_abs_self B)
      (norm_nonneg ε)).trans (mul_le_of_le_one_right (abs_nonneg B) hε)
    have h3 := mul_le_mul_of_nonneg_right h2
      (show 0 ≤ √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1 by positivity)
    have h4 := mul_nonneg hb (Real.sqrt_nonneg (∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e))
    linarith [fieldNorm_add_le he 0 hξs hQ, hB ε x hx])
  have h2 : fieldNorm e 0 (gradient he u (fun _ => (exactForm he ξ, 0) + Q.map ε x) x) = 0 :=
    (congrArg (fieldNorm e 0) h).trans (fieldNorm_zero_right 0)
  rw [h2, zero_pow two_ne_zero, add_zero, mul_one] at h1
  have h3 := (integral_norm_pow_four_le he hn hx).trans h1
  exact (integral_sq_le_add (MonopoleFloer.integrable_frameVolume he (hx.2.continuous.norm.pow 2))
    (MonopoleFloer.integrable_frameVolume he (hx.2.continuous.norm.pow 4))).trans
      (add_le_add_right h3 _)

/-- The estimate of the distance from a monopole by itself. -/
private theorem le_zero_of_le {N b j C C' ε : ℝ} (hN : 0 ≤ N) (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (h : 4 * |C| * |C'| * ε < 1 / 2) (h1 : j ≤ C * b) (h2 : b ≤ C' * ε * N) (h3 : N ≤ 4 * j) :
    N ≤ 0 := by
  have h4 := mul_le_mul_of_nonneg_right (le_abs_self C) hb
  have h5 := mul_le_mul_of_nonneg_right (le_abs_self C') (mul_nonneg hε hN)
  have h6 := mul_le_mul_of_nonneg_left (h2.trans (by linarith : _ ≤ |C'| * (ε * N))) (abs_nonneg C)
  have h7 := mul_le_mul_of_nonneg_right h.le hN
  linarith

/-- A pair with a gauge transform that is a monopole is a monopole. -/
theorem IsMonopole.of_gaugeField {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : MonopoleFloer.IsTame he u q) (hu : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (h : IsMonopole he u q (gaugeField he u g x)) : IsMonopole he u q x := by
  refine ⟨⟨hx, ?_⟩, fun h0 => h.spinor_ne_zero (funext fun y => ?_)⟩
  · have h1 := turnField_inv (he := he) hu (inv_mem_gaugeGroup hg) (gradient he u q x)
    simp only [inv_inv] at h1
    rw [← h1, ← gradient_gaugeField hq hu hn hg hx, h.gradient_eq_zero]
    exact Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])
  · simp [gaugeField, h0, spinorSMul]

section Family

/-- Gauge transforms of zeros of the gradient are zeros. -/
theorem gradient_gaugeField_eq_zero {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : MonopoleFloer.IsTame he u q) (hu : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (h : gradient he u q x = 0) :
    gradient he u q (gaugeField he u g x) = 0 := by
  rw [gradient_gaugeField hq hu hn hg hx, h]
  exact Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (Q : TameFamily he u E) (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ)

omit [CompleteSpace E] in
/-- The gradient at a zero for a member of a family. -/
theorem TameFamily.fieldNorm_gradient {ε : E} {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (h : gradient he u (exactPerturbation he ξ + Q.map ε) x = 0) :
    fieldNorm e 0 (gradient he u (exactPerturbation he ξ) x) = fieldNorm e 0 (Q.map ε x) := by
  have h1 : gradient he u (exactPerturbation he ξ) x = (-1 : ℝ) • Q.map ε x := by
    rw [gradient_eq_add] at h ⊢
    rw [neg_one_smul, eq_neg_iff_add_eq_zero, add_assoc]
    exact h
  rw [h1, fieldNorm_smul he 0 (Q.isSmoothField _ hx)]
  simp

variable {ε : ℕ → E} (hε : Tendsto (fun n => ‖ε n‖) atTop (𝓝 0)) {x : ℕ → MonopoleFloer.Field Y}
  (hx : ∀ n, IsSmoothField (x n))
  (hg : ∀ n, gradient he u (exactPerturbation he ξ + Q.map (ε n)) (x n) = 0)

include hε hg

include hu hu0 hξ hx in
/-- At the zeros for parameters that tend to zero the gradient without the family tends to zero. -/
theorem TameFamily.tendsto_fieldNorm_gradient : Tendsto
    (fun n => fieldNorm e 0 (gradient he u (exactPerturbation he ξ) (x n))) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := Q.exists_fieldNorm_le
  obtain ⟨K, hK⟩ := Q.exists_integral_norm_sq_le hu hu0 hξ
  refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _)
    (g := fun n => |B| * ‖ε n‖ * (√K + 1)) ((hε.eventually_le_const one_pos).mono fun n h1 => ?_)
    (by simpa using (hε.const_mul |B|).mul_const (√K + 1))
  rw [Q.fieldNorm_gradient (hx n) (hg n)]
  exact (hB (ε n) (x n) (hx n)).trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self B)
    (norm_nonneg _)) (add_le_add_left (Real.sqrt_le_sqrt (hK _ h1 _ (hx n) (hg n))) 1)
    (by positivity) (by positivity))

include hu hu0 hξ in
/-- Let the family vanish at a zero `x₀` of the gradient where the linearised equations have no
kernel.  Then zeros for parameters that tend to zero which tend to `x₀` in its slice are `x₀` in the
end. -/
theorem TameFamily.exists_eq_of_tendsto {x₀ : MonopoleFloer.Field Y} (hx₀ : IsSmoothField x₀)
    (hg0 : gradient he u (exactPerturbation he ξ) x₀ = 0)
    (hN : IsInjectiveAt he u (exactPerturbation he ξ) x₀) (hQ : ∀ ε, Q.map ε x₀ = 0)
    (hc : ∀ n, pairJet he (hx n) - pairJet he hx₀ ∈ coclosedSlice he)
    (hi : ∀ n, ∫ p, ⟪spinorSMul (direction he u p) Complex.I (x₀.2 p), (x n).2 p⟫
      ∂frameVolume e = 0)
    (hl : Tendsto (fun n => pairJet he (hx n)) atTop (𝓝 (pairJet he hx₀))) : ∃ n, x n = x₀ := by
  obtain ⟨r, hr, C, hest⟩ := hN.exists_norm_sub_le ⟨hu, hu0⟩ hξ hx₀ hg0
  obtain ⟨C', hC'⟩ := Q.exists_fieldNorm_add_le hx₀ hQ
  have hsmall : Tendsto (fun n => 4 * |C| * |C'| * ‖ε n‖) atTop (𝓝 0) := by
    simpa using hε.const_mul (4 * |C| * |C'|)
  obtain ⟨n, h1, h2⟩ := ((hsmall.eventually_lt_const one_half_pos).and
    ((tendsto_iff_norm_sub_tendsto_zero.1 hl).eventually_lt_const hr)).exists
  have hw := isSmoothField_sub (hx n) hx₀
  have h3 := hest _ (hx n) (hc n) (hi n) h2.le
  have h4 := hC' (ε n) _ hw
  have h5 := fieldNorm_one_le (he := he) hw
  rw [add_sub_cancel] at h4
  rw [Q.fieldNorm_gradient (hx n) (hg n), pairJet_sub] at h3
  have h6 := le_zero_of_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (norm_nonneg _) h1 h3 h4 h5
  exact ⟨n, sub_eq_zero.1 (eq_zero_of_fieldInner_self he hw (abs_nonpos_iff.1
    ((abs_fieldInner_le he hw hw).trans (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
      ((fieldNorm_zero_le_one _).trans h6)))))⟩

omit hε hg

include hu hu0 hξ in
/-- **Small perturbations which vanish at the critical points have no others.** -/
theorem exists_forall_gradient_eq_zero [ConnectedSpace Y] (hflat : ¬ HasFlatConnection he u)
    (hnd : ∀ x, IsMonopole he u (exactPerturbation he ξ) x →
      MonopoleFloer.IsNondegenerate he u (exactPerturbation he ξ) (blowUp e x))
    (hC : Q.VanishesOn {x | IsMonopole he u (exactPerturbation he ξ) x}) : ∃ r > 0, ∀ ε, ‖ε‖ < r →
      ∀ x, IsSmoothField x → gradient he u (exactPerturbation he ξ + Q.map ε) x = 0 →
        IsMonopole he u (exactPerturbation he ξ) x := by
  by_contra! H
  have hn := contMDiff_direction he u hu hu0
  have hq := isTame_exactPerturbation (he := he) (u := u) hξ
  choose ε hε x hx hg hm using fun n : ℕ => H (1 / (n + 1)) (by positivity)
  have hε0 : Tendsto (fun n => ‖ε n‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n => (hε n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  -- gauge transforms which tend to a monopole in its slice
  obtain ⟨φ, g, x₀, hx₀, hy, hφ, hgg, hg0, hco, hyl⟩ := exists_subseq_gaugeField_tendsto ⟨hu, hu0⟩
    hξ hx (Q.tendsto_fieldNorm_gradient hu hu0 hξ hε0 hx hg)
  have hmon : IsMonopole he u (exactPerturbation he ξ) x₀ :=
    ⟨⟨hx₀, hg0⟩, spinor_ne_zero_of_gradient_eq_zero hflat hξ hx₀ hg0⟩
  obtain ⟨θ, hz, hθ1, hzc, hzi, hzl⟩ :=
    exists_phase_tendsto hu0 hn hx₀ hmon.spinor_ne_zero hy hyl
  have hθg : ∀ n, (fun _ => θ n) ∈ gaugeGroup Y := fun n => const_mem_gaugeGroup (hθ1 n)
  obtain ⟨n, h⟩ := Q.exists_eq_of_tendsto hu hu0 hξ (hε0.comp hφ.tendsto_atTop) hz (fun n => by
    have hqε := isTame_add hu hu0 hq (Q.isTame (ε (φ n)))
    exact gradient_gaugeField_eq_zero hqε hu0 hn (hθg n) (hy n)
      (gradient_gaugeField_eq_zero hqε hu0 hn (hgg n) (hx _) (hg _))) hx₀ hg0
    (hmon.isInjectiveAt hn hq (hnd x₀ hmon)) (fun ε => (hC x₀ hmon ε).1)
    (fun n => by simpa using add_mem (hzc n) (hco n)) hzi hzl
  rw [← h] at hmon
  exact hm _ ((hmon.of_gaugeField hq hu0 hn (hθg n) (hy n)).of_gaugeField hq hu0 hn (hgg n) (hx _))

end Family

end FurtherProofs.MonopoleKnot
