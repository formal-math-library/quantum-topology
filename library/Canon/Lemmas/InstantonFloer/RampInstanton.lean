/-
A solution of perturbed anti-self-duality equations over `ℝ × S³` between two different
connections of the ends, and the classification of the solutions of these equations.
-/
import Canon.Lemmas.InstantonFloer.SphereCylinder
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The ramp from `0` to `i θ₀` over `ℝ × S³`

Let `s(t) = σ(2t)` for the logistic function `σ`.  The connection `A = s(t) i θ₀` over the round
cylinder has the curvature `dt ∧ s' i θ₀` plus a magnetic part `-2 s i θ₀`, so it solves the
equations with the perturbation term `P(B) = 2 s² i θ₀ + |B - A|² |B|²`, whose last summand is
real and vanishes to second order at `0` and at `A`.  It runs from `0` to `i θ₀`, and the real
summand makes every solution equal to `0` or to `A` on each slice.  So `A` has the only slices
that solutions can have, and with either sign changed in the equation there is no solution.

## Main results

* `SingularInstanton.RampInstanton.isCobordismInstanton_connection`: the ramp is a solution.
* `SingularInstanton.RampInstanton.eq_connection`: the slices of the solutions, and the signs in
  the equation for which there are solutions.
* `SingularInstanton.RampInstanton.not_isDecaying_reversed`: there is no solution from `i θ₀` to
  `0`.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open Metric MeasureTheory Filter

noncomputable section

namespace SingularInstanton

/-- The derivative of an imaginary function of the line is imaginary. -/
theorem re_deriv_eq_zero {f : ℝ → ℍ[ℝ]} {t : ℝ} (hf : ∀ s, (f s).re = 0)
    (hd : DifferentiableAt ℝ f t) : (deriv f t).re = 0 := by
  let L : ℍ[ℝ] →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h := (L.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv
  have he : (L ∘ f) = fun _ => (0 : ℝ) := funext hf
  rw [he, deriv_const] at h
  exact h.symm

namespace RampInstanton

open SphereCylinder

/-- The form `i θ₀`, with the component `i` along `e₁` and zero along `e₂` and `e₃`. -/
def coordForm : Form := fun a _ => if a = 0 then imUnit 0 else 0

/-- The profile `s(t) = σ(2t)`. -/
def ramp (t : ℝ) : ℝ := Real.sigmoid (2 * t)

/-- The connection `s(t) i θ₀`. -/
def connection : PairPath := fun t => (0, ramp t • coordForm)

/-- The perturbation term `2 s² i θ₀ + |B - A|² |B|²`. -/
def perturbation : ℝ → Form → Form := fun t B k x =>
  (2 * ramp t ^ 2) • coordForm k x +
    ((∑ a, ‖B a x - ramp t • coordForm a x‖ ^ 2) * ∑ a, ‖B a x‖ ^ 2) • (1 : ℍ[ℝ])

/-- The form `i θ₀` is imaginary. -/
theorem re_coordForm (a : Fin 3) (x : ℍ[ℝ]) : (coordForm a x).re = 0 := by
  unfold coordForm
  split_ifs
  · exact re_imUnit 0
  · rfl

/-- The curvature of `r i θ₀` is `-2 r i θ₀` on the sphere. -/
theorem curvatureForm_smul_coordForm (r : ℝ) (a : Fin 3) (x : ℍ[ℝ]) :
    curvatureForm (r • coordForm) a x = (-2 * r) • coordForm a x := by
  have h : ∀ b c : Fin 3, frameDeriv b (r • coordForm c) x = 0 := fun b c =>
    frameDeriv_const b (r • if c = 0 then imUnit 0 else 0) x
  simp only [curvatureForm, Pi.smul_apply, h, sub_zero]
  fin_cases a <;> simp [coordForm, Ring.lie_def, neg_smul, smul_smul]

/-- The profile lies strictly between `0` and `1`. -/
theorem ramp_pos (t : ℝ) : 0 < ramp t := Real.sigmoid_pos _

/-- The derivative of the profile is `2 s (1 - s)`. -/
theorem hasDerivAt_ramp (t : ℝ) : HasDerivAt ramp (2 * ramp t * (1 - ramp t)) t := by
  have h := (Real.hasDerivAt_sigmoid (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
  exact h.congr_deriv (by simp only [ramp]; ring)

/-- The profile is smooth. -/
theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  (contDiff_sigmoid.of_le le_top).comp (contDiff_const.mul contDiff_id)

/-- The logistic function is at most the exponential. -/
theorem sigmoid_le_exp (y : ℝ) : Real.sigmoid y ≤ Real.exp y := by
  rw [Real.sigmoid, ← neg_neg y, Real.exp_neg (-y), neg_neg]
  exact inv_anti₀ (Real.exp_pos _) (le_add_of_nonneg_left zero_le_one)

/-- The derivative of the perturbation term at the zero connection is zero. -/
theorem deriv_perturbation_zero (t : ℝ) (b : Form) (k : Fin 3) (x : ℍ[ℝ]) :
    deriv (fun s : ℝ => perturbation t (s • b) k x) 0 = 0 := by
  have hq : DifferentiableAt ℝ (fun s : ℝ => (∑ a, ‖s • b a x - ramp t • coordForm a x‖ ^ 2) *
      ∑ a, ‖b a x‖ ^ 2) 0 := by
    refine (DifferentiableAt.fun_sum fun a _ => ?_).mul_const _
    exact (((differentiableAt_id).smul_const (b a x)).sub_const _).norm_sq ℝ
  have h1 := (((hasDerivAt_pow 2 (0 : ℝ)).mul hq.hasDerivAt).smul_const (1 : ℍ[ℝ])).const_add
    ((2 * ramp t ^ 2) • coordForm k x)
  refine HasDerivAt.deriv ((h1.congr_deriv (by simp)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_))
  simp only [perturbation, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ← Finset.mul_sum, Pi.mul_apply]
  congr 2
  ring

/-- The section `f(t) i θ₀` is admissible at the zero connection when `f` and `f'` are
exponentially small. -/
theorem coordSection_mem {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {C : ℝ}
    (hC : ∀ t, |f t| ≤ C * Real.exp (-2 * |t|) ∧ |deriv f t| ≤ C * Real.exp (-2 * |t|)) :
    (fun t => restrict (slices t) (0, f t • coordForm)) ∈
      cobordismSections slices (fun _ _ => 1) perturbation 0 := by
  set u : PairPath := fun t => restrict (slices t) (0, f t • coordForm) with hu
  have hu1 : ∀ t, (u t).1 = 0 := fun t => by simp [hu, restrict]
  have hu2 : ∀ t k x, ‖x‖ = 1 → (u t).2 k x = f t • coordForm k x := fun t k x hx => by
    simp [hu, restrict, Set.indicator_of_mem (mem_sphere_zero_iff_norm.2 hx)]
  have hsmooth : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g →
      IsSmoothSection slices fun t => restrict (slices t) (0, g t • coordForm) := fun g hg => by
    refine ⟨contDiffOn_const (c := (0 : ℍ[ℝ])) |>.congr fun p _ => by simp [restrict],
      fun a => ((hg.comp contDiff_fst).smul (contDiff_const (c := coordForm a 0))).contDiffOn.congr
        fun p hp => Set.indicator_of_mem (show ‖p.2‖⁻¹ • p.2 ∈ slices p.1 from hp) _, fun t x => ⟨by simp [restrict], fun _ => by simp [restrict],
        fun a => ⟨?_, fun hx => Set.indicator_of_notMem hx _⟩⟩⟩
    by_cases hx : x ∈ slices t
    · simp [restrict, Set.indicator_of_mem hx, re_coordForm]
    · simp [restrict, Set.indicator_of_notMem hx]
  have hop : cobordismOperator slices (fun _ _ => 1) perturbation 0 u =
      fun t => restrict (slices t) (0, (deriv f t - 2 * f t) • coordForm) := by
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
      by_cases hx : x ∈ slices t
    · have hx1 := mem_sphere_zero_iff_norm.1 hx
      rw [cobordismOperator_fst _ _ _ _ hx1]
      have hc : ∀ k, frameDeriv k ((u t).2 k) x = 0 := fun k => by
        rw [frameDeriv_congr_sphere k (g := fun _ => f t • coordForm k x)
          (fun y hy => hu2 t k y hy) hx1, frameDeriv_const]
      simp [hu1, hc, restrict, Ring.lie_def]
    · simp only [cobordismOperator, restrict, Set.indicator_of_notMem hx]
    · have hx1 := mem_sphere_zero_iff_norm.1 hx
      have hc : ∀ a b, frameDeriv a ((u t).2 b) x = 0 := fun a b => by
        rw [frameDeriv_congr_sphere a (g := fun _ => f t • coordForm b x)
          (fun y hy => hu2 t b y hy) hx1, frameDeriv_const]
      have hd : deriv (fun s => (u s).2 k x) t = deriv f t • coordForm k x := by
        rw [show (fun s => (u s).2 k x) = fun s => f s • coordForm k x from
          funext fun s => hu2 s k x hx1]
        exact (((hf.differentiable (by simp)).differentiableAt.hasDerivAt).smul_const _).deriv
      simp only [cobordismOperator, restrict, Set.indicator_of_mem hx]
      have hz : ∀ a, frameDeriv a (0 : ℍ[ℝ] → ℍ[ℝ]) x = 0 := fun a => frameDeriv_const a 0 x
      simp [PointCylinder.selfDualPart_round, electric, covDeriv, covCurl, hc, hd, hu1, hz,
        hu2 t k x hx1, deriv_perturbation_zero, Ring.lie_def, sub_smul, mul_smul]
      module
    · simp only [cobordismOperator, restrict, Set.indicator_of_notMem hx]
  refine ⟨hsmooth f hf, ⟨2, two_pos, C, fun t x hx => le_trans (le_of_eq ?_) (hC t).1⟩, ?_⟩
  · have hx1 := mem_sphere_zero_iff_norm.1 hx
    simp only [formNorm, hu1, hu2 t _ x hx1, inv_one]
    simp [Matrix.one_apply, Fin.sum_univ_three, coordForm, norm_smul, norm_imUnit,
      Real.sqrt_sq_eq_abs]
  rw [hop]
  have hf' : ContDiff ℝ ∞ fun t => deriv f t - 2 * f t :=
    (contDiff_infty_iff_deriv.1 hf).2.sub (contDiff_const.mul hf)
  refine ⟨hsmooth _ hf', 2, two_pos, 6 * C, fun t x hx => ?_⟩
  have hb : |deriv f t - 2 * f t| ≤ 3 * C * Real.exp (-2 * |t|) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two]
    nlinarith [(hC t).1, (hC t).2]
  have hle : selfDualNorm (fun _ _ => 1) (fun t => restrict (slices t)
      (0, (deriv f t - 2 * f t) • coordForm)) t x ≤ 2 * |deriv f t - 2 * f t| := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    simp only [restrict, Set.indicator_of_mem hx, inv_one]
    simp [Matrix.one_apply, Fin.sum_univ_three, coordForm, norm_smul, norm_imUnit]
    nlinarith [sq_nonneg (deriv f t - 2 * f t), sq_abs (deriv f t - 2 * f t)]
  calc _ ≤ 2 * |deriv f t - 2 * f t| := hle
    _ ≤ 2 * (3 * C * Real.exp (-2 * |t|)) := by linarith
    _ = 6 * C * Real.exp (-2 * |t|) := by ring

/-- The ramp solves the equations from `0` to `i θ₀`. -/
theorem isCobordismInstanton_connection :
    IsCobordismInstanton slices (fun _ _ => 1) perturbation 0 0 0 0 coordForm connection := by
  refine ⟨?_, fun t k x hx => ?_⟩
  · set χ : ℝ → ℝ := fun t => Real.smoothTransition (t - 1) with hχdef
    have hχ : ContDiff ℝ ∞ χ :=
      Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
    have he : (fun t => restrict (slices t) (connection t - reference 0 0 0 0 coordForm t)) =
        fun t => restrict (slices t) (0, (ramp t - χ t) • coordForm) := by
      funext t
      congr 1
      refine Prod.ext ?_ ?_ <;> simp [connection, reference, χ, sub_smul]
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      (contDiff_infty_iff_deriv.1 hχ).2.continuous.continuousOn
    have hχ0 : ∀ t, t < 1 ∨ 2 < t → deriv χ t = 0 := fun t ht => by
      rcases ht with ht | ht
      · refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
        filter_upwards [Iio_mem_nhds ht] with r hr using
          Real.smoothTransition.zero_of_nonpos (by linarith [Set.mem_Iio.1 hr])
      · refine ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
        filter_upwards [Ioi_mem_nhds ht] with r hr using
          Real.smoothTransition.one_of_one_le (by linarith [Set.mem_Ioi.1 hr])
    have hone : ∀ t, t ∈ Set.Icc (0 : ℝ) 2 → 1 ≤ Real.exp 4 * Real.exp (-2 * |t|) :=
      fun t ht => by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by rw [abs_of_nonneg ht.1]; linarith [ht.2])
    have hbig : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
    rw [he]
    refine coordSection_mem (contDiff_ramp.sub hχ) (C := Real.exp 4 * (2 + max D 0)) fun t => ?_
    set e := Real.exp (-2 * |t|)
    have he0 : 0 < e := Real.exp_pos _
    have hD0 : 0 ≤ max D 0 := le_max_right _ _
    have hs : ramp t * (1 - ramp t) ≤ e := by
      have h0 := ramp_pos t
      have h1 : ramp t ≤ 1 := Real.sigmoid_le_one _
      rcases le_total t 0 with ht | ht
      · have h2 : ramp t ≤ e := (sigmoid_le_exp _).trans_eq (by
          simp only [e, abs_of_nonpos ht]; ring_nf)
        nlinarith
      · have h2 : 1 - ramp t ≤ e := by
          rw [ramp, ← Real.sigmoid_neg]
          exact (sigmoid_le_exp _).trans_eq (by simp only [e, abs_of_nonneg ht]; ring_nf)
        nlinarith
    constructor
    · have h0 := ramp_pos t
      have h1 : ramp t ≤ 1 := Real.sigmoid_le_one _
      have hc0 := Real.smoothTransition.nonneg (t - 1)
      have hc1 := Real.smoothTransition.le_one (t - 1)
      refine le_trans ?_ (le_of_eq (mul_right_comm _ _ _).symm)
      rcases le_or_gt t 0 with ht | ht
      · have h2 : ramp t ≤ e := (sigmoid_le_exp _).trans_eq (by
          simp only [e, abs_of_nonpos ht]; ring_nf)
        rw [show χ t = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero,
          abs_of_pos h0]
        nlinarith [mul_nonneg he0.le hD0]
      · rcases le_or_gt t 2 with ht' | ht'
        · have h2 : |ramp t - χ t| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
          have h3 := hone t ⟨ht.le, ht'⟩
          nlinarith [mul_nonneg he0.le hD0]
        · have h2 : 1 - ramp t ≤ e := by
            rw [ramp, ← Real.sigmoid_neg]
            exact (sigmoid_le_exp _).trans_eq (by simp only [e, abs_of_pos ht]; ring_nf)
          rw [show χ t = 1 from Real.smoothTransition.one_of_one_le (by linarith), abs_sub_comm,
            abs_of_nonneg (by linarith)]
          nlinarith [mul_nonneg he0.le hD0]
    · rw [deriv_fun_sub (hasDerivAt_ramp t).differentiableAt
        (hχ.differentiable (by simp)).differentiableAt, (hasDerivAt_ramp t).deriv]
      refine (abs_sub _ _).trans ?_
      have h0 : |2 * ramp t * (1 - ramp t)| ≤ 2 * e := by
        rw [abs_of_nonneg (show 0 ≤ 2 * ramp t * (1 - ramp t) from
          mul_nonneg (by linarith [ramp_pos t]) (sub_nonneg.2 (Real.sigmoid_le_one _))), mul_assoc]
        linarith
      have hχb : |deriv χ t| ≤ max D 0 * (Real.exp 4 * e) := by
        by_cases ht : t ∈ Set.Icc (1 : ℝ) 2
        · calc |deriv χ t| ≤ max D 0 := (hD t ht).trans (le_max_left _ _)
            _ ≤ max D 0 * (Real.exp 4 * e) :=
              le_mul_of_one_le_right hD0 (hone t ⟨by linarith [ht.1], ht.2⟩)
        · rw [hχ0 t (by rcases not_and_or.1 ht with h | h
                        · exact Or.inl (not_le.1 h)
                        · exact Or.inr (not_le.1 h)), abs_zero]
          positivity
      nlinarith
  · have hx1 := mem_sphere_zero_iff_norm.1 hx
    have hd : deriv (fun s => (connection s).2 k x) t =
        (2 * ramp t * (1 - ramp t)) • coordForm k x :=
      ((hasDerivAt_ramp t).smul_const _).deriv
    rw [PointCylinder.selfDualPart_round, curvatureElectric, hd]
    have hz : frameDeriv k (0 : ℍ[ℝ] → ℍ[ℝ]) x = 0 := frameDeriv_const k 0 x
    simp only [connection, curvatureForm_smul_coordForm, perturbation, covDeriv]
    simp [Ring.lie_def, hz]
    module

/-- A solution of the equations `E + ε F + η P = 0`, with values as sections have them near the
reference connection, has the slices of the ramp, and both signs are `1`. -/
theorem eq_connection {A : PairPath} {p q ε η : ℝ} (hη : η ≠ 0)
    (hsec : IsSmoothSection slices fun t => restrict (slices t)
      (A t - reference 0 0 0 (p • coordForm) (q • coordForm) t))
    (heq : ∀ t k x, ‖x‖ = 1 → curvatureElectric A t k x + ε • curvatureForm (A t).2 k x +
      η • perturbation t (A t).2 k x = 0) :
    (∀ t k x, ‖x‖ = 1 → (A t).2 k x = ramp t • coordForm k x) ∧ ε = 1 ∧ η = 1 := by
  set S := {p : ℝ × ℍ[ℝ] | ‖p.2‖⁻¹ • p.2 ∈ sphere (0 : ℍ[ℝ]) 1}
  set χ : ℝ → ℝ := fun t =>
    Real.smoothTransition (-t) * p + Real.smoothTransition (t - 1) * q with hχdef
  have hχ : ContDiff ℝ ∞ χ :=
    ((Real.smoothTransition.contDiff.comp contDiff_neg).mul contDiff_const).add
      ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul contDiff_const)
  obtain ⟨hs1, hs2, hs3⟩ := hsec
  have hval : ∀ t x, ‖x‖ = 1 → ((A t).1 x).re = 0 ∧ ∀ a, ((A t).2 a x).re = 0 := by
    intro t x hx
    have hmem := mem_sphere_zero_iff_norm.2 hx
    obtain ⟨h1, -, h2⟩ := hs3 t x
    simp only [restrict, Set.indicator_of_mem hmem] at h1 h2
    refine ⟨by simpa [reference] using h1, fun a => ?_⟩
    simpa [reference, re_coordForm] using (h2 a).1
  have hc : ContDiffOn ℝ ∞ (fun r : ℝ × ℍ[ℝ] => (A r.1).1 (‖r.2‖⁻¹ • r.2)) S :=
    hs1.congr fun r hr => by
      have hr' : ‖r.2‖⁻¹ • r.2 ∈ slices r.1 := hr
      simp [restrict, Set.indicator_of_mem hr', reference]
  have hB : ∀ a, ContDiffOn ℝ ∞ (fun r : ℝ × ℍ[ℝ] => (A r.1).2 a (‖r.2‖⁻¹ • r.2)) S := fun a =>
    ((hs2 a).add (((hχ.comp contDiff_fst).smul
      (contDiff_const (c := coordForm a 0))).contDiffOn)).congr fun r hr => by
        have hr' : ‖r.2‖⁻¹ • r.2 ∈ slices r.1 := hr
        by_cases ha : a = 0 <;>
          simp [restrict, Set.indicator_of_mem hr', reference, χ, coordForm, ha, add_smul, mul_smul]
  have hmem : ∀ (s : ℝ) (x : ℍ[ℝ]), ‖x‖ = 1 → (s, x) ∈ S := fun s x hx => by simp [S, hx]
  have hline : ∀ a x, ‖x‖ = 1 → Differentiable ℝ fun s => (A s).2 a x := fun a x hx => by
    have h0 : ContDiff ℝ ∞ fun s : ℝ => (s, x) := contDiff_id.prodMk contDiff_const
    have h1 := (hB a).comp (h0.contDiffOn (s := Set.univ)) fun s _ => hmem s x hx
    simp only [Function.comp_def, hx, inv_one, one_smul, contDiffOn_univ] at h1
    exact h1.differentiable (by norm_num)
  have hsm1 : ∀ t, SmoothOn (A t).1 (sphere 0 1) := fun t =>
    hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx => hx
  have hsm2 : ∀ t a, SmoothOn ((A t).2 a) (sphere 0 1) := fun t a =>
    (hB a).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx => hx
  -- the curvature is imaginary
  have hreF : ∀ (f : ℍ[ℝ] → ℍ[ℝ]) (a : Fin 3) (x : ℍ[ℝ]), SmoothOn f (sphere 0 1) →
      (∀ y, ‖y‖ = 1 → (f y).re = 0) → ‖x‖ = 1 → (frameDeriv a f x).re = 0 := by
    intro f a x hf hre hx
    have h := hasDerivAt_comp_frameCurve_of_smoothOn hf a hx 0
    exact re_deriv_eq_zero (fun s => hre _ (by rw [norm_frameCurve, hx])) h.differentiableAt
  have hlie : ∀ u v : ℍ[ℝ], (⁅u, v⁆).re = 0 := fun u v => by
    simp [Ring.lie_def]
    ring
  have hdich : ∀ t x, ‖x‖ = 1 →
      (∀ a, (A t).2 a x = ramp t • coordForm a x) ∨ ∀ a, (A t).2 a x = 0 := by
    intro t x hx
    have h := congrArg QuaternionAlgebra.re (heq t 0 x hx)
    simp only [curvatureElectric, curvatureForm, covDeriv, perturbation, Quaternion.re_add,
      Quaternion.re_sub, Quaternion.re_smul, hlie, re_coordForm, Quaternion.re_one,
      re_deriv_eq_zero (fun s => (hval s x hx).2 0) ((hline 0 x hx) t),
      hreF _ _ x (hsm2 t _) (fun y hy => (hval t y hy).2 _) hx,
      hreF _ _ x (hsm1 t) (fun y hy => (hval t y hy).1) hx, (hval t x hx).2 _,
      smul_eq_mul, mul_zero, sub_zero, add_zero, zero_add, mul_one, Quaternion.re_zero,
      mul_eq_zero, hη, false_or] at h
    rcases h with h | h
    · exact Or.inl fun a => sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).1 h a (Finset.mem_univ a))))
    · exact Or.inr fun a => norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).1 h a (Finset.mem_univ a)))
  set ψ : ℝ → ℍ[ℝ] → ℝ := fun t x => ⟪(A t).2 0 x, imUnit 0⟫ with hψdef
  have hψ : ∀ t x, ‖x‖ = 1 → ψ t x = 0 ∨ ψ t x = ramp t := fun t x hx => by
    rcases hdich t x hx with h | h
    · right
      simp [hψdef, h 0, coordForm, real_inner_smul_left, norm_imUnit]
    · left
      simp [hψdef, h 0]
  have hψ0 : ∀ t x, ‖x‖ = 1 → ψ t x ≠ ramp t → ∀ a, (A t).2 a x = 0 := fun t x hx hne a => by
    rcases hdich t x hx with h | h
    · exact absurd (by simp [hψdef, h 0, coordForm, real_inner_smul_left, norm_imUnit]) hne
    · exact h a
  -- the pairing of an equation with `i` on a slice
  have hint : ∀ (t K : ℝ),
      (∀ x, ‖x‖ = 1 → ⟪frameDeriv 0 (A t).1 x, imUnit 0⟫ = K) → K = 0 := by
    intro t K hK
    have h0 := sphereIntegral_frameDeriv ((hsm1 t).inner_const (imUnit 0)) 0
    rw [sphereIntegral_congr (F' := fun _ => K) fun x hx => by
      rw [frameDeriv_inner_const (hsm1 t) _ _ hx, hK x hx], sphereIntegral_const] at h0
    exact (mul_eq_zero.1 h0).resolve_right sphereIntegral_one_pos.ne'
  have hfull : ∀ t k x, ‖x‖ = 1 → (A t).2 k x = ramp t • coordForm k x := by
    intro t
    by_cases hne : ∃ x₀, ‖x₀‖ = 1 ∧ ψ t x₀ ≠ ramp t
    · exfalso
      obtain ⟨x₀, hx₀, hx₀'⟩ := hne
      have hz0 := (hψ t x₀ hx₀).resolve_right hx₀'
      have hall : ∀ x, ‖x‖ = 1 → ψ t x ≠ ramp t := by
        intro x hx hxe
        have hrank : 1 < Module.rank ℝ ℍ[ℝ] := by
          rw [← Module.finrank_eq_rank]
          norm_cast
          simp [Quaternion.finrank_eq_four]
        have hc : ContinuousOn (ψ t) (sphere (0 : ℍ[ℝ]) 1) :=
          ((hsm2 t 0).inner_const (imUnit 0)).continuousOn subset_rfl
        obtain ⟨y, hy, hye⟩ := (isPreconnected_sphere hrank (0 : ℍ[ℝ]) 1).intermediate_value
          (mem_sphere_zero_iff_norm.2 hx₀) (mem_sphere_zero_iff_norm.2 hx) hc
          (show ramp t / 2 ∈ Set.Icc (ψ t x₀) (ψ t x) by
            rw [hz0, hxe]; exact ⟨by linarith [ramp_pos t], by linarith [ramp_pos t]⟩)
        rcases hψ t y (mem_sphere_zero_iff_norm.1 hy) with h | h <;> linarith [ramp_pos t]
      have hzero : ∀ a x, ‖x‖ = 1 → (A t).2 a x = 0 := fun a x hx => hψ0 t x hx (hall x hx) a
      have hd : ∀ x, ‖x‖ = 1 → deriv (fun s => (A s).2 0 x) t = 0 := fun x hx => by
        refine ((hasDerivAt_const t (0 : ℍ[ℝ])).congr_of_eventuallyEq ?_).deriv
        have hd0 : Continuous fun s => ψ s x - ramp s :=
          ((hline 0 x hx).continuous.inner continuous_const).sub contDiff_ramp.continuous
        filter_upwards [hd0.continuousAt.eventually_ne (sub_ne_zero.2 (hall x hx))] with s hs
          using hψ0 s x hx (sub_ne_zero.1 hs) 0
      have hk := hint t (η * (2 * ramp t ^ 2)) fun x hx => by
        have h := congrArg (fun v => ⟪v, imUnit 0⟫) (heq t 0 x hx)
        have hf : ∀ b c : Fin 3, frameDeriv b ((A t).2 c) x = 0 := fun b c => by
          rw [frameDeriv_congr_sphere b (g := fun _ => 0) (fun y hy => hzero c y hy) hx,
            frameDeriv_const]
        simp [curvatureElectric, curvatureForm, covDeriv, perturbation, hd x hx, hf,
          hzero _ x hx, Ring.lie_def, coordForm, inner_add_left, inner_neg_left,
          real_inner_smul_left, norm_imUnit] at h
        linarith
      exact mul_ne_zero hη (by positivity [ramp_pos t]) hk
    · intro k x hx
      push Not at hne
      rcases hdich t x hx with h | h
      · exact h k
      · have h0 := hne x hx
        simp [hψdef, h 0] at h0
        linarith [ramp_pos t]
  have hlin : ∀ t, (2 - 2 * ε) * ramp t + (2 * η - 2) * ramp t ^ 2 = 0 := fun t => by
    refine hint t _ fun x hx => ?_
    have h := congrArg (fun v => ⟪v, imUnit 0⟫) (heq t 0 x hx)
    have hd : deriv (fun s => (A s).2 0 x) t =
        (2 * ramp t * (1 - ramp t)) • coordForm 0 x := by
      rw [show (fun s => (A s).2 0 x) = fun s => ramp s • coordForm 0 x from
        funext fun s => hfull s 0 x hx]
      exact ((hasDerivAt_ramp t).smul_const _).deriv
    have hf : ∀ b c : Fin 3, frameDeriv b ((A t).2 c) x = 0 := fun b c => by
      rw [frameDeriv_congr_sphere b (g := fun _ => ramp t • coordForm c x)
        (fun y hy => hfull t c y hy) hx, frameDeriv_const]
    simp only [curvatureElectric, covDeriv, hd, curvatureForm, hf, hfull t _ x hx, perturbation,
      inner_add_left, inner_sub_left, real_inner_smul_left, coordForm] at h
    have hzero : ∀ y : ℍ[ℝ], ⁅(0 : ℍ[ℝ]), y⁆ = 0 := fun y => by simp [Ring.lie_def]
    simp [inner_lie_smul_left, norm_imUnit, hzero] at h
    linarith
  have h0 := hlin 0
  have h1 := hlin 1
  have hlt : ramp 0 < ramp 1 := Real.sigmoid_strictMono (by norm_num)
  have hp0 := ramp_pos 0
  have hp1 := ramp_pos 1
  have hη1 : 2 * η - 2 = 0 := by
    have h : (2 * η - 2) * (ramp 1 - ramp 0) * (ramp 1 * ramp 0) = 0 := by
      linear_combination ramp 0 * h1 - ramp 1 * h0
    rcases mul_eq_zero.1 h with h | h
    · exact (mul_eq_zero.1 h).resolve_right (sub_pos.2 hlt).ne'
    · exact absurd h (mul_pos hp1 hp0).ne'
  have hε1 : 2 - 2 * ε = 0 := by
    rw [hη1, zero_mul, add_zero] at h0
    exact (mul_eq_zero.1 h0).resolve_right hp0.ne'
  exact ⟨hfull, by linarith, by linarith⟩

/-- No solution runs from `i θ₀` to `0`. -/
theorem not_isDecaying_reversed {A : PairPath}
    (hsec : IsSmoothSection slices fun t => restrict (slices t)
      (A t - reference 0 0 0 coordForm 0 t))
    (heq : ∀ t k x, ‖x‖ = 1 → curvatureElectric A t k x + curvatureForm (A t).2 k x +
      perturbation t (A t).2 k x = 0) :
    ¬IsDecaying slices (formNorm fun _ _ => 1)
      fun t => restrict (slices t) (A t - reference 0 0 0 coordForm 0 t) := by
  rintro ⟨δ, hδ, C, hC⟩
  obtain ⟨hfull, -⟩ := eq_connection (A := A) (p := 1) (q := 0) (ε := 1) one_ne_zero
    (by simpa using hsec) fun t k x hx => by simpa using heq t k x hx
  set R := max 1 (2 * |C| / δ)
  have hR : 1 ≤ R := le_max_left _ _
  have h1 : 2 * |C| ≤ R * δ := (div_le_iff₀ hδ).1 (le_max_right _ _)
  have h := hC (-R) 1 (mem_sphere_zero_iff_norm.2 norm_one)
  have hrr : ramp (-R) ≤ 1 / 4 := by
    refine (sigmoid_le_exp _).trans ?_
    refine (Real.exp_le_exp.2 (show 2 * -R ≤ -2 by linarith)).trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num,
      Real.exp_add]
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hlow : 3 / 4 ≤ formNorm (fun _ _ => 1)
      (fun t => restrict (slices t) (A t - reference 0 0 0 coordForm 0 t)) (-R) 1 := by
    refine Real.le_sqrt_of_sq_le ?_
    simp only [restrict, Set.indicator_of_mem
      (show (1 : ℍ[ℝ]) ∈ slices (-R) from mem_sphere_zero_iff_norm.2 norm_one), reference,
      Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
    simp [Matrix.one_apply, Fin.sum_univ_three, hfull _ _ 1 norm_one, coordForm,
      Real.smoothTransition.one_of_one_le hR,
      Real.smoothTransition.zero_of_nonpos (show -R - 1 ≤ 0 by linarith)]
    have hsub : ‖ramp (-R) • imUnit 0 - imUnit 0‖ ^ 2 = (ramp (-R) - 1) ^ 2 := by
      rw [show ramp (-R) • imUnit 0 - imUnit 0 = (ramp (-R) - 1) • imUnit 0 by
        rw [sub_smul, one_smul], norm_smul, norm_imUnit, mul_one, Real.norm_eq_abs, sq_abs]
    rw [hsub]
    nlinarith [sq_nonneg ((A (-R)).1 1).re, sq_nonneg ‖(A (-R)).1 1‖]
  have hexp : C * Real.exp (-δ * |(-R)|) ≤ 1 / 2 := by
    rw [abs_neg, abs_of_pos (zero_lt_one.trans_le hR), neg_mul, Real.exp_neg]
    have h2 := Real.add_one_le_exp (δ * R)
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith [le_abs_self C]
  linarith

end RampInstanton

end SingularInstanton
