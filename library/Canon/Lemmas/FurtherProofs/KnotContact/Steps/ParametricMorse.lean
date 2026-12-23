/-
The Morse lemma in one variable, with parameters in a finite-dimensional space.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Analysis.ImplicitSmooth
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Morse lemma with parameters

Let `F` be a smooth function of parameters and of one real variable, with a nondegenerate critical
point in the variable.  For nearby parameters there is a critical point near it, and `F` is the sum
of its critical value and of `± v ^ 2 / 2`, in a coordinate `v` that depends smoothly on the
parameters.  For one parameter and given critical points see also `ParametricMorse.exists_tipChart`.

## Main results

* `ParametricMorse.exists_taylor`: Taylor's formula of second order at points that depend on the
  parameters.
* `ParametricMorse.exists_square`: the Morse lemma.
* `ParametricMorse.fderiv_graph`: the derivative of a function along a graph.
-/

open Filter
open scoped ContDiff Topology

noncomputable section

namespace ParametricMorse

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Taylor's formula of second order in the last variable, at points that depend smoothly on the
parameters. -/
theorem exists_taylor {F : P × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {s : P → ℝ} (hs : ContDiff ℝ ∞ s) :
    ∃ C : P × ℝ → ℝ, ContDiff ℝ ∞ C ∧
      (∀ p, C (p, 0) = fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) (p, s p) (0, 1) / 2) ∧
      ∀ p y, F (p, s p + y) = F (p, s p) + y * fderiv ℝ F (p, s p) (0, 1) + y ^ 2 * C (p, y) := by
  have hD : ContDiff ℝ ∞ fun q => fderiv ℝ F q (0, 1) :=
    (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have hD' : ContDiff ℝ ∞ fun q => fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) q (0, 1) :=
    (hD.fderiv_right (by simp)).clm_apply contDiff_const
  have hd : ∀ {Φ : P × ℝ → ℝ}, ContDiff ℝ ∞ Φ → ∀ (p : P) (y r : ℝ),
      HasDerivAt (fun r => Φ (p, s p + r * y)) (y * fderiv ℝ Φ (p, s p + r * y) (0, 1)) r := by
    intro Φ hΦ p y r
    have h := ((hΦ.differentiable (by simp)) (p, s p + r * y)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_const r p).prodMk (((hasDerivAt_id r).mul_const y).const_add (s p)))
    rwa [show ((0 : P), 1 * y) = y • ((0 : P), (1 : ℝ)) by simp, map_smul, smul_eq_mul] at h
  refine ⟨fun q => ∫ r in (0 : ℝ)..1, (1 - r) *
    fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) (q.1, s q.1 + r * q.2) (0, 1), ?_, fun p => ?_,
    fun p y => ?_⟩
  · refine contDiff_intervalIntegral_of_contDiff ((contDiff_const.sub contDiff_snd).mul
      (hD'.comp ?_))
    fun_prop
  · have h : ∫ r in (0 : ℝ)..1, (1 - r) = 1 / 2 := by
      rw [intervalIntegral.integral_sub (by simp) (by simp)]
      norm_num
    simp only [mul_zero, add_zero, intervalIntegral.integral_mul_const, h]
    ring
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun r => (1 - r) * (y * fderiv ℝ F (p, s p + r * y) (0, 1)) + F (p, s p + r * y))
      (f' := fun r => y ^ 2 * ((1 - r) *
        fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) (p, s p + r * y) (0, 1))) (fun r _ => ?_) ?_
    · rw [intervalIntegral.integral_const_mul] at h
      simp only [h, one_mul, zero_mul, add_zero, sub_self, sub_zero]
      ring
    · refine ((((hasDerivAt_id r).const_sub 1).mul ((hd hD p y r).const_mul y)).add
        (hd hF p y r)).congr_deriv ?_
      simp
      ring
    · refine Continuous.intervalIntegrable ?_ _ _
      have := hD'.continuous
      fun_prop

/-- **The Morse lemma in one variable, with parameters.**  Near a nondegenerate critical point a
function of a real variable and of parameters is the sum of a function of the parameters and of
`± v ^ 2 / 2`, where `v` is a coordinate that depends smoothly on the parameters. -/
theorem exists_square [FiniteDimensional ℝ P] {F : P × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {p₀ : P}
    {y₀ : ℝ} (h1 : fderiv ℝ F (p₀, y₀) (0, 1) = 0)
    (h2 : fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) (p₀, y₀) (0, 1) ≠ 0) :
    ∃ (κ : ℝ) (Y : P × ℝ → ℝ), |κ| = 1 ∧ ContDiff ℝ ∞ Y ∧ Y (p₀, 0) = y₀ ∧
      0 < fderiv ℝ Y (p₀, 0) (0, 1) ∧
      (∀ᶠ p in 𝓝 p₀, fderiv ℝ F (p, Y (p, 0)) (0, 1) = 0) ∧
      ∀ᶠ q in 𝓝 (p₀, 0), F (q.1, Y q) = F (q.1, Y (q.1, 0)) + κ * q.2 ^ 2 / 2 := by
  have hD : ContDiff ℝ ∞ fun q => fderiv ℝ F q (0, 1) :=
    (hF.fderiv_right (by simp)).clm_apply contDiff_const
  obtain ⟨s, ε₁, _, hε₁, _, _, hs, hs0, hsz⟩ := exists_contDiff_implicit hD h1
    (by rwa [deriv_eq_fderiv_apply hD]) one_pos
  obtain ⟨C, hC, hC0, hT⟩ := exists_taylor hF hs
  have hC0' : C (p₀, 0) ≠ 0 := by
    rw [hC0, hs0]
    exact div_ne_zero h2 two_ne_zero
  obtain ⟨κ, hκ, hκC⟩ : ∃ κ : ℝ, |κ| = 1 ∧ 0 < κ * C (p₀, 0) := by
    rcases lt_or_gt_of_ne hC0' with h | h
    · exact ⟨-1, by simp, by linarith⟩
    · exact ⟨1, by simp, by linarith⟩
  have hκ2 : κ * κ = 1 := by rw [← abs_mul_abs_self, hκ, one_mul]
  set w₀ : ℝ := (√(2 * (κ * C (p₀, 0))))⁻¹ with hw₀
  have hw₀pos : 0 < w₀ := by positivity
  have hw₀C : 2 * (κ * C (p₀, 0)) * w₀ ^ 2 = 1 := by
    rw [hw₀, inv_pow, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]
  have hΦ : ContDiff ℝ ∞ fun q : (P × ℝ) × ℝ =>
      2 * (κ * C (q.1.1, q.1.2 * q.2)) * q.2 ^ 2 - 1 := by fun_prop
  obtain ⟨w, ε₂, _, hε₂, _, _, hw, hw0, hwz⟩ := exists_contDiff_implicit hΦ (p₀ := (p₀, 0))
    (y₀ := w₀) (by simp [hw₀C]) (by
      have h : HasDerivAt (fun y : ℝ => 2 * (κ * C (p₀, 0)) * y ^ 2 - 1)
          (2 * (κ * C (p₀, 0)) * (2 * w₀)) w₀ := by
        simpa using (((hasDerivAt_id w₀).pow 2).const_mul (2 * (κ * C (p₀, 0)))).sub_const 1
      simp only [zero_mul]
      rw [h.deriv]
      positivity) one_pos
  refine ⟨κ, fun q => s q.1 + q.2 * w q, hκ, (hs.comp contDiff_fst).add (contDiff_snd.mul hw),
    by simp [hs0], ?_, ?_, ?_⟩
  · have h : HasFDerivAt (fun q : P × ℝ => s q.1 + q.2 * w q) _ (p₀, 0) :=
      ((hs.differentiable (by simp) p₀).hasFDerivAt.comp (p₀, (0 : ℝ)) hasFDerivAt_fst).add
        (hasFDerivAt_snd.mul (hw.differentiable (by simp) (p₀, (0 : ℝ))).hasFDerivAt)
    rw [h.fderiv]
    simpa [hw0] using hw₀pos
  · filter_upwards [Metric.ball_mem_nhds p₀ hε₁] with p hp
    simpa using (hsz p hp).2.1
  · filter_upwards [Metric.ball_mem_nhds (p₀, (0 : ℝ)) (lt_min hε₁ hε₂)] with ⟨p, v⟩ hq
    have hz := (hwz (p, v) (hq.trans_le (min_le_right _ _))).2.1
    have hp : dist p p₀ < ε₁ :=
      ((le_max_left _ _).trans_lt (Prod.dist_eq.symm.trans_lt hq)).trans_le (min_le_left _ _)
    have hc : fderiv ℝ F (p, s p) (0, 1) = 0 := (hsz p hp).2.1
    simp only [zero_mul, add_zero] at hz ⊢
    rw [hT, hc]
    linear_combination κ * v ^ 2 / 2 * hz - v ^ 2 * w (p, v) ^ 2 * C (p, v * w (p, v)) * hκ2

/-- The derivative of a function along a graph. -/
theorem fderiv_graph {Φ : P × ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {S : P → ℝ} (hS : ContDiff ℝ ∞ S)
    (p u : P) : fderiv ℝ (fun p => Φ (p, S p)) p u =
      fderiv ℝ Φ (p, S p) (u, 0) + fderiv ℝ S p u * fderiv ℝ Φ (p, S p) (0, 1) := by
  have h := (hΦ.differentiable (by simp) (p, S p)).hasFDerivAt.comp p
    ((hasFDerivAt_id p).prodMk (hS.differentiable (by simp) p).hasFDerivAt)
  rw [HasFDerivAt.fderiv (f := fun p => Φ (p, S p)) h, ← smul_eq_mul, ← map_smul, ← map_add]
  simp

end ParametricMorse

end
