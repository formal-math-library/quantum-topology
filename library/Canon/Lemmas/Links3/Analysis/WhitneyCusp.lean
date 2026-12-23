/-
The normal form of a family of functions of one variable near a cusp.
-/
import Canon.Lemmas.Links3.Analysis.EvenFunction
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.ParametricMorse
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Whitney's normal form of a cusp

Let `f (u, v)` be a smooth family of functions of `v` with the critical points `u = -3 v²`.  By
Whitney's theorem on even functions the critical values are those of `c (u) + e (u) (v³ + u v)` for
smooth functions `c` and `e`, and the two families differ by a change of the variable `v`.

## Main results

* `Published3.exists_cusp_form`: the normal form.
-/

open Set Filter
open scoped ContDiff Topology

namespace Published3

/-- A continuous function whose product with the variable vanishes near the origin vanishes near the
origin. -/
theorem eventually_eq_zero_of_mul {X : ℝ → ℝ} (hX : Continuous X)
    (h : ∀ᶠ v : ℝ in 𝓝 0, v * X v = 0) : ∀ᶠ v : ℝ in 𝓝 0, X v = 0 := by
  have h1 : ∀ᶠ v : ℝ in 𝓝[≠] 0, X v = 0 := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hv hv0
    exact (mul_eq_zero.1 hv).resolve_left hv0
  have h2 : X 0 = 0 := tendsto_nhds_unique_of_eventuallyEq
    ((hX.tendsto 0).mono_left nhdsWithin_le_nhds) tendsto_const_nhds h1
  exact (eventually_nhdsWithin_iff.1 h1).mono fun v hv => by
    rcases eq_or_ne v 0 with rfl | h
    exacts [h2, hv h]

variable {f : ℝ × ℝ → ℝ}

/-- The derivative of a function along the curve `u = -3 v²`. -/
theorem hasDerivAt_parabola (hf : ContDiff ℝ ∞ f) (v : ℝ) :
    HasDerivAt (fun v : ℝ => f (-3 * v ^ 2, v))
      (-6 * v * fderiv ℝ f (-3 * v ^ 2, v) (1, 0) + fderiv ℝ f (-3 * v ^ 2, v) (0, 1)) v := by
  have h1 : HasDerivAt (fun v : ℝ => (-3 * v ^ 2, v)) (-6 * v, 1) v := by
    have h2 : HasDerivAt (fun v : ℝ => -3 * v ^ 2) (-6 * v) v :=
      ((hasDerivAt_pow 2 v).const_mul (-3)).congr_deriv (by norm_num; ring)
    exact h2.prodMk (hasDerivAt_id v)
  refine ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt v h1).congr_deriv ?_
  rw [show ((-6 * v, 1) : ℝ × ℝ) = (-6 * v) • (1, 0) + (0, 1) by simp, map_add, map_smul,
    smul_eq_mul]

/-- The critical values of a family with the critical points `u = -3 v²`. -/
theorem exists_critical_values (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ᶠ v : ℝ in 𝓝 0, fderiv ℝ f (-3 * v ^ 2, v) (0, 1) = 0) :
    ∃ c e : ℝ → ℝ, ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ e ∧
      e 0 = fderiv ℝ (fun p => fderiv ℝ f p (1, 0)) 0 (0, 1) ∧
      ∀ᶠ v : ℝ in 𝓝 0, f (-3 * v ^ 2, v) = c (-3 * v ^ 2) + e (-3 * v ^ 2) * (-2 * v ^ 3) := by
  have hV : ContDiff ℝ ∞ fun v : ℝ => f (-3 * v ^ 2, v) := hf.comp (by fun_prop)
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_contDiff_eq_add_mul hV
  have hL : ContDiff ℝ ∞ fun p => fderiv ℝ f p (1, 0) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hB1 := SmoothDivision.contDiff_hadamard hB 0
  have hdA : ContDiff ℝ ∞ (deriv A) := (contDiff_infty_iff_deriv.1 hA).2
  have hdB : ContDiff ℝ ∞ (deriv B) := (contDiff_infty_iff_deriv.1 hB).2
  have hnear : ∀ᶠ v : ℝ in 𝓝 0, |v| ≤ 1 :=
    (continuous_abs.tendsto 0).eventually_le_const (by simp)
  -- the derivative of the critical values in two ways
  have h1 : ∀ᶠ v : ℝ in 𝓝 0, 2 * v * deriv A (v ^ 2) + (B (v ^ 2) + 2 * v ^ 2 * deriv B (v ^ 2)) =
      -6 * v * fderiv ℝ f (-3 * v ^ 2, v) (1, 0) := by
    filter_upwards [h0, (eventually_eventually_nhds.2 hnear)] with v hv hv1
    have h2 := hasDerivAt_parabola hf v
    rw [hv, add_zero] at h2
    have h3 : HasDerivAt (fun v : ℝ => v ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
    have h4 := (((hA.differentiable (by simp) _).hasDerivAt.comp v h3).add ((hasDerivAt_id v).mul
      ((hB.differentiable (by simp) _).hasDerivAt.comp v h3))).congr_of_eventuallyEq
        (hv1.mono fun w hw => hAB w hw)
    rw [← h4.unique h2]
    simp
    ring
  have hB0 : B 0 = 0 := by simpa using h1.self_of_nhds
  have hB2 : ∀ t, B t = t * SmoothDivision.hadamard B 0 t := fun t => by
    have h := SmoothDivision.sub_mul_hadamard hB 0 t
    rw [sub_zero, hB0, sub_zero] at h
    exact h.symm
  have h2 : ∀ᶠ v : ℝ in 𝓝 0, 2 * deriv A (v ^ 2) + v * (SmoothDivision.hadamard B 0 (v ^ 2) +
      2 * deriv B (v ^ 2)) + 6 * fderiv ℝ f (-3 * v ^ 2, v) (1, 0) = 0 := by
    have c1 := hdA.continuous
    have c2 := hdB.continuous
    have c3 := hB1.continuous
    have c4 := hL.continuous
    refine eventually_eq_zero_of_mul (((continuous_const.mul (c1.comp (continuous_pow 2))).add
      (continuous_id.mul ((c3.comp (continuous_pow 2)).add (continuous_const.mul
        (c2.comp (continuous_pow 2)))))).add (continuous_const.mul (c4.comp (by fun_prop)))) ?_
    filter_upwards [h1] with v hv
    rw [hB2 (v ^ 2)] at hv
    linear_combination hv
  -- its derivative at the origin
  have h3 : SmoothDivision.hadamard B 0 0 =
      -2 * fderiv ℝ (fun p => fderiv ℝ f p (1, 0)) 0 (0, 1) := by
    have e1 : HasDerivAt (fun v : ℝ => v ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    have e2 : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → HasDerivAt (fun v : ℝ => g (v ^ 2)) 0 0 :=
      fun {g} hg => ((hg.differentiable (by simp) ((0 : ℝ) ^ 2)).hasDerivAt.comp (0 : ℝ)
        e1).congr_deriv (mul_zero _)
    have e3 := hasDerivAt_parabola hL 0
    have e4 := (((e2 hdA).const_mul 2).add ((hasDerivAt_id (0 : ℝ)).mul
      ((e2 hB1).add ((e2 hdB).const_mul 2)))).add (e3.const_mul 6)
    have e5 := e4.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h2)
    have e6 : ((-3 * (0 : ℝ) ^ 2, (0 : ℝ)) : ℝ × ℝ) = 0 := by simp
    rw [e6] at e5
    simp [← SmoothDivision.hadamard_self B 0] at e5
    linarith
  refine ⟨fun u => A (-u / 3), fun u => -SmoothDivision.hadamard B 0 (-u / 3) / 2,
    hA.comp (by fun_prop), ((hB1.comp (by fun_prop)).neg).div_const 2, ?_, ?_⟩
  · simp [h3]
  · filter_upwards [hnear] with v hv
    have h4 : -(-3 * v ^ 2) / 3 = v ^ 2 := by ring
    simp only [h4]
    rw [hAB v hv, hB2]
    ring

/-- **Whitney's normal form of a cusp**: a family with the critical points `u = -3 v²` is, in
another coordinate `Z` instead of `v`, the family `c (u) + e (u) (Z³ + u Z)`. -/
theorem exists_cusp_form (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ᶠ v : ℝ in 𝓝 0, fderiv ℝ f (-3 * v ^ 2, v) (0, 1) = 0)
    (h1 : fderiv ℝ (fun p => fderiv ℝ f p (0, 1)) 0 (1, 0) ≠ 0) :
    ∃ (c e : ℝ → ℝ) (Z : ℝ × ℝ → ℝ), ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ Z ∧ e 0 ≠ 0 ∧
      Z 0 = 0 ∧ fderiv ℝ Z 0 (0, 1) = 1 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 0, f p = c p.1 + e p.1 * (Z p ^ 3 + p.1 * Z p) := by
  obtain ⟨c, e, hc, he, he0, hV⟩ := exists_critical_values hf h0
  have hsymm : fderiv ℝ (fun p => fderiv ℝ f p (0, 1)) 0 (1, 0) =
      fderiv ℝ (fun p => fderiv ℝ f p (1, 0)) 0 (0, 1) := by
    have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) 0
    have h2 : ∀ u w : ℝ × ℝ, fderiv ℝ (fun p => fderiv ℝ f p u) 0 w = fderiv ℝ (fderiv ℝ f) 0 w u :=
      fun u w => by simp [fderiv_clm_apply hd (differentiableAt_const u)]
    rw [h2, h2]
    exact hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top) _ _
  rw [hsymm, ← he0] at h1
  -- the difference of the two families vanishes to first order along the critical points
  have hm : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 ^ 3 + p.1 * p.2 := by fun_prop
  have hD : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p - (c p.1 + e p.1 * (p.2 ^ 3 + p.1 * p.2)) :=
    hf.sub ((hc.comp contDiff_fst).add ((he.comp contDiff_fst).mul hm))
  set D : ℝ × ℝ → ℝ := fun p => f p - (c p.1 + e p.1 * (p.2 ^ 3 + p.1 * p.2)) with hDdef
  have hD0 : ∀ᶠ v : ℝ in 𝓝 0, D (-3 * v ^ 2, v) = 0 := hV.mono fun v hv => by
    simp only [hDdef, hv]
    ring
  have hDv : ∀ v : ℝ, fderiv ℝ D (-3 * v ^ 2, v) (0, 1) = fderiv ℝ f (-3 * v ^ 2, v) (0, 1) := by
    intro v
    have e1 : HasDerivAt (fun t : ℝ => (-3 * v ^ 2, t)) (0, 1) v :=
      (hasDerivAt_const v _).prodMk (hasDerivAt_id v)
    have e2 := (hD.differentiable (by simp) (-3 * v ^ 2, v)).hasFDerivAt.comp_hasDerivAt v e1
    have e3 := (hf.differentiable (by simp) (-3 * v ^ 2, v)).hasFDerivAt.comp_hasDerivAt v e1
    have e4 : HasDerivAt (fun t : ℝ => c (-3 * v ^ 2) + e (-3 * v ^ 2) *
        (t ^ 3 + -3 * v ^ 2 * t)) 0 v := by
      refine ((((hasDerivAt_pow 3 v).add ((hasDerivAt_id v).const_mul (-3 * v ^ 2))).const_mul
        (e (-3 * v ^ 2))).const_add (c (-3 * v ^ 2))).congr_deriv ?_
      norm_num
    have e5 := e2.unique (e3.sub e4)
    rwa [sub_zero] at e5
  have hDu : ∀ᶠ v : ℝ in 𝓝 0, fderiv ℝ D (-3 * v ^ 2, v) (1, 0) = 0 := by
    refine eventually_eq_zero_of_mul ((((hD.fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const).continuous).comp (by fun_prop)) ?_
    filter_upwards [hD0.eventually_nhds, h0] with v hv hv0
    have e1 := (hasDerivAt_parabola hD v).unique
      ((hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq hv)
    rw [hDv, hv0] at e1
    linarith
  -- so it is a multiple of the square of `u + 3 v²`
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => D (p.2 - 3 * p.1 ^ 2, p.1) := hD.comp (by fun_prop)
  obtain ⟨K, hK, -, hT⟩ := ParametricMorse.exists_taylor hG (s := fun _ => 0) contDiff_const
  have hDK : ∀ᶠ p : ℝ × ℝ in 𝓝 0,
      D p = (p.1 + 3 * p.2 ^ 2) ^ 2 * K (p.2, p.1 + 3 * p.2 ^ 2) := by
    have ht : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto 0
    filter_upwards [ht.eventually hD0, ht.eventually hDu] with p hp hpu
    have e1 := hT p.2 (p.1 + 3 * p.2 ^ 2)
    have e2 : HasDerivAt (fun r : ℝ => (r - 3 * p.2 ^ 2, p.2)) (1, 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).sub_const _).prodMk (hasDerivAt_const _ _)
    have e3 : fderiv ℝ (fun p : ℝ × ℝ => D (p.2 - 3 * p.1 ^ 2, p.1)) (p.2, 0) (0, 1) = 0 := by
      rw [← ParametricMorse.deriv_eq_fderiv_apply hG]
      have e4 := (hD.differentiable (by simp) (0 - 3 * p.2 ^ 2, p.2)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) e2
      have e5 : (0 : ℝ) - 3 * p.2 ^ 2 = -3 * p.2 ^ 2 := by ring
      rw [e5, hpu] at e4
      exact e4.deriv
    have e5 : 0 - 3 * p.2 ^ 2 = -3 * p.2 ^ 2 := by ring
    have e6 : p.1 + 3 * p.2 ^ 2 - 3 * p.2 ^ 2 = p.1 := by ring
    simp only [zero_add, e3, mul_zero, e5, e6, hp, add_zero] at e1
    exact e1
  -- the change of the variable
  have hΦ : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => e (q.1.2 - 3 * q.1.1 ^ 2) *
      (q.2 + 3 * q.1.1 * q.2 ^ 2 + q.1.2 * q.2 ^ 3) - K q.1 := by
    refine ((he.comp ?_).mul ?_).sub (hK.comp contDiff_fst) <;> fun_prop
  obtain ⟨ξ, ε, δ, hε, -, -, hξ, -, hξe⟩ := ParametricMorse.exists_contDiff_implicit hΦ
    (p₀ := 0) (y₀ := K 0 / e 0) (by simp [mul_div_cancel₀, h1]) (by
      have e1 : (fun y : ℝ => e ((0 : ℝ × ℝ).2 - 3 * (0 : ℝ × ℝ).1 ^ 2) *
          (y + 3 * (0 : ℝ × ℝ).1 * y ^ 2 + (0 : ℝ × ℝ).2 * y ^ 3) - K 0) =
          fun y => e 0 * y - K 0 := by
        funext y
        simp
      show deriv (fun y : ℝ => e ((0 : ℝ × ℝ).2 - 3 * (0 : ℝ × ℝ).1 ^ 2) *
          (y + 3 * (0 : ℝ × ℝ).1 * y ^ 2 + (0 : ℝ × ℝ).2 * y ^ 3) - K 0) _ ≠ 0
      have e2 : HasDerivAt (fun y : ℝ => e 0 * y - K 0) (e 0 * 1) (K 0 / e 0) :=
        ((hasDerivAt_id (K 0 / e 0)).const_mul (e 0)).sub_const (K 0)
      rw [e1, e2.deriv, mul_one]
      exact h1) one_pos
  have hξ' : ContDiff ℝ ∞ fun p : ℝ × ℝ => ξ (p.2, p.1 + 3 * p.2 ^ 2) := hξ.comp (by fun_prop)
  have hZ : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 + (p.1 + 3 * p.2 ^ 2) * ξ (p.2, p.1 + 3 * p.2 ^ 2) :=
    contDiff_snd.add (ContDiff.mul (by fun_prop) hξ')
  refine ⟨c, e, _, hc, he, hZ, h1, by simp, ?_, ?_⟩
  · refine (ParametricMorse.deriv_eq_fderiv_apply hZ 0 0).symm.trans ?_
    have e1 : HasDerivAt (fun y : ℝ => 0 + 3 * y ^ 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).const_add 0
    have e2 : HasDerivAt (fun y : ℝ => ξ (y, 0 + 3 * y ^ 2)) _ 0 :=
      ((hξ'.comp (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)).differentiable (by simp)
        0).hasDerivAt
    have e3 := (hasDerivAt_id (0 : ℝ)).add (e1.mul e2)
    refine (e3.deriv).trans ?_
    simp
  · have ht : Tendsto (fun p : ℝ × ℝ => (p.2, p.1 + 3 * p.2 ^ 2)) (𝓝 0) (𝓝 0) := by
      refine Continuous.tendsto' (by fun_prop) _ _ ?_
      simp
    filter_upwards [hDK, ht.eventually (Metric.ball_mem_nhds 0 hε)] with p hp hp2
    have e1 := (hξe _ hp2).2.1
    have e2 : p.1 + 3 * p.2 ^ 2 - 3 * p.2 ^ 2 = p.1 := by ring
    simp only [e2] at e1
    simp only [hDdef] at hp
    linear_combination hp - (p.1 + 3 * p.2 ^ 2) ^ 2 * e1

/-- The Morse lemma in one variable. -/
theorem exists_comp_eq_sq {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (h0 : σ 0 = 0) (h1 : deriv σ 0 = 0)
    (h2 : deriv (deriv σ) 0 ≠ 0) :
    ∃ (k : ℝ) (y : ℝ → ℝ), |k| = 1 ∧ ContDiff ℝ ∞ y ∧ y 0 = 0 ∧ 0 < deriv y 0 ∧
      ∀ᶠ t : ℝ in 𝓝 0, σ (y t) = k * t ^ 2 / 2 := by
  have hF : ContDiff ℝ ∞ fun q : PUnit.{1} × ℝ => σ q.2 := hσ.comp contDiff_snd
  have hF1 : (fun q : PUnit.{1} × ℝ => fderiv ℝ (fun q : PUnit.{1} × ℝ => σ q.2) q (0, 1)) =
      fun q => deriv σ q.2 :=
    funext fun q => (ParametricMorse.deriv_eq_fderiv_apply hF q.1 q.2).symm
  have hd : ContDiff ℝ ∞ fun q : PUnit.{1} × ℝ => deriv σ q.2 :=
    (contDiff_infty_iff_deriv.1 hσ).2.comp contDiff_snd
  obtain ⟨k, Y, hk, hY, hY0, hY1, -, hYe⟩ := ParametricMorse.exists_square hF (p₀ := 0) (y₀ := 0)
    ((congrFun hF1 (0, 0)).trans h1) (by
      rw [hF1, ← ParametricMorse.deriv_eq_fderiv_apply hd]
      exact h2)
  refine ⟨k, fun t => Y (0, t), hk, hY.comp (by fun_prop), hY0, ?_, ?_⟩
  · rwa [ParametricMorse.deriv_eq_fderiv_apply hY]
  · have ht : Tendsto (fun t : ℝ => ((0 : PUnit.{1}), t)) (𝓝 0) (𝓝 (0, 0)) :=
      Continuous.tendsto (by fun_prop) 0
    filter_upwards [ht.eventually hYe] with t ht
    simpa [hY0, h0] using ht

/-- **Whitney's normal form of a cusp**: a family of functions with a smooth curve of critical
points that touches the fibre to first order is, in other coordinates, the family
`c (u) + e (u) (Z³ + u Z)`. -/
theorem exists_cusp_form_of_curve {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (h0 : σ 0 = 0) (h1 : deriv σ 0 = 0) (h2 : deriv (deriv σ) 0 ≠ 0)
    (hc : ∀ᶠ y : ℝ in 𝓝 0, fderiv ℝ φ (σ y, y) (0, 1) = 0)
    (h3 : fderiv ℝ (fun p => fderiv ℝ φ p (0, 1)) 0 (1, 0) ≠ 0) :
    ∃ (k : ℝ) (y c e : ℝ → ℝ) (Z : ℝ × ℝ → ℝ), |k| = 1 ∧ ContDiff ℝ ∞ y ∧ ContDiff ℝ ∞ c ∧
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ Z ∧ y 0 = 0 ∧ 0 < deriv y 0 ∧ e 0 ≠ 0 ∧ Z 0 = 0 ∧
      fderiv ℝ Z 0 (0, 1) = 1 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 0, φ (-k / 6 * p.1, y p.2) = c p.1 + e p.1 * (Z p ^ 3 + p.1 * Z p) := by
  obtain ⟨k, y, hk, hy, hy0, hy1, hye⟩ := exists_comp_eq_sq hσ h0 h1 h2
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ (-k / 6 * p.1, y p.2) :=
    hφ.comp ((contDiff_const.mul contDiff_fst).prodMk (hy.comp contDiff_snd))
  have hfd : ∀ p : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => φ (-k / 6 * p.1, y p.2)) p (0, 1) =
      deriv y p.2 * fderiv ℝ φ (-k / 6 * p.1, y p.2) (0, 1) := fun p => by
    rw [← ParametricMorse.deriv_eq_fderiv_apply hf]
    have e1 : HasDerivAt (fun t : ℝ => (-k / 6 * p.1, y t)) (0, deriv y p.2) p.2 :=
      (hasDerivAt_const p.2 _).prodMk (hy.differentiable (by simp) p.2).hasDerivAt
    refine ((hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt p.2 e1).deriv.trans ?_
    rw [show ((0, deriv y p.2) : ℝ × ℝ) = deriv y p.2 • (0, 1) by simp, map_smul, smul_eq_mul]
  have hcrit : ∀ᶠ v : ℝ in 𝓝 0,
      fderiv ℝ (fun p : ℝ × ℝ => φ (-k / 6 * p.1, y p.2)) (-3 * v ^ 2, v) (0, 1) = 0 := by
    have ht : Tendsto y (𝓝 0) (𝓝 0) := by simpa [hy0] using hy.continuous.tendsto 0
    filter_upwards [hye, ht.eventually hc] with v hv1 hv2
    have e1 : -k / 6 * (-3 * v ^ 2) = σ (y v) := by
      rw [hv1]
      ring
    rw [hfd, e1, hv2, mul_zero]
  have hmix : fderiv ℝ (fun p => fderiv ℝ (fun p : ℝ × ℝ => φ (-k / 6 * p.1, y p.2)) p (0, 1)) 0
      (1, 0) ≠ 0 := by
    have hψ : ContDiff ℝ ∞ fun p => fderiv ℝ φ p (0, 1) :=
      (hφ.fderiv_right (by simp)).clm_apply contDiff_const
    have e1 : HasDerivAt (fun u : ℝ => (u, (0 : ℝ))) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _)
    have e2 : HasDerivAt (fun u : ℝ => (-k / 6 * u, (0 : ℝ))) (-k / 6, 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-k / 6)).prodMk
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have e3 : ((-k / 6 * 0, (0 : ℝ)) : ℝ × ℝ) = 0 := by simp
    have e4 := HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (-k / 6 * u, (0 : ℝ))) (0 : ℝ)
      (hψ.differentiable (by simp) (-k / 6 * 0, (0 : ℝ))).hasFDerivAt e2
    rw [e3, show ((-k / 6, 0) : ℝ × ℝ) = (-k / 6) • (1, 0) by simp, map_smul, smul_eq_mul] at e4
    have e5 := HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (u, (0 : ℝ))) (0 : ℝ)
      (((hf.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiff_const (c := ((0, 1) : ℝ × ℝ)))).differentiable (by simp)
          ((0 : ℝ), (0 : ℝ))).hasFDerivAt e1
    have e6 := e5.unique ((e4.const_mul (deriv y 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => (hfd (u, 0)).trans (by rw [hy0]; rfl)))
    exact fun h0 => mul_ne_zero hy1.ne' (mul_ne_zero (div_ne_zero (neg_ne_zero.2 hk0)
      (by norm_num)) h3) (e6.symm.trans h0)
  obtain ⟨c, e, Z, hc', he, hZ, he0, hZ0, hZ1, h⟩ := exists_cusp_form hf hcrit hmix
  exact ⟨k, y, c, e, Z, hk, hy, hc', he, hZ, hy0, hy1, he0, hZ0, hZ1, h⟩

end Published3
