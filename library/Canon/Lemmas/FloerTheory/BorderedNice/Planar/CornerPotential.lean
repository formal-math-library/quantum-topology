/-
The potential of a disc with marked corners.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Cell
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The potential of a disc with corners

For angles `a 0 < a 1 < ... < a (2 s) = a 0 + 2 π` the harmonic measure of the arcs
`(a (2 i), a (2 i + 1))` is a smooth function on the open disc with values in `[0, 1]` that tends
to one on these arcs and to zero on the others, and its differential is at most a multiple of the
sum of the inverse distances to the corners.  It is the sum of the differences, over the arcs, of
`arg (1 - conj c z) / π + a / (2 π)` at `c = circlePoint a`.

## Main results

* `FloerTheory.BorderedNice.exists_cornerPotential`: the potential.
-/

open Complex Metric Filter Set
open scoped Topology Real ComplexConjugate ContDiff

noncomputable section

namespace FloerTheory.BorderedNice

/-- The angle at `z` of the arc that ends at the angle `a`, in turns. -/
def arcAngle (z : ℂ) (a : ℝ) : ℝ :=
  arg (1 - conj (circlePoint a) * z) / π + a / (2 * π)

/-- The point `1 - conj c z` is in the right half plane for `z` in the closed disc other than
`c`. -/
theorem one_sub_conj_mul_re_pos {c z : ℂ} (hc : ‖c‖ = 1) (hz : ‖z‖ ≤ 1) (hne : z ≠ c) :
    0 < (1 - conj c * z).re := by
  have hn : ‖conj c * z‖ = ‖z‖ := by rw [norm_mul, norm_conj, hc, one_mul]
  have hle : (conj c * z).re ≤ 1 := (re_le_norm _).trans (hn.trans_le hz)
  rw [sub_re, one_re, sub_pos]
  refine hle.lt_of_ne fun h => hne ?_
  have him : (conj c * z).im = 0 := by
    have := Complex.sq_norm (conj c * z)
    rw [normSq_apply, hn, h] at this
    nlinarith [norm_nonneg z, mul_self_nonneg (conj c * z).im]
  have h1 : conj c * z = 1 := Complex.ext (by rw [h, one_re]) (by rw [him, one_im])
  have hcc : c * conj c = 1 := by rw [mul_conj']; simp [hc]
  calc z = c * conj c * z := by rw [hcc, one_mul]
    _ = c := by rw [mul_assoc, h1, mul_one]

/-- The angle increases along the circle. -/
theorem monotone_arcAngle {z : ℂ} (hz : ‖z‖ < 1) : Monotone (arcAngle z) := by
  have hd : ∀ a : ℝ, HasDerivAt (arcAngle z)
      (((1 - ‖z‖ ^ 2) / (2 * π)) / ‖1 - conj (circlePoint a) * z‖ ^ 2) a := by
    intro a
    set q : ℂ := conj (circlePoint a) * z with hq
    have hqn : ‖q‖ = ‖z‖ := by rw [hq, norm_mul, norm_conj, norm_circlePoint, one_mul]
    have hne : z ≠ circlePoint a := fun e => hz.ne (e ▸ norm_circlePoint a)
    have hre : 0 < (1 - q).re := one_sub_conj_mul_re_pos (norm_circlePoint a) hz.le hne
    have hconj : ∀ b : ℝ, conj (circlePoint b) = Complex.exp (-((b : ℂ) * I)) := fun b => by
      rw [circlePoint, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
    have he : HasDerivAt (fun b : ℝ => 1 - conj (circlePoint b) * z) (I * q) a := by
      simp only [hconj]
      have h1 : HasDerivAt (fun b : ℝ => Complex.exp (-((b : ℂ) * I)))
          (Complex.exp (-((a : ℂ) * I)) * -I) a := by
        simpa using ((((hasDerivAt_id (a : ℂ)).mul_const I).neg).cexp).comp_ofReal
      exact ((h1.mul_const z).const_sub 1).congr_deriv (by rw [hq, hconj a]; ring)
    have him : HasDerivAt (fun b : ℝ => arg (1 - conj (circlePoint b) * z))
        (I * q / (1 - q)).im a := by
      have := imCLM.hasFDerivAt.comp_hasDerivAt a (he.clog_real (mem_slitPlane_iff.2 (.inl hre)))
      simpa [Function.comp_def, log_im] using this
    have key := (him.div_const π).add ((hasDerivAt_id a).div_const (2 * π))
    refine (key.congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun b => by simp [arcAngle])
    have hD : normSq (1 - q) ≠ 0 := by
      refine normSq_pos.2 (fun e => ?_) |>.ne'
      rw [e] at hre
      simp at hre
    have him' : (I * q / (1 - q)).im = (q.re - normSq q) / normSq (1 - q) := by
      rw [div_im, normSq_apply q]
      simp only [mul_re, mul_im, I_re, I_im, sub_re, sub_im, one_re, one_im]
      field_simp
      ring
    have hsq : normSq (1 - q) = 1 - 2 * q.re + normSq q := by
      simp only [normSq_apply, sub_re, sub_im, one_re, one_im]
      ring
    rw [← hqn, Complex.sq_norm, Complex.sq_norm, him']
    field_simp
    rw [hsq]
    ring
  refine monotone_of_deriv_nonneg (fun a => (hd a).differentiableAt) fun a => ?_
  rw [(hd a).deriv]
  have : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz.le
  exact div_nonneg (div_nonneg (by linarith) (by positivity)) (sq_nonneg _)

/-- The angle at a point of the circle is constant off that point. -/
theorem arcAngle_circlePoint {t a : ℝ} (h₁ : t - 2 * π < a) (h₂ : a < t + 2 * π) (hne : a ≠ t) :
    arcAngle (circlePoint t) a = (t - π) / (2 * π) + if t < a then 1 else 0 := by
  set θ : ℝ := if t < a then t - a + 2 * π else t - a with hθ
  have hθ0 : 0 < θ ∧ θ < 2 * π := by
    rw [hθ]
    split_ifs with h
    · exact ⟨by linarith, by linarith⟩
    · have := lt_of_le_of_ne (not_lt.1 h) hne
      exact ⟨by linarith, by linarith⟩
  have hmul : conj (circlePoint a) * circlePoint t = Complex.exp ((θ : ℂ) * I) := by
    rw [circlePoint, circlePoint, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I,
      ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    rw [hθ]
    split_ifs
    · exact ⟨-1, by push_cast; ring⟩
    · exact ⟨0, by push_cast; ring⟩
  have hform : 1 - Complex.exp ((θ : ℂ) * I) = ((2 * Real.sin (θ / 2) : ℝ) : ℂ) *
      (Complex.cos (((θ - π) / 2 : ℝ) : ℂ) + Complex.sin (((θ - π) / 2 : ℝ) : ℂ) * I) := by
    rw [Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have e1 : (θ - π) / 2 = θ / 2 - π / 2 := by ring
    have e2 : θ = 2 * (θ / 2) := by ring
    rw [e1, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    conv_lhs => rw [e2]
    rw [Real.sin_two_mul, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq (θ / 2)
    apply Complex.ext <;>
      simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
        one_re, one_im, neg_re, neg_im, ofReal_neg] <;> nlinarith
  have harg : arg (1 - conj (circlePoint a) * circlePoint t) = (θ - π) / 2 := by
    rw [hmul, hform]
    refine arg_mul_cos_add_sin_mul_I (mul_pos two_pos ?_) ⟨by linarith [Real.pi_pos], by linarith⟩
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [arcAngle, harg, hθ]
  have := Real.pi_ne_zero
  split_ifs
  · field_simp; ring
  · field_simp; ring

/-- The angle is smooth in the point off the end. -/
theorem contDiffAt_arcAngle {z : ℂ} {a : ℝ} (hz : ‖z‖ ≤ 1) (hne : z ≠ circlePoint a) :
    ContDiffAt ℝ ∞ (fun w => arcAngle w a) z := by
  have hlog : ContDiffAt ℝ ∞ (fun w => Complex.log (1 - conj (circlePoint a) * w)) z :=
    ((contDiffAt_log (n := ∞) (mem_slitPlane_iff.2
      (.inl (one_sub_conj_mul_re_pos (norm_circlePoint a) hz hne)))).restrict_scalars ℝ).comp z
        (f := fun w : ℂ => 1 - conj (circlePoint a) * w) (by fun_prop)
  have := (imCLM.contDiff.contDiffAt.comp z hlog).div_const π |>.add
    (contDiffAt_const (c := a / (2 * π)))
  simpa [arcAngle, Function.comp_def, log_im] using this

/-- The differential of the angle is at most the inverse of the distance to the end. -/
theorem norm_fderiv_arcAngle_le {z : ℂ} {a : ℝ} (hz : ‖z‖ ≤ 1) (hne : z ≠ circlePoint a) :
    ‖fderiv ℝ (fun w => arcAngle w a) z‖ ≤ ‖z - circlePoint a‖⁻¹ := by
  set c := circlePoint a
  have hd : HasDerivAt (fun w => Complex.log (1 - conj c * w)) (-conj c / (1 - conj c * z)) z := by
    have h1 : HasDerivAt (fun w => 1 - conj c * w) (-conj c) z := by
      simpa using ((hasDerivAt_id z).const_mul (conj c)).const_sub 1
    exact h1.clog (mem_slitPlane_iff.2 (.inl (one_sub_conj_mul_re_pos (norm_circlePoint a) hz hne)))
  have hf := imCLM.hasFDerivAt.comp z (hd.hasFDerivAt.restrictScalars ℝ)
  have h2 := ((hf.mul_const π⁻¹).add_const (a / (2 * π)))
  have heq : (fun w => arcAngle w a) =
      fun w => (imCLM ∘ fun w => Complex.log (1 - conj c * w)) w * π⁻¹ + a / (2 * π) := by
    funext w
    simp [arcAngle, log_im, div_eq_mul_inv, c]
  rw [heq, h2.fderiv, norm_smul]
  have hden : ‖1 - conj c * z‖ = ‖z - c‖ := by
    have hcc : c * conj c = 1 := by rw [mul_conj']; simp [c, norm_circlePoint]
    have : z - c = -c * (1 - conj c * z) := by linear_combination (-z) * hcc
    rw [this, norm_mul, norm_neg, norm_circlePoint, one_mul]
  refine mul_le_of_le_one_left (by positivity) ?_ |>.trans ?_
  · rw [Real.norm_eq_abs, abs_of_pos (by positivity), inv_le_one₀ Real.pi_pos]
    linarith [Real.two_le_pi]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [Complex.imCLM_norm, one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, norm_mul, norm_div, norm_neg, norm_conj, hden]
  rw [norm_circlePoint, one_div, mul_comm]

/-- The angle of a whole turn. -/
theorem arcAngle_add_two_pi (z : ℂ) (a : ℝ) : arcAngle z (a + 2 * π) = arcAngle z a + 1 := by
  have hc : circlePoint (a + 2 * π) = circlePoint a := by
    rw [circlePoint, circlePoint]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [arcAngle, arcAngle, hc]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- **The potential.**  There is a smooth function on the disc with values in `[0, 1]` that tends
to one on the arcs `(a (2 i), a (2 i + 1))` and to zero on the others, with differential bounded by
the inverse distances to the ends. -/
theorem exists_cornerPotential (s : ℕ) (a : ℕ → ℝ) (ha : ∀ i < 2 * s, a i < a (i + 1))
    (hlast : a (2 * s) = a 0 + 2 * π) :
    ∃ (P₀ : ℂ → ℝ) (C₀ : ℝ), ContDiffOn ℝ ∞ P₀ (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, P₀ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ P₀ z‖ ≤
        C₀ * ∑ c ∈ (Finset.range (2 * s)).image (fun i => circlePoint (a i)), ‖z - c‖⁻¹) ∧
      ∀ i < s,
        (∀ t ∈ Ioo (a (2 * i)) (a (2 * i + 1)),
          Tendsto P₀ (𝓝[ball 0 1] (circlePoint t)) (𝓝 1)) ∧
        ∀ t ∈ Ioo (a (2 * i + 1)) (a (2 * i + 2)),
          Tendsto P₀ (𝓝[ball 0 1] (circlePoint t)) (𝓝 0) := by
  classical
  set P₀ : ℂ → ℝ := fun z =>
    ∑ i ∈ Finset.range s, (arcAngle z (a (2 * i + 1)) - arcAngle z (a (2 * i))) with hP₀
  set S := (Finset.range (2 * s)).image fun i => circlePoint (a i)
  have hmono : ∀ i j, i ≤ j → j ≤ 2 * s → a i ≤ a j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ m _ ih => exact fun h => (ih (by omega)).trans (ha m (by omega)).le
  have hball : ∀ z ∈ ball (0 : ℂ) 1, ‖z‖ ≤ 1 ∧ ∀ b, z ≠ circlePoint b := fun z hz =>
    ⟨(mem_ball_zero_iff.1 hz).le, fun b e =>
      (mem_ball_zero_iff.1 hz).ne (e ▸ norm_circlePoint b)⟩
  refine ⟨P₀, 2 * s, ?_, fun z hz => ?_, fun z hz => ?_, fun i hi => ?_⟩
  · intro z hz
    obtain ⟨h1, h2⟩ := hball z hz
    exact (ContDiffAt.sum fun i _ =>
      (contDiffAt_arcAngle h1 (h2 _)).sub (contDiffAt_arcAngle h1 (h2 _))).contDiffWithinAt
  · have hm := monotone_arcAngle (mem_ball_zero_iff.1 hz)
    refine ⟨Finset.sum_nonneg fun i hi => sub_nonneg.2 (hm (ha _ ?_).le), ?_⟩
    · have := Finset.mem_range.1 hi; omega
    calc P₀ z ≤ ∑ i ∈ Finset.range s, (arcAngle z (a (2 * (i + 1))) - arcAngle z (a (2 * i))) :=
          Finset.sum_le_sum fun i hi => sub_le_sub_right (hm (ha _ (by
            have := Finset.mem_range.1 hi; omega)).le) _
      _ = 1 := by
        rw [Finset.sum_range_sub (fun i => arcAngle z (a (2 * i))), hlast, arcAngle_add_two_pi,
          mul_zero]
        ring
  · obtain ⟨h1, h2⟩ := hball z hz
    have hterm : ∀ j < 2 * s, ‖fderiv ℝ (fun w => arcAngle w (a j)) z‖ ≤
        ∑ c ∈ S, ‖z - c‖⁻¹ := fun j hj =>
      (norm_fderiv_arcAngle_le h1 (h2 _)).trans (Finset.single_le_sum
        (f := fun c => ‖z - c‖⁻¹) (fun c _ => by positivity)
        (Finset.mem_image_of_mem _ (Finset.mem_range.2 hj)))
    have hd : ∀ j, DifferentiableAt ℝ (fun w => arcAngle w (a j)) z := fun j =>
      (contDiffAt_arcAngle h1 (h2 _)).differentiableAt (by simp)
    have hdl : ∀ l ∈ Finset.range s, DifferentiableAt ℝ
        (fun w => arcAngle w (a (2 * l + 1)) - arcAngle w (a (2 * l))) z :=
      fun l _ => (hd _).sub (hd _)
    rw [hP₀, fderiv_fun_sum hdl]
    refine (norm_sum_le_of_le _ (n := fun _ => 2 * ∑ c ∈ S, ‖z - c‖⁻¹) fun i hi => ?_).trans ?_
    · rw [fderiv_fun_sub (hd _) (hd _)]
      have := Finset.mem_range.1 hi
      exact (norm_sub_le _ _).trans
        ((add_le_add (hterm _ (by omega)) (hterm _ (by omega))).trans_eq (by ring))
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact le_of_eq (by ring)
  · have key : ∀ t, a 0 < t → t < a 0 + 2 * π → (∀ j < 2 * s, a j ≠ t) →
        Tendsto P₀ (𝓝[ball 0 1] (circlePoint t)) (𝓝 (∑ l ∈ Finset.range s,
          ((if t < a (2 * l + 1) then 1 else 0) - if t < a (2 * l) then (1 : ℝ) else 0))) := by
      intro t h1 h2 hne
      have hin : ∀ j < 2 * s, t - 2 * π < a j ∧ a j < t + 2 * π ∧
          circlePoint t ≠ circlePoint (a j) := fun j hj => by
        have hj1 := hmono 0 j (Nat.zero_le j) hj.le
        have hj2 := hlast ▸ hmono j (2 * s) hj.le le_rfl
        refine ⟨by linarith, by linarith, fun e => hne j hj ?_⟩
        obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
        have hm' : t = a j + m * (2 * π) := by simpa using congrArg Complex.im hm
        have hm0 : m = 0 := by
          have h3 : ((m : ℝ)) < 1 := by
            by_contra! hc; nlinarith [Real.pi_pos]
          have h4 : (-1 : ℝ) < m := by
            by_contra! hc; nlinarith [Real.pi_pos]
          have h3' : m < 1 := by exact_mod_cast h3
          have h4' : -1 < m := by exact_mod_cast h4
          omega
        simp [hm', hm0]
      refine tendsto_finsetSum _ fun l hl => ?_
      have hl' := Finset.mem_range.1 hl
      obtain ⟨u1, u2, u3⟩ := hin (2 * l + 1) (by omega)
      obtain ⟨v1, v2, v3⟩ := hin (2 * l) (by omega)
      have hc := ((contDiffAt_arcAngle (norm_circlePoint t).le u3).sub
        (contDiffAt_arcAngle (norm_circlePoint t).le v3)).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := ball (0 : ℂ) 1))
      rw [arcAngle_circlePoint u1 u2 (hne _ (by omega)),
        arcAngle_circlePoint v1 v2 (hne _ (by omega)), add_sub_add_left_eq_sub] at hc
      exact hc
    have hgap : ∀ t, ∀ k < 2 * s, t ∈ Ioo (a k) (a (k + 1)) →
        a 0 < t ∧ t < a 0 + 2 * π ∧ (∀ j < 2 * s, a j ≠ t) ∧ ∀ j ≤ 2 * s, t < a j ↔ k < j := by
      intro t k hk ht
      have hiff : ∀ j ≤ 2 * s, t < a j ↔ k < j := fun j hj => by
        constructor
        · intro h
          by_contra! hjk
          exact (h.trans_le (hmono j k hjk hk.le)).not_gt ht.1
        · intro h
          exact ht.2.trans_le (hmono (k + 1) j h hj)
      refine ⟨(hmono 0 k (Nat.zero_le k) hk.le).trans_lt ht.1,
        hlast ▸ ht.2.trans_le (hmono (k + 1) (2 * s) hk le_rfl), fun j _ e => ?_, hiff⟩
      rcases le_or_gt j k with h | h
      · exact (e ▸ ht.1).not_ge (hmono j k h hk.le)
      · exact (hmono (k + 1) j h (by omega)).not_gt (e ▸ ht.2)
    constructor <;> intro t ht
    · obtain ⟨h1, h2, h3, h4⟩ := hgap t (2 * i) (by omega) ht
      convert key t h1 h2 h3 using 2
      rw [Finset.sum_eq_single i]
      · rw [if_pos ((h4 _ (by omega)).2 (by omega)),
          if_neg fun h => absurd ((h4 _ (by omega)).1 h) (by omega), sub_zero]
      · intro l hl hne
        have hl' := Finset.mem_range.1 hl
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · rw [if_neg fun hh => absurd ((h4 _ (by omega)).1 hh) (by omega),
            if_neg fun hh => absurd ((h4 _ (by omega)).1 hh) (by omega), sub_zero]
        · rw [if_pos ((h4 _ (by omega)).2 (by omega)), if_pos ((h4 _ (by omega)).2 (by omega)),
            sub_self]
      · exact fun h => absurd (Finset.mem_range.2 hi) h
    · obtain ⟨h1, h2, h3, h4⟩ := hgap t (2 * i + 1) (by omega) ht
      convert key t h1 h2 h3 using 2
      refine (Finset.sum_eq_zero fun l hl => ?_).symm
      have hl' := Finset.mem_range.1 hl
      rcases le_or_gt l i with h | h
      · rw [if_neg fun hh => absurd ((h4 _ (by omega)).1 hh) (by omega),
          if_neg fun hh => absurd ((h4 _ (by omega)).1 hh) (by omega), sub_zero]
      · rw [if_pos ((h4 _ (by omega)).2 (by omega)), if_pos ((h4 _ (by omega)).2 (by omega)),
          sub_self]

end FloerTheory.BorderedNice
