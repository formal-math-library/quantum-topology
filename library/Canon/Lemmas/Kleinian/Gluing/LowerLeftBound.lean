/-
Bounding the lower left entry at a typical point.
-/
import Canon.Lemmas.Kleinian.Deformation.Pullback
import Canon.Lemmas.Kleinian.Gluing.LineField
import Mathlib.Analysis.Complex.Liouville

/-!
# No tiny isometric circles at a typical point

Let the differential be bounded on a disc about `0` and equal to one there, with a loss of at most
`η ρ²` on every disc of radius `ρ` about `0`.  A transformation leaving the coefficient invariant
whose diagonal entries are bounded then has its lower left entry bounded: otherwise both isometric
circles would lie at `0` at the scale of their radius, against
`Kleinian.LineField.area_le_lintegral`.

## Main results

* `Kleinian.Gluing.exists_lowerLeft_le`: the bound.
-/

open Complex Metric Set MeasureTheory Kleinian.Deformation
open scoped ComplexConjugate ENNReal MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- Directions of vectors of length at least a half differ by at most four times their distance. -/
theorem norm_div_norm_sub_le {a b : ℂ} (ha : 1 / 2 ≤ ‖a‖) (hb : b ≠ 0) :
    ‖a / (‖a‖ : ℂ) - b / (‖b‖ : ℂ)‖ ≤ 4 * ‖a - b‖ := by
  have ha0 : 0 < ‖a‖ := by linarith
  have hbn : 0 < ‖b‖ := norm_pos_iff.2 hb
  have ha' : (‖a‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 ha0.ne'
  have hb' : (‖b‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hbn.ne'
  have key : a / (‖a‖ : ℂ) - b / (‖b‖ : ℂ) =
      ((a - b) + b / (‖b‖ : ℂ) * ((‖b‖ - ‖a‖ : ℝ) : ℂ)) / (‖a‖ : ℂ) := by
    push_cast
    field_simp
    ring
  rw [key, norm_div, norm_real, norm_norm, div_le_iff₀ ha0]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_div, norm_real, norm_norm, div_self hbn.ne', one_mul, norm_real,
    Real.norm_eq_abs]
  have := (abs_norm_sub_norm_le b a).trans_eq (norm_sub_rev b a)
  nlinarith [norm_nonneg (a - b)]

/-- With a loss of at most `η₀ ρ²` on the discs of radius `ρ` about a point where the differential
is one, transformations leaving the coefficient invariant with diagonal entries at most `A` have
lower left entry at most `K`. -/
theorem exists_lowerLeft_le (C A : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ, ∃ η₀ > 0, ∀ (φ μ : ℂ → ℂ) (g : SL(2, ℂ)), DifferentiableOn ℂ φ (ball 0 R) →
      (∀ z ∈ ball (0 : ℂ) R, ‖φ z‖ ≤ C) → φ 0 = 1 → Measurable μ → (∀ z, ‖μ z‖ ≤ 1) →
      μ =ᵐ[volume] beltramiPullback g μ →
      (∀ ρ, 0 < ρ → ρ ≤ R → ∫⁻ z in ball 0 ρ, ENNReal.ofReal (‖φ z‖ - (μ z * φ z).re) ≤
        ENNReal.ofReal (η₀ * ρ ^ 2)) →
      ‖g 0 0‖ ≤ A → ‖g 1 1‖ ≤ A → ‖g 1 0‖ ≤ K := by
  set L := 2 * max C 1 / R with hL
  have hL0 : 0 < L := by positivity
  set A' := max A 0 with hA'
  set ρ₀ := min (R / 4) (1 / (2 * L)) with hρ₀
  have hρ₀0 : 0 < ρ₀ := lt_min (by linarith) (by positivity)
  set K := (3 + 2 * A') * (16 * L) + (A' + 3) / ρ₀ with hK
  refine ⟨K, 1 / (272 * (A' + 3) ^ 2), by positivity,
    fun φ μ g hφ hC hφ0 hμm hμ hinv hloss ha hd => ?_⟩
  by_contra hlt
  classical
  push Not at hlt
  set c := g 1 0 with hc
  have hA0 : 0 ≤ A' := le_max_right _ _
  have hK0 : 0 < K := by positivity
  have hcn : 0 < ‖c‖ := hK0.trans hlt
  have hc0 : c ≠ 0 := norm_pos_iff.1 hcn
  set r := 1 / ‖c‖ with hr
  set ρ := (A' + 3) * r with hρ
  have hr0 : 0 < r := by positivity
  have hρ0 : 0 < ρ := by positivity
  have hρle : ρ ≤ ρ₀ := by
    rw [hρ, hr, mul_one_div, div_le_comm₀ hcn hρ₀0]
    exact (le_add_of_nonneg_left (by positivity)).trans hlt.le
  have hρR : ρ ≤ R / 4 := hρle.trans (min_le_left _ _)
  -- the differential near the point
  have hderiv : ∀ z ∈ closedBall (0 : ℂ) (R / 4), ‖deriv φ z‖ ≤ L := fun z hz => by
    have hsub : closedBall z (R / 2) ⊆ ball 0 R := fun w hw => by
      rw [mem_closedBall] at hz hw
      rw [mem_ball]
      linarith [dist_triangle w z 0]
    refine (norm_deriv_le_of_forall_mem_sphere_norm_le (C := max C 1) (by linarith)
      ((hφ.mono hsub).diffContOnCl_ball subset_rfl)
      fun w hw => (hC w (hsub (sphere_subset_closedBall hw))).trans (le_max_left _ _)).trans_eq ?_
    rw [hL]; field_simp
  have hlip : ∀ x ∈ ball (0 : ℂ) ρ, ∀ y ∈ ball (0 : ℂ) ρ, ‖φ x - φ y‖ ≤ L * ‖x - y‖ :=
    fun x hx y hy => (convex_closedBall (0 : ℂ) (R / 4)).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => hφ.differentiableAt
        (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hw)))
      hderiv (ball_subset_closedBall (ball_subset_ball hρR hy))
      (ball_subset_closedBall (ball_subset_ball hρR hx))
  have hhalf : ∀ z ∈ ball (0 : ℂ) ρ, 1 / 2 ≤ ‖φ z‖ := fun z hz => by
    have h1 := hlip z hz 0 (mem_ball_self hρ0)
    rw [hφ0, sub_zero] at h1
    have h2 : L * ‖z‖ ≤ 1 / 2 := by
      calc L * ‖z‖ ≤ L * (1 / (2 * L)) :=
            mul_le_mul_of_nonneg_left (((mem_ball_zero_iff.1 hz).le.trans hρle).trans
              (min_le_right _ _)) hL0.le
        _ = 1 / 2 := by field_simp
    have h3 := norm_sub_norm_le (1 : ℂ) (φ z)
    rw [norm_one, norm_sub_rev] at h3
    linarith
  set ψ : ℂ → ℂ := (ball (0 : ℂ) ρ).piecewise φ 1 with hψdef
  have hψm : Measurable ψ := (hφ.continuousOn.mono
    (ball_subset_ball (by linarith))).measurable_piecewise continuous_const.continuousOn
    measurableSet_ball
  have hψ : ∀ z ∈ ball (0 : ℂ) ρ, ψ z = φ z := fun z hz => piecewise_eq_of_mem _ _ _ hz
  set f : ℂ → ℂ := fun z => conj (ψ z) / (‖ψ z‖ : ℂ) with hfdef
  have hfm : Measurable f :=
    (continuous_conj.measurable.comp hψm).div (measurable_ofReal.comp hψm.norm)
  set p := -g 1 1 / c with hp
  set q := g 0 0 / c with hq
  have hw : ‖-1 / c ^ 2‖ = r ^ 2 := by rw [hr, norm_div, norm_neg, norm_one, norm_pow, div_pow, one_pow]
  have hpn : ‖p‖ ≤ A' * r := by
    rw [hp, norm_div, norm_neg, hr, mul_one_div]
    gcongr
    exact hd.trans (le_max_left _ _)
  have hqn : ‖q‖ ≤ A' * r := by
    rw [hq, norm_div, hr, mul_one_div]
    gcongr
    exact ha.trans (le_max_left _ _)
  have hinv' : ∀ᵐ z, μ (LineField.poleMap p q (-1 / c ^ 2) z) *
      LineField.phase p (-1 / c ^ 2) z = μ z := by
    filter_upwards [hinv, Measure.ae_ne volume (-g 1 1 / c)] with z hz hzp
    have hden : g 1 0 * z + g 1 1 ≠ 0 := fun h => hzp (by
      rw [eq_div_iff hc0, hc]; linear_combination h)
    rw [hp, hq, hc, LineField.poleMap_eq_div g hc0 hden, LineField.phase_eq_conj_div g hc0 hden,
      one_div, show μ z = beltramiPullback g μ z from hz]
    rfl
  have hsub : closedBall p (2 * r) ⊆ ball 0 ρ :=
    closedBall_subset_ball' (by rw [dist_zero_right, hρ]; nlinarith)
  have hsub' : closedBall q r ⊆ ball 0 ρ :=
    closedBall_subset_ball' (by rw [dist_zero_right, hρ]; nlinarith)
  have hkey := LineField.area_le_lintegral (μ := μ) (f := f) (q := q) (B := ball 0 ρ)
    (s := 1 / (4 * L)) hr0 hw hμm hfm (by positivity)
    (fun z hz => by
      have := hhalf z hz
      simp only [hfdef, hψ z hz, norm_div, norm_conj, norm_real, norm_norm]
      exact div_self (by linarith))
    (fun x hx y hy => by
      have h1 := norm_div_norm_sub_le (hhalf x hx) (b := φ y)
        (norm_pos_iff.1 (by have := hhalf y hy; linarith))
      simp only [hfdef, hψ x hx, hψ y hy]
      rw [← norm_conj, map_sub, map_div₀, map_div₀, conj_conj, conj_conj, conj_ofReal,
        conj_ofReal, div_div_eq_mul_div, div_one]
      linarith [hlip x hx y hy])
    hinv' hsub hsub' (by
      have h1 : (3 + 2 * A') * r ≤ 1 / (4 * L) / 4 := by
        rw [hr, mul_one_div, div_div, div_le_iff₀ hcn, one_div, le_inv_mul_iff₀ (by positivity)]
        have : 0 ≤ (A' + 3) / ρ₀ := by positivity
        linarith
      linarith [norm_sub_le p q])
  have hbound : ∀ S ⊆ ball (0 : ℂ) ρ, MeasurableSet S →
      ∫⁻ z in S, ENNReal.ofReal (‖μ z - f z‖ ^ 2) ≤
        ENNReal.ofReal (4 * (1 / (272 * (A' + 3) ^ 2) * ρ ^ 2)) := fun S hS hSm => by
    calc ∫⁻ z in S, ENNReal.ofReal (‖μ z - f z‖ ^ 2)
        ≤ ∫⁻ z in ball 0 ρ, ENNReal.ofReal (‖μ z - f z‖ ^ 2) := lintegral_mono_set hS
      _ ≤ ∫⁻ z in ball 0 ρ, ENNReal.ofReal 4 * ENNReal.ofReal (‖φ z‖ - (μ z * φ z).re) := by
          refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
          rw [← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hn := hhalf z hz
          have hfz : conj (f z) = φ z / (‖φ z‖ : ℂ) := by simp [hfdef, hψ z hz]
          refine (LineField.sq_norm_sub_le_loss (hμ z) (f := f z) (by
            simp [hfdef, hψ z hz, (norm_pos_iff.1 (by linarith : 0 < ‖φ z‖))])).trans ?_
          rw [hfz, ← mul_div_assoc, div_ofReal_re]
          have hre : 0 ≤ ‖φ z‖ - (μ z * φ z).re := sub_nonneg.2 <| (re_le_norm _).trans <| by
            rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hμ z)
          rw [one_sub_div (by linarith), mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by norm_num)]
          gcongr
          exact hloss ρ hρ0 (by linarith)
  have hfinal := hkey.trans (add_le_add (mul_le_mul' le_rfl (hbound _ hsub measurableSet_closedBall))
    (mul_le_mul' le_rfl (hbound _ hsub' measurableSet_closedBall)))
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, show (64 : ℝ≥0∞) = ENNReal.ofReal 64 by
      norm_num, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfinal
  have e : 1 / (272 * (A' + 3) ^ 2) * ρ ^ 2 = r ^ 2 / 272 := by rw [hρ]; field_simp
  rw [e] at hfinal
  nlinarith [pow_pos hr0 2]

end Kleinian.Gluing
