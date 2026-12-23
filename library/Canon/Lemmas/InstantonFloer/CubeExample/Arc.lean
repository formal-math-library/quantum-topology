/-
The arcs of the collared saddle at the first time, and their sweep by an angle.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Surface
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# The arcs of the example

The two inner arcs of the link `2` are one curve `arcPoint` and its image under the half turn
`halfTurn`.  The angle function `sweep` runs through the parameters `[-1, 1]` while the cosine is
non-negative, and near the sphere its radii invert each other on the two sides.

## Main definitions and results

* `InstantonFloer.CubeExample.arcPoint`, `halfTurn`, `sweep`: the curve, the turn and the angle
  function.
* `InstantonFloer.CubeExample.mem_innerArcs_iff`: the inner arcs are the two curves.
* `InstantonFloer.CubeExample.invPoint_arcPoint_sweep`: the two sides agree near the sphere.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace InstantonFloer.CubeExample

/-! ### The curve -/

/-- The coordinate `a` of the curve at the parameter `τ`. -/
def arcAcross (τ : ℝ) : ℝ := √((1 + τ ^ 2 + bend (1 - τ ^ 2)) / 2)

/-- The coordinate `b` of the curve at the parameter `τ`. -/
def arcAlong (τ : ℝ) : ℝ :=
  τ * √(1 + (1 - τ ^ 2) * (1 - Real.smoothTransition (4 * (1 - τ ^ 2) - 1)) / (2 * τ ^ 2))

/-- The curve through the vertices `1`, `0`. -/
def arcPoint (τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (√3)⁻¹ • !₂[arcAcross τ, arcAlong τ, arcAlong τ]

/-- The half turn about the last axis. -/
def halfTurn (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := !₂[-p 0, -p 1, p 2]

/-- The radicand of `arcAcross` is positive. -/
theorem arcAcross_radicand_pos (τ : ℝ) : 0 < (1 + τ ^ 2 + bend (1 - τ ^ 2)) / 2 := by
  linarith [bend_nonneg (1 - τ ^ 2), sq_nonneg τ]

/-- The square of `a`. -/
theorem sq_arcAcross (τ : ℝ) : arcAcross τ ^ 2 = (1 + τ ^ 2 + bend (1 - τ ^ 2)) / 2 :=
  Real.sq_sqrt (arcAcross_radicand_pos τ).le

/-- `a` is positive. -/
theorem arcAcross_pos (τ : ℝ) : 0 < arcAcross τ := Real.sqrt_pos.2 (arcAcross_radicand_pos τ)

/-- The radicand of `arcAlong` is positive. -/
theorem arcAlong_radicand_pos (τ : ℝ) :
    0 < 1 + (1 - τ ^ 2) * (1 - Real.smoothTransition (4 * (1 - τ ^ 2) - 1)) / (2 * τ ^ 2) := by
  rcases le_or_gt (τ ^ 2) 1 with h | h
  · have := div_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2
      (Real.smoothTransition.le_one (4 * (1 - τ ^ 2) - 1)))) (by positivity : 0 ≤ 2 * τ ^ 2)
    linarith
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one, add_comm,
      ← sub_pos]
    have : (1 - τ ^ 2) / (2 * τ ^ 2) + 1 = (1 + τ ^ 2) / (2 * τ ^ 2) := by
      have h2 : τ ^ 2 ≠ 0 := by linarith
      rw [div_add_one (mul_ne_zero two_ne_zero h2)]
      ring
    rw [this, sub_zero]
    positivity

/-- The square of `b`. -/
theorem sq_arcAlong (τ : ℝ) : arcAlong τ ^ 2 = (1 + τ ^ 2 - bend (1 - τ ^ 2)) / 2 := by
  rcases eq_or_ne τ 0 with rfl | h
  · rw [arcAlong, zero_mul, bend_of_ge (by norm_num)]
    norm_num
  · rw [arcAlong, mul_pow, Real.sq_sqrt (arcAlong_radicand_pos τ).le, bend]
    field_simp
    ring

/-- Near the middle `b` is the parameter. -/
theorem arcAlong_of_sq_le {τ : ℝ} (h : τ ^ 2 ≤ 1 / 2) : arcAlong τ = τ := by
  rw [arcAlong, Real.smoothTransition.one_of_one_le (by linarith)]
  simp

/-- `b` is smooth. -/
theorem contDiff_arcAlong : ContDiff ℝ ∞ arcAlong := by
  refine contDiff_iff_contDiffAt.2 fun τ => ?_
  rcases eq_or_ne τ 0 with rfl | h
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    obtain ⟨h1, h2⟩ := hr
    exact arcAlong_of_sq_le (by nlinarith)
  · have hs : ContDiff ℝ ∞ fun τ : ℝ => Real.smoothTransition (4 * (1 - τ ^ 2) - 1) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact contDiffAt_id.mul ((contDiffAt_const.add
      ((((contDiff_const.sub (contDiff_id.pow 2)).mul (contDiff_const.sub hs)).contDiffAt).div
        (contDiff_const.mul (contDiff_id.pow 2)).contDiffAt
          (by simp [h]))).sqrt (arcAlong_radicand_pos τ).ne')

/-- The curve is smooth. -/
theorem contDiff_arcPoint : ContDiff ℝ ∞ arcPoint := by
  have ha : ContDiff ℝ ∞ arcAcross := contDiff_iff_contDiffAt.2 fun τ =>
    ((((contDiff_const.add (contDiff_id.pow 2)).add (contDiff_bend.comp
      (contDiff_const.sub (contDiff_id.pow 2)))).div_const 2).contDiffAt).sqrt
      (arcAcross_radicand_pos τ).ne'
  refine ContDiff.const_smul _ (contDiff_euclidean.2 fun k => ?_)
  fin_cases k
  · simpa using ha
  · simpa using contDiff_arcAlong
  · simpa using contDiff_arcAlong

/-- The bend is monotone. -/
theorem monotone_bend : Monotone bend := by
  intro u u' h
  rcases le_or_gt u (1 / 4) with hu | hu
  · rw [bend_of_le hu]
    exact bend_nonneg u'
  · exact mul_le_mul h (Real.smoothTransition.monotone (by linarith))
      (Real.smoothTransition.nonneg _) (by linarith)

/-- The parameter is determined by `b`. -/
theorem arcAlong_injective : Function.Injective arcAlong := by
  intro τ τ' h
  have h2 : τ ^ 2 = τ' ^ 2 := by
    have e := congrArg (· ^ 2) h
    simp only [sq_arcAlong] at e
    rcases lt_trichotomy (τ ^ 2) (τ' ^ 2) with hl | hl | hl
    · have := monotone_bend (by linarith : 1 - τ' ^ 2 ≤ 1 - τ ^ 2)
      linarith
    · exact hl
    · have := monotone_bend (by linarith : 1 - τ ^ 2 ≤ 1 - τ' ^ 2)
      linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
  · exact h3
  · subst h3
    have e : arcAlong (-τ') = -arcAlong τ' := by
      rw [arcAlong, arcAlong]
      ring_nf
    rw [e] at h
    have h0 : arcAlong τ' = 0 := by linarith
    rw [arcAlong, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · simp [h0]
    · exact absurd h0 (Real.sqrt_pos.2 (arcAlong_radicand_pos τ')).ne'

/-- The curve is injective. -/
theorem arcPoint_injective : Function.Injective arcPoint := by
  intro τ τ' h
  have h3 : (√3)⁻¹ ≠ (0 : ℝ) := by positivity
  have e := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  exact arcAlong_injective (mul_left_cancel₀ h3 (by simpa [arcPoint] using e))

/-- The velocity of the curve does not vanish. -/
theorem deriv_arcPoint_ne_zero (τ : ℝ) : deriv arcPoint τ ≠ 0 := by
  intro h0
  have hB := (contDiff_arcAlong.differentiable (by simp) τ).hasDerivAt
  have hp : HasDerivAt (fun r => arcPoint r 1) 0 τ := by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt τ
      (h0 ▸ (contDiff_arcPoint.differentiable (by simp) τ).hasDerivAt)
    simpa [Function.comp_def] using h1
  have hd : deriv arcAlong τ = 0 := by
    have h2 := (hp.const_mul √3).congr_of_eventuallyEq (f₁ := arcAlong)
      (.of_forall fun r => by simp [arcPoint])
    rw [h2.deriv, mul_zero]
  rcases eq_or_ne τ 0 with rfl | hτ
  · have h1 : HasDerivAt arcAlong 1 0 := by
      refine (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
      obtain ⟨hr1, hr2⟩ := hr
      exact arcAlong_of_sq_le (by nlinarith)
    rw [h1.deriv] at hd
    exact one_ne_zero hd
  · -- the derivative of the square
    have hD : 0 ≤ deriv bend (1 - τ ^ 2) := monotone_bend.deriv_nonneg
    have hu : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * τ)) τ := by
      simpa using ((hasDerivAt_id τ).pow 2).const_sub 1
    have hb := (contDiff_bend.differentiable (by simp) (1 - τ ^ 2)).hasDerivAt.comp τ hu
    have hr : HasDerivAt (fun r : ℝ => (1 + r ^ 2 - bend (1 - r ^ 2)) / 2)
        (τ * (1 + deriv bend (1 - τ ^ 2))) τ := by
      refine ((((hasDerivAt_id τ).pow 2).const_add 1).sub hb |>.div_const 2).congr_deriv ?_
      simp
      ring
    rw [← funext fun r => sq_arcAlong r] at hr
    have := (hB.pow 2).unique hr
    rw [hd, mul_zero] at this
    exact mul_ne_zero hτ (by linarith) this.symm

/-- The squared norm of a point of the curve. -/
theorem norm_sq_arcPoint (τ : ℝ) :
    ‖arcPoint τ‖ ^ 2 = (3 * (1 + τ ^ 2) - bend (1 - τ ^ 2)) / 6 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [arcPoint, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow, sq_arcAcross, sq_arcAlong, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- The curve lies in the closed ball for parameters in `[-1, 1]`, in the open one for `(-1, 1)`. -/
theorem norm_arcPoint_le_one_iff (τ : ℝ) :
    (‖arcPoint τ‖ ≤ 1 ↔ |τ| ≤ 1) ∧ (|τ| < 1 → ‖arcPoint τ‖ < 1) := by
  have h := norm_sq_arcPoint τ
  refine ⟨?_, fun hτ => ?_⟩
  · rw [← sq_le_one_iff₀ (norm_nonneg _), h, ← sq_le_one_iff_abs_le_one]
    constructor <;> intro h1
    · by_contra h2
      rw [bend_of_le (by linarith)] at h1
      linarith
    · linarith [bend_nonneg (1 - τ ^ 2)]
  · rw [← sq_lt_one_iff₀ (norm_nonneg _), h]
    linarith [bend_nonneg (1 - τ ^ 2), (sq_lt_one_iff_abs_lt_one τ).2 hτ]

/-- No point of the curve is the origin. -/
theorem arcPoint_ne_zero (τ : ℝ) : arcPoint τ ≠ 0 := fun h => by
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  simp [arcPoint, (arcAcross_pos τ).ne'] at h0

/-- The half turn is an involution that keeps the norm. -/
theorem halfTurn_halfTurn (p : EuclideanSpace ℝ (Fin 3)) : halfTurn (halfTurn p) = p := by
  ext k
  fin_cases k <;> simp [halfTurn]

/-- The half turn keeps the norm. -/
theorem norm_halfTurn (p : EuclideanSpace ℝ (Fin 3)) : ‖halfTurn p‖ = ‖p‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, halfTurn]

/-- The half turn is smooth. -/
theorem contDiff_halfTurn : ContDiff ℝ ∞ halfTurn := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k <;> simp [halfTurn] <;> fun_prop

/-- The curve and its half turn are disjoint. -/
theorem arcPoint_ne_halfTurn (τ τ' : ℝ) : arcPoint τ ≠ halfTurn (arcPoint τ') := fun h => by
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  simp [arcPoint, halfTurn] at h0
  nlinarith [mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3))) (arcAcross_pos τ),
    mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3))) (arcAcross_pos τ')]

/-- **The inner arcs are the curve and its half turn.** -/
theorem mem_innerArcs_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ innerArcs ↔ ∃ τ, |τ| ≤ 1 ∧ (p = arcPoint τ ∨ p = halfTurn (arcPoint τ)) := by
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨hn, he⟩
    rw [ballEquation, saddleEquation_eq_zero_iff_first (by norm_num)] at he
    obtain ⟨hl, hy, hp⟩ := he
    set q := √3 • p with hq
    have hs : radSq q = q 0 ^ 2 + q 2 ^ 2 := rfl
    have hs1 : 1 ≤ radSq q := by
      by_contra hlt
      rw [bend_of_ge (by linarith)] at hl
      nlinarith [sq_nonneg (q 2)]
    set τ := if 0 ≤ q 2 then √(radSq q - 1) else -√(radSq q - 1) with hτ
    have hτ2 : τ ^ 2 = radSq q - 1 := by
      rw [hτ]
      split <;> simp [Real.sq_sqrt (sub_nonneg.2 hs1)]
    have e : 1 - τ ^ 2 = 2 - radSq q := by linarith
    have hA : arcAcross τ ^ 2 = q 0 ^ 2 := by
      rw [sq_arcAcross, e]
      linarith
    have hB2 : arcAlong τ ^ 2 = q 2 ^ 2 := by
      rw [sq_arcAlong, e]
      linarith
    have hB : arcAlong τ = q 2 := by
      have hr := Real.sqrt_nonneg
        (1 + (1 - τ ^ 2) * (1 - Real.smoothTransition (4 * (1 - τ ^ 2) - 1)) / (2 * τ ^ 2))
      rcases le_or_gt 0 (q 2) with h | h
      · refine (pow_left_inj₀ ?_ h two_ne_zero).1 hB2
        rw [hτ, if_pos h] at hr ⊢
        exact mul_nonneg (Real.sqrt_nonneg _) hr
      · have hneg : 0 ≤ -arcAlong τ := by
          rw [arcAlong, ← neg_mul]
          refine mul_nonneg ?_ hr
          rw [hτ, if_neg h.not_ge, neg_neg]
          exact Real.sqrt_nonneg _
        exact neg_inj.1 ((pow_left_inj₀ hneg (by linarith : 0 ≤ -q 2) two_ne_zero).1
          (by rw [neg_sq, neg_sq, hB2]))
    have hτ1 : |τ| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one, hτ2]
      by_contra hgt
      rw [bend_of_le (by linarith)] at hl
      have : ‖q‖ ^ 2 ≤ 3 := by
        rw [hq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        nlinarith [norm_nonneg p]
      rw [norm_sq_eq_radSq, hy] at this
      linarith
    have hp' : ∀ k, p k = (√3)⁻¹ * q k := fun k => by
      simp [hq]
    refine ⟨τ, hτ1, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hA.symm with h0 | h0
    · left
      have h1 : q 1 = q 2 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy with h1 | h1
        · exact h1
        · rw [h1] at hp ⊢
          have hA0 := arcAcross_pos τ
          have : q 2 = 0 := by
            by_contra hne
            rw [h0] at hp
            nlinarith [mul_pos hA0 (sq_pos_of_ne_zero hne)]
          simp [this]
      ext k
      fin_cases k <;> simp [arcPoint, hp', h0, h1, hB]
    · right
      have h1 : q 1 = -q 2 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy with h1 | h1
        · rw [h1] at hp ⊢
          have hA0 := arcAcross_pos τ
          have : q 2 = 0 := by
            by_contra hne
            rw [h0] at hp
            nlinarith [mul_pos hA0 (sq_pos_of_ne_zero hne)]
          simp [this]
        · exact h1
      ext k
      fin_cases k <;> simp [arcPoint, halfTurn, hp', h0, h1, hB]
  · have key : ∀ τ, |τ| ≤ 1 → arcPoint τ ∈ innerArcs ∧ halfTurn (arcPoint τ) ∈ innerArcs := by
      intro τ hτ
      have hn := (norm_arcPoint_le_one_iff τ).1.2 hτ
      have e : ∀ a y b : ℝ, a ^ 2 = arcAcross τ ^ 2 → y ^ 2 = arcAlong τ ^ 2 →
          b ^ 2 = arcAlong τ ^ 2 → 0 ≤ a * y * b →
          saddleEquation (0, (!₂[a, y, b] : EuclideanSpace ℝ (Fin 3))) = 0 := by
        intro a y b ha hy hb hp
        rw [saddleEquation_eq_zero_iff_first (by norm_num)]
        simp only [radSq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [ha, hb, hy, sq_arcAcross, sq_arcAlong,
          show 2 - ((1 + τ ^ 2 + bend (1 - τ ^ 2)) / 2 + (1 + τ ^ 2 - bend (1 - τ ^ 2)) / 2) =
            1 - τ ^ 2 by ring]
        exact ⟨by ring, rfl, hp⟩
      have hA := (arcAcross_pos τ).le
      refine ⟨⟨hn, ?_⟩, ⟨by rwa [norm_halfTurn], ?_⟩⟩
      · rw [ballEquation, arcPoint, smul_smul, mul_inv_cancel₀ h3, one_smul]
        exact e _ _ _ rfl rfl rfl (by nlinarith [mul_nonneg hA (sq_nonneg (arcAlong τ))])
      · rw [ballEquation, show √3 • halfTurn (arcPoint τ) =
          !₂[-arcAcross τ, -arcAlong τ, arcAlong τ] by
            ext k
            fin_cases k <;> simp [halfTurn, arcPoint]]
        exact e _ _ _ (neg_sq _) (neg_sq _) rfl
          (by nlinarith [mul_nonneg hA (sq_nonneg (arcAlong τ))])
    rintro ⟨τ, hτ, rfl | rfl⟩
    · exact (key τ hτ).1
    · exact (key τ hτ).2

/-! ### The sweep -/

/-- The radial weight `√(2 exp (-x / 10) - 1)`. -/
def sweepWeight (x : ℝ) : ℝ := √(2 * Real.exp (-(x / 10)) - 1)

/-- The parameter of the curve at the angle `α`. -/
def sweep (α : ℝ) : ℝ := saddleTime ((1 + Real.sin α) / 2) * sweepWeight (Real.cos α)

/-- The radicand of the weight. -/
theorem sweepWeight_radicand {x : ℝ} (hx : x ≤ 1) : 3 / 4 ≤ 2 * Real.exp (-(x / 10)) - 1 := by
  linarith [Real.add_one_le_exp (-(x / 10))]

/-- The weight at `0`. -/
theorem sweepWeight_zero : sweepWeight 0 = 1 := by norm_num [sweepWeight]

/-- The weight decreases. -/
theorem sweepWeight_lt {x x' : ℝ} (h : x < x') (hx' : x' ≤ 1) : sweepWeight x' < sweepWeight x := by
  refine Real.sqrt_lt_sqrt (by linarith [sweepWeight_radicand hx']) ?_
  linarith [Real.exp_lt_exp.2 (by linarith : -(x' / 10) < -(x / 10))]

/-- The time function is odd about `1/2`. -/
theorem saddleTime_one_sub (t : ℝ) : saddleTime (1 - t) = -saddleTime t := by
  rcases eq_or_ne t (1 / 2) with rfl | h
  · rw [saddleTime_of_sq_le (by norm_num), saddleTime_of_sq_le (by norm_num)]
    norm_num
  · rw [saddleTime, saddleTime]
    rw [show 2 * (1 - t) - 1 = -(2 * t - 1) by ring, neg_sq]
    rcases Ne.lt_or_gt h with h | h
    · rw [if_pos h, if_neg (by linarith)]
      ring
    · rw [if_neg (by linarith : ¬t < 1 / 2), if_pos (by linarith)]
      ring

/-- The time function is monotone on `[0, 1]`. -/
theorem monotoneOn_saddleTime : MonotoneOn saddleTime (Icc 0 1) := by
  have up : ∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b → b ≤ 1 → saddleTime a ≤ saddleTime b := by
    intro a b ha hab hb
    rw [saddleTime, saddleTime, if_neg (by linarith), if_neg (by linarith)]
    have hm : Real.smoothTransition (4 * (2 * a - 1) ^ 2 - 1) ≤
        Real.smoothTransition (4 * (2 * b - 1) ^ 2 - 1) :=
      Real.smoothTransition.monotone (by nlinarith)
    nlinarith [mul_nonneg (sub_nonneg.2 hm) (by linarith : (0 : ℝ) ≤ 1 - (2 * a - 1)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (b - a))
        (sub_nonneg.2 (Real.smoothTransition.le_one (4 * (2 * b - 1) ^ 2 - 1)))]
  intro a ha b hb hab
  rcases le_or_gt (1 / 2) a with h | h
  · exact up a b h hab hb.2
  rcases le_or_gt (1 / 2) b with h' | h'
  · refine (saddleTime_neg h).le.trans ?_
    rcases h'.eq_or_lt with rfl | h''
    · rw [saddleTime_of_sq_le (by norm_num)]
      norm_num
    · exact (saddleTime_pos h'').le
  · have := up (1 - b) (1 - a) (by linarith) (by linarith) (by linarith [ha.1])
    rw [saddleTime_one_sub, saddleTime_one_sub] at this
    linarith

/-- The half of the sine as a time. -/
theorem sinTime_mem (α : ℝ) : (1 + Real.sin α) / 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [Real.neg_one_le_sin α], by linarith [Real.sin_le_one α]⟩

/-- The sweep is odd. -/
theorem sweep_neg (α : ℝ) : sweep (-α) = -sweep α := by
  rw [sweep, sweep, Real.sin_neg, Real.cos_neg,
    show (1 + -Real.sin α) / 2 = 1 - (1 + Real.sin α) / 2 by ring, saddleTime_one_sub, neg_mul]

/-- The sweep has period `2π`. -/
theorem sweep_add_two_pi (α : ℝ) : sweep (α + 2 * Real.pi) = sweep α := by
  rw [sweep, sweep, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- The sweep is smooth. -/
theorem contDiff_sweep : ContDiff ℝ ∞ sweep := by
  refine (contDiff_saddleTime.comp ((contDiff_const.add Real.contDiff_sin).div_const 2)).mul
    (contDiff_iff_contDiffAt.2 fun α => ?_)
  exact ((contDiffAt_const.mul ((Real.contDiff_cos.div_const 10).neg.exp.contDiffAt)).sub
    contDiffAt_const).sqrt (by linarith [sweepWeight_radicand (Real.cos_le_one α)])

/-- While the cosine is non-negative the sweep lies in `[-1, 1]`, in the interior when it is
positive. -/
theorem abs_sweep_le {α : ℝ} (h : 0 ≤ Real.cos α) :
    |sweep α| ≤ 1 ∧ (0 < Real.cos α → |sweep α| < 1) := by
  have hw : sweepWeight (Real.cos α) ≤ 1 := by
    rcases h.eq_or_lt with h | h
    · rw [← h, sweepWeight_zero]
    · rw [← sweepWeight_zero]
      exact (sweepWeight_lt h (Real.cos_le_one α)).le
  have h0 : 0 ≤ sweepWeight (Real.cos α) := Real.sqrt_nonneg _
  have hS := abs_saddleTime_le ((1 + Real.sin α) / 2)
  rw [sweep, abs_mul, abs_of_nonneg h0]
  refine ⟨mul_le_one₀ hS h0 hw, fun hc => ?_⟩
  have hw' : sweepWeight (Real.cos α) < 1 :=
    sweepWeight_zero ▸ sweepWeight_lt hc (Real.cos_le_one α)
  nlinarith [abs_nonneg (saddleTime ((1 + Real.sin α) / 2))]

/-- While the cosine is non-negative the sweep determines the angle. -/
theorem sin_eq_of_sweep_eq {α β : ℝ} (hα : 0 ≤ Real.cos α) (hβ : 0 ≤ Real.cos β)
    (h : sweep α = sweep β) : Real.sin α = Real.sin β := by
  -- one sign and a smaller sine give a smaller sweep
  have key : ∀ {a b : ℝ}, 0 ≤ Real.cos a → 0 ≤ Real.cos b → 0 ≤ Real.sin a →
      Real.sin a < Real.sin b → sweep a < sweep b := by
    intro a b ha hb h0 hlt
    have hc : Real.cos b < Real.cos a := by
      nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]
    have h1 : saddleTime ((1 + Real.sin a) / 2) ≤ saddleTime ((1 + Real.sin b) / 2) :=
      monotoneOn_saddleTime (sinTime_mem a) (sinTime_mem b) (by linarith)
    have h2 : 0 < saddleTime ((1 + Real.sin b) / 2) := saddleTime_pos (by linarith)
    have h3 := sweepWeight_lt hc (Real.cos_le_one a)
    calc sweep a ≤ saddleTime ((1 + Real.sin b) / 2) * sweepWeight (Real.cos a) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ < sweep b := mul_lt_mul_of_pos_left h3 h2
  have sgn : ∀ {a : ℝ}, Real.cos a ≤ 1 → (0 < Real.sin a → 0 < sweep a) ∧
      (Real.sin a < 0 → sweep a < 0) := by
    intro a ha
    have hw : 0 < sweepWeight (Real.cos a) := Real.sqrt_pos.2 (by linarith [sweepWeight_radicand ha])
    exact ⟨fun hs => mul_pos (saddleTime_pos (by linarith)) hw,
      fun hs => mul_neg_of_neg_of_pos (saddleTime_neg (by linarith)) hw⟩
  have full : ∀ {a b : ℝ}, 0 ≤ Real.cos a → 0 ≤ Real.cos b →
      Real.sin a < Real.sin b → sweep a < sweep b := by
    intro a b ha hb hlt
    rcases le_or_gt 0 (Real.sin a) with h0 | h0
    · exact key ha hb h0 hlt
    rcases le_or_gt (Real.sin b) 0 with h1 | h1
    · have := key (a := -b) (b := -a) (by rwa [Real.cos_neg]) (by rwa [Real.cos_neg])
        (by rw [Real.sin_neg]; linarith) (by rw [Real.sin_neg, Real.sin_neg]; linarith)
      rw [sweep_neg, sweep_neg] at this
      linarith
    · exact ((sgn (Real.cos_le_one a)).2 h0).trans ((sgn (Real.cos_le_one b)).1 h1)
  rcases lt_trichotomy (Real.sin α) (Real.sin β) with h' | h' | h'
  · exact absurd h (full hα hβ h').ne
  · exact h'
  · exact absurd h (full hβ hα h').ne'

/-- While the cosine is non-negative the sweep has a non-zero velocity. -/
theorem deriv_sweep_ne_zero {α : ℝ} (h : 0 ≤ Real.cos α) : deriv sweep α ≠ 0 := by
  set t := (1 + Real.sin α) / 2 with ht
  have hr := sweepWeight_radicand (Real.cos_le_one α)
  have hS := (contDiff_saddleTime.differentiable (by simp) t).hasDerivAt.comp α
    (((Real.hasDerivAt_sin α).const_add 1).div_const 2)
  have hW : HasDerivAt (fun a => sweepWeight (Real.cos a))
      (Real.sin α * (Real.exp (-(Real.cos α / 10)) / 10 /
        sweepWeight (Real.cos α))) α := by
    refine ((((Real.hasDerivAt_cos α).div_const 10).fun_neg.exp.const_mul 2).sub_const 1
      |>.sqrt (by linarith)).congr_deriv ?_
    have := (Real.sqrt_pos.2 (by linarith : 0 < 2 * Real.exp (-(Real.cos α / 10)) - 1)).ne'
    rw [sweepWeight]
    field_simp
  have hw : 0 < sweepWeight (Real.cos α) := Real.sqrt_pos.2 (by linarith)
  have hd := hS.mul hW
  rw [show deriv sweep α = _ from hd.deriv]
  refine (ne_of_gt ?_)
  have hc : 0 < Real.exp (-(Real.cos α / 10)) / 10 / sweepWeight (Real.cos α) :=
    div_pos (div_pos (Real.exp_pos _) (by norm_num)) hw
  set c := Real.exp (-(Real.cos α / 10)) / 10 / sweepWeight (Real.cos α)
  have h1 : 0 ≤ deriv saddleTime t * (Real.cos α / 2) := by
    rcases h.eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · refine mul_nonneg ?_ (by linarith)
      have hin : Icc (0 : ℝ) 1 ∈ 𝓝 t := by
        refine Icc_mem_nhds ?_ ?_ <;>
          nlinarith [Real.sin_sq_add_cos_sq α, Real.sin_le_one α, Real.neg_one_le_sin α,
            mul_pos h0 h0]
      rw [← derivWithin_of_mem_nhds hin]
      exact monotoneOn_saddleTime.derivWithin_nonneg
  show 0 < deriv saddleTime t * (Real.cos α / 2) * sweepWeight (Real.cos α) +
    saddleTime t * (Real.sin α * c)
  rcases lt_trichotomy (Real.sin α) 0 with hs | hs | hs
  · nlinarith [mul_pos (mul_pos_of_neg_of_neg (saddleTime_neg (t := t) (by linarith)) hs) hc,
      mul_nonneg h1 hw.le]
  · have hcos : Real.cos α = 1 := by
      have := Real.sin_sq_add_cos_sq α
      rw [hs] at this
      nlinarith
    have ht2 : t = 1 / 2 := by
      rw [ht, hs]
      norm_num
    rw [hs, zero_mul, mul_zero, add_zero, ht2, hasDerivAt_saddleTime_half.deriv, hcos]
    rw [hcos] at hw
    nlinarith
  · nlinarith [mul_pos (mul_pos (saddleTime_pos (t := t) (by linarith)) hs) hc,
      mul_nonneg h1 hw.le]

/-- While the cosine is non-negative the sweep takes all values in `[-1, 1]`. -/
theorem exists_sweep_eq {τ : ℝ} (hτ : |τ| ≤ 1) : ∃ α, 0 ≤ Real.cos α ∧ sweep α = τ := by
  have hend : sweep (Real.pi / 2) = 1 := by
    rw [sweep, Real.sin_pi_div_two, Real.cos_pi_div_two, sweepWeight_zero,
      saddleTime_of_ge (by norm_num)]
    norm_num
  have hstart : sweep (-(Real.pi / 2)) = -1 := by rw [sweep_neg, hend]
  obtain ⟨α, hα, e⟩ := intermediate_value_Icc (by linarith [Real.pi_pos])
    contDiff_sweep.continuous.continuousOn (show τ ∈ Icc (sweep (-(Real.pi / 2)))
      (sweep (Real.pi / 2)) by rw [hstart, hend]; exact abs_le.1 hτ)
  exact ⟨α, Real.cos_nonneg_of_mem_Icc hα, e⟩

/-- Near the sphere the curve is radial. -/
theorem arcPoint_radial {x σ : ℝ} (hx : x ≤ 1) (hσ : σ = 1 ∨ σ = -1) :
    arcPoint (σ * sweepWeight x) = ((√3)⁻¹ * Real.exp (-(x / 20))) • !₂[1, σ, σ] := by
  have hr := sweepWeight_radicand hx
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set τ := σ * sweepWeight x with hτ
  have hτ2 : τ ^ 2 = 2 * Real.exp (-(x / 10)) - 1 := by
    rw [hτ, mul_pow, hσ2, one_mul, sweepWeight, Real.sq_sqrt (by linarith)]
  have hb : bend (1 - τ ^ 2) = 0 := bend_of_le (by linarith)
  have he : Real.exp (-(x / 10)) = Real.exp (-(x / 20)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hA : arcAcross τ = Real.exp (-(x / 20)) := by
    rw [arcAcross, hb, hτ2, show (1 + (2 * Real.exp (-(x / 10)) - 1) + 0) / 2 =
      Real.exp (-(x / 20)) ^ 2 by rw [← he]; ring]
    exact Real.sqrt_sq (Real.exp_pos _).le
  have hB : arcAlong τ = σ * Real.exp (-(x / 20)) := by
    have h2 : arcAlong τ ^ 2 = Real.exp (-(x / 20)) ^ 2 := by
      rw [sq_arcAlong, hb, hτ2, ← he]
      ring
    have hsw : 0 ≤ sweepWeight x := Real.sqrt_nonneg _
    have h3 : 0 ≤ σ * arcAlong τ := by
      rw [arcAlong, ← mul_assoc, hτ, ← mul_assoc σ σ, ← sq, hσ2, one_mul]
      exact mul_nonneg hsw (Real.sqrt_nonneg _)
    have h4 := (pow_left_inj₀ h3 (Real.exp_pos _).le two_ne_zero).1
      (by rw [mul_pow, hσ2, one_mul, h2])
    calc arcAlong τ = σ ^ 2 * arcAlong τ := by rw [hσ2, one_mul]
      _ = σ * Real.exp (-(x / 20)) := by rw [sq, mul_assoc, h4]
  rw [arcPoint, hA, hB]
  ext k
  fin_cases k <;> simp <;> ring

/-- The inversion of a radial point. -/
theorem invPoint_radial {e : ℝ} (he : e ≠ 0) {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 3) :
    invPoint (((√3)⁻¹ * e) • (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))) =
      ((√3)⁻¹ * e⁻¹) • !₂[a, b, c] := by
  have hn : ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 3 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [h]
  rw [invPoint, norm_smul, mul_pow, hn, Real.norm_eq_abs, sq_abs, smul_smul, mul_pow, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  congr 1
  field_simp

/-- Where the sine is far from `0` the sweep is `±` the weight of the cosine. -/
theorem sweep_of_sin_sq {α : ℝ} (h : 1 / 2 < Real.sin α ^ 2) :
    sweep α = (if 0 < Real.sin α then 1 else -1) * sweepWeight (Real.cos α) := by
  rw [sweep, saddleTime, Real.smoothTransition.one_of_one_le (by nlinarith)]
  split <;> split <;> first | (exfalso; nlinarith) | ring

/-- **The two sides agree near the sphere.**  Where `sin α ^ 2 > 1/2` the inner point at the angle
`α` is the inverse of the point at the angle `π - α`. -/
theorem invPoint_arcPoint_sweep {α : ℝ} (h : 1 / 2 < Real.sin α ^ 2) :
    invPoint (arcPoint (sweep (Real.pi - α))) = arcPoint (sweep α) := by
  set σ : ℝ := if 0 < Real.sin α then 1 else -1 with hσd
  have hσ : σ = 1 ∨ σ = -1 := by
    rw [hσd]
    split <;> simp
  have h' : 1 / 2 < Real.sin (Real.pi - α) ^ 2 := by rwa [Real.sin_pi_sub]
  rw [sweep_of_sin_sq h, sweep_of_sin_sq h', Real.sin_pi_sub, Real.cos_pi_sub, ← hσd,
    arcPoint_radial (Real.cos_le_one α) hσ,
    arcPoint_radial (by linarith [Real.neg_one_le_cos α]) hσ,
    invPoint_radial (Real.exp_ne_zero _) (by rcases hσ with h | h <;> rw [h] <;> norm_num)]
  congr 2
  rw [← Real.exp_neg]
  ring_nf

end InstantonFloer.CubeExample
