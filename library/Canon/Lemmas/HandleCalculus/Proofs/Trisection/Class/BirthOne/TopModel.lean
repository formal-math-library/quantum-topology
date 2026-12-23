/-
The model of the top wall at a birth of indices one and two.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.ModelField
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The top wall at a birth of indices one and two

In the coordinates `y` of the model and with `ν = y₃ - ε` let the first two walls be `H ± β ν`,
where `H` is the regular function or the one with the pair.  The third wall
`(1 - r) H + (3 - r) β ν` passes from `H + 3 β ν` to `2 β ν` as `r` grows from zero to one.  Its
zero level is regular if `r` decreases away from the middle along the first axis, and for `r`
slightly less than one in the middle it is crossed upwards by `flowField`.

## Main definitions and results

* `HandleCalculus.BirthModel.plateau A B`: a product cut-off.
* `HandleCalculus.BirthModel.IsTopShape r`: the factors `r` allowed.
* `HandleCalculus.BirthModel.topForm r H β ε`: the wall.
* `HandleCalculus.BirthModel.fderiv_topForm_flat_ne_zero`: regularity outside the middle.
* `HandleCalculus.BirthModel.fderiv_topForm_height_ne_zero`: regularity in the middle.
* `HandleCalculus.BirthModel.exists_topForm_flowField_pos`: the rate along the field.
-/

noncomputable section

open Set Filter Real Canon
open scoped ContDiff Topology

namespace HandleCalculus.BirthModel

/-- A cut-off which is one for `|y₀| ≤ A`, `transSq y ≤ B²` and zero from `A + 2` or `B + 2`. -/
def plateau (A B : ℝ) (y : Space 3) : ℝ :=
  smoothTransition (((A + 2) ^ 2 - y 0 ^ 2) / ((A + 2) ^ 2 - A ^ 2)) *
    smoothTransition (((B + 2) ^ 2 - transSq y) / ((B + 2) ^ 2 - B ^ 2))

/-- The factors allowed in the top wall: where they change along the first axis they decrease away
from the middle, far out on the axis and near it in the other coordinates. -/
structure IsTopShape (r : Space 3 → ℝ) : Prop where
  /-- The factor is smooth. -/
  contDiff : ContDiff ℝ ∞ r
  /-- It is at least zero and at most one. -/
  mem_Icc : ∀ y, r y ∈ Icc (0 : ℝ) 1
  /-- It decreases away from the middle. -/
  mul_deriv_nonpos : ∀ y, y 0 * fderiv ℝ r y (basisVector 0) ≤ 0
  /-- It changes only far out on the axis. -/
  changes : ∀ y, fderiv ℝ r y (basisVector 0) ≠ 0 → 55 ^ 2 ≤ y 0 ^ 2 ∧ transSq y ≤ 95 ^ 2

/-- The top wall. -/
def topForm (r H : Space 3 → ℝ) (β ε : ℝ) (y : Space 3) : ℝ :=
  (1 - r y) * H y + (3 - r y) * (β * (y 3 - ε))

variable {r H : Space 3 → ℝ} {β ε μ A B : ℝ} {y : Space 3}

theorem contDiff_transSq {n : ℕ} : ContDiff ℝ ∞ (transSq (n := n)) := by
  unfold transSq
  fun_prop

theorem plateau_mem_Icc (A B : ℝ) (y : Space 3) : plateau A B y ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

theorem plateau_eq_one (hA : 0 ≤ A) (hB : 0 ≤ B) (h0 : y 0 ^ 2 ≤ A ^ 2)
    (h1 : transSq y ≤ B ^ 2) : plateau A B y = 1 := by
  rw [plateau, smoothTransition.one_of_one_le, smoothTransition.one_of_one_le, one_mul]
  · rw [one_le_div (by nlinarith)]; linarith
  · rw [one_le_div (by nlinarith)]; linarith

theorem plateau_eq_zero (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : (A + 2) ^ 2 ≤ y 0 ^ 2 ∨ (B + 2) ^ 2 ≤ transSq y) : plateau A B y = 0 := by
  rcases h with h | h
  · rw [plateau, smoothTransition.zero_of_nonpos, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)
  · rw [plateau, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 h) (by nlinarith)), mul_zero]

theorem contDiff_plateau (A B : ℝ) : ContDiff ℝ ∞ (plateau A B) := by
  have h0 : ContDiff ℝ ∞ fun y : Space 3 => y 0 :=
    (EuclideanSpace.proj (0 : Fin 4) : Space 3 →L[ℝ] ℝ).contDiff
  exact (smoothTransition.contDiff.comp ((contDiff_const.sub (h0.pow 2)).div_const _)).mul
    (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_transSq).div_const _))

/-- The cut-offs used are allowed factors. -/
theorem isTopShape_plateau (hA : 55 ≤ A) (hB : 0 ≤ B) (hB' : B ≤ 93) :
    IsTopShape (plateau A B) := by
  set D := (A + 2) ^ 2 - A ^ 2
  have hD : 0 < D := by simp only [D]; nlinarith
  have key : ∀ y : Space 3, HasDerivAt
      (fun t : ℝ => plateau A B (y + t • basisVector 0))
      (deriv smoothTransition (((A + 2) ^ 2 - y 0 ^ 2) / D) * (-(2 * y 0) / D) *
        smoothTransition (((B + 2) ^ 2 - transSq y) / ((B + 2) ^ 2 - B ^ 2))) 0 := fun y => by
    have e : (fun t : ℝ => plateau A B (y + t • basisVector 0)) = fun t =>
        smoothTransition (((A + 2) ^ 2 - (y 0 + t) ^ 2) / D) *
          smoothTransition (((B + 2) ^ 2 - transSq y) / ((B + 2) ^ 2 - B ^ 2)) := funext fun t => by
      simp [plateau, transSq, D]
    rw [e]
    refine HasDerivAt.mul_const ?_ _
    exact ((smoothTransition.contDiffAt.differentiableAt (n := 1) (by simp)).hasDerivAt).comp_of_eq
      (0 : ℝ) ((((hasDerivAt_id (0 : ℝ)).const_add (y 0)).pow 2 |>.const_sub ((A + 2) ^ 2)
        |>.div_const D).congr_deriv (by simp)) (by simp)
  have hval : ∀ y, fderiv ℝ (plateau A B) y (basisVector 0) =
      deriv smoothTransition (((A + 2) ^ 2 - y 0 ^ 2) / D) * (-(2 * y 0) / D) *
        smoothTransition (((B + 2) ^ 2 - transSq y) / ((B + 2) ^ 2 - B ^ 2)) := fun y => by
    have h := (((contDiff_plateau A B).differentiable (by simp)
      y).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (((hasDerivAt_id (0 : ℝ)).smul_const (basisVector 0)).const_add y) (by simp)).unique (key y)
    simpa using h
  refine ⟨contDiff_plateau A B, plateau_mem_Icc A B, fun y => ?_, fun y hy => ?_⟩
  · rw [hval]
    have h1 : (0 : ℝ) ≤ deriv smoothTransition (((A + 2) ^ 2 - y 0 ^ 2) / D) :=
      smoothTransition.monotone.deriv_nonneg
    have h2 := smoothTransition.nonneg (((B + 2) ^ 2 - transSq y) / ((B + 2) ^ 2 - B ^ 2))
    rw [show y 0 * (deriv smoothTransition (((A + 2) ^ 2 - y 0 ^ 2) / D) * (-(2 * y 0) / D) *
      smoothTransition (((B + 2) ^ 2 - transSq y) / ((B + 2) ^ 2 - B ^ 2))) =
      -(2 / D * (y 0 ^ 2 * deriv smoothTransition (((A + 2) ^ 2 - y 0 ^ 2) / D) *
        smoothTransition (((B + 2) ^ 2 - transSq y) / ((B + 2) ^ 2 - B ^ 2)))) by ring]
    exact neg_nonpos.2 (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (sq_nonneg _) h1) h2))
  · rw [hval] at hy
    refine ⟨le_of_not_gt fun h => hy ?_, le_of_not_gt fun h => hy ?_⟩
    · have h1 : 1 ≤ ((A + 2) ^ 2 - y 0 ^ 2) / D := by
        rw [one_le_div hD]; simp only [D]; nlinarith
      rw [IsLocalMax.deriv_eq_zero (Eventually.of_forall fun x =>
        (smoothTransition.le_one x).trans_eq (smoothTransition.one_of_one_le h1).symm)]
      ring
    · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith)
        (by nlinarith)), mul_zero]

/-- Mixtures of allowed factors are allowed. -/
theorem IsTopShape.add {r' : Space 3 → ℝ} (hr : IsTopShape r) (hr' : IsTopShape r') {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) : IsTopShape fun y => s * r y + t * r' y := by
  have hd : ∀ y, fderiv ℝ (fun y => s * r y + t * r' y) y (basisVector 0) =
      s * fderiv ℝ r y (basisVector 0) + t * fderiv ℝ r' y (basisVector 0) := fun y => by
    rw [show fderiv ℝ (fun y => s * r y + t * r' y) y = _ from
      (((hr.contDiff.differentiable (by simp) y).hasFDerivAt.const_mul s).add
        ((hr'.contDiff.differentiable (by simp) y).hasFDerivAt.const_mul t)).fderiv]
    simp
  refine ⟨(contDiff_const.mul hr.contDiff).add (contDiff_const.mul hr'.contDiff), fun y => ?_,
    fun y => ?_, fun y hy => ?_⟩
  · obtain ⟨a0, a1⟩ := hr.mem_Icc y
    obtain ⟨b0, b1⟩ := hr'.mem_Icc y
    constructor <;> nlinarith
  · rw [hd]
    nlinarith [hr.mul_deriv_nonpos y, hr'.mul_deriv_nonpos y]
  · rw [hd] at hy
    by_cases h : fderiv ℝ r y (basisVector 0) = 0
    · exact hr'.changes y fun h' => hy (by rw [h, h']; ring)
    · exact hr.changes y h

theorem contDiff_topForm (hr : ContDiff ℝ ∞ r) (hH : ContDiff ℝ ∞ H) (β ε : ℝ) :
    ContDiff ℝ ∞ (topForm r H β ε) :=
  ((contDiff_const.sub hr).mul hH).add ((contDiff_const.sub hr).mul (contDiff_const.mul
    ((EuclideanSpace.proj (3 : Fin 4) : Space 3 →L[ℝ] ℝ).contDiff.sub contDiff_const)))

/-- The rate of the top wall. -/
theorem fderiv_topForm_apply (hr : DifferentiableAt ℝ r y) (hH : DifferentiableAt ℝ H y)
    (β ε : ℝ) (v : Space 3) : fderiv ℝ (topForm r H β ε) y v =
      (1 - r y) * fderiv ℝ H y v + (3 - r y) * (β * v 3) -
        (H y + β * (y 3 - ε)) * fderiv ℝ r y v := by
  have h3 := (EuclideanSpace.proj (3 : Fin 4) : Space 3 →L[ℝ] ℝ).hasFDerivAt (x := y)
  rw [show fderiv ℝ (topForm r H β ε) y = _ from (((hr.hasFDerivAt.const_sub 1).mul
    hH.hasFDerivAt).add ((hr.hasFDerivAt.const_sub 3).mul ((h3.sub_const ε).const_mul β))).fderiv]
  simp
  ring

theorem fderiv_flat_axis (s : Fin 3 → ℝ) (y : Space 3) :
    fderiv ℝ (flat s) y (basisVector 0) = y 0 ^ 2 + 1 := by
  rw [flat_eq_cubic, (hasFDerivAt_cubic s 1 y).fderiv, cubicD_basisVector_zero]

/-- Far out on the axis the regular function has the sign of the first coordinate. -/
theorem mul_flat_pos {s : Fin 3 → ℝ} (hs : ∀ i, s i ^ 2 = 1) (h0 : 55 ^ 2 ≤ y 0 ^ 2)
    (h1 : transSq y ≤ 95 ^ 2) : 0 < y 0 * flat s y := by
  have hQ := abs_le.1 (abs_transForm_le hs y)
  unfold BirthModel.flat
  rcases le_or_gt 0 (y 0) with hp | hn
  · have : 55 ≤ y 0 := by nlinarith
    exact mul_pos (by linarith) (by nlinarith)
  · have : y 0 ≤ -55 := by nlinarith
    exact mul_pos_of_neg_of_neg hn (by nlinarith)

/-- Where the wall has the regular function in it and the factor is less than one, it rises along
the first axis. -/
theorem fderiv_topForm_axis_pos (hr : IsTopShape r) {s : Fin 3 → ℝ} (hs : ∀ i, s i ^ 2 = 1)
    (hH : H =ᶠ[𝓝 y] flat s) (h1 : r y < 1) (hz : topForm r H β ε y = 0) :
    0 < fderiv ℝ (topForm r H β ε) y (basisVector 0) := by
  rw [fderiv_topForm_apply (hr.contDiff.differentiable (by simp) y)
    (((contDiff_flat s).differentiable (by simp) y).congr_of_eventuallyEq hH), hH.fderiv_eq,
    fderiv_flat_axis]
  simp only [basisVector, PiLp.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
  have hfirst : 0 < (1 - r y) * (y 0 ^ 2 + 1) := mul_pos (by linarith) (by positivity)
  set d := fderiv ℝ r y (EuclideanSpace.single (0 : Fin 4) 1)
  suffices (H y + β * (y 3 - ε)) * d ≤ 0 by linarith
  by_cases hd : d = 0
  · simp [hd]
  obtain ⟨h55, h95⟩ := hr.changes y hd
  have hpos := mul_flat_pos hs h55 h95
  have hd' : y 0 * d ≤ 0 := hr.mul_deriv_nonpos y
  rw [topForm, hH.self_of_nhds] at hz
  rw [hH.self_of_nhds]
  have hFd : flat s y * d ≤ 0 := by
    nlinarith [sq_nonneg (y 0), mul_nonpos_of_nonneg_of_nonpos hpos.le hd']
  have e : (3 - r y) * ((flat s y + β * (y 3 - ε)) * d) = 2 * (flat s y * d) := by
    linear_combination d * hz
  nlinarith [(hr.mem_Icc y).2]

/-- A factor equal to one is critical. -/
theorem IsTopShape.fderiv_eq_zero (hr : IsTopShape r) (h1 : r y = 1) : fderiv ℝ r y = 0 :=
  IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun x => h1 ▸ (hr.mem_Icc x).2)

/-- With the regular function the zero level of the top wall is regular. -/
theorem fderiv_topForm_flat_ne_zero (hr : IsTopShape r) {s : Fin 3 → ℝ} (hs : ∀ i, s i ^ 2 = 1)
    (hH : H =ᶠ[𝓝 y] flat s) (hβ : 0 < β) (hz : topForm r H β ε y = 0) :
    fderiv ℝ (topForm r H β ε) y ≠ 0 := fun e => by
  rcases (hr.mem_Icc y).2.lt_or_eq with h | h
  · exact (fderiv_topForm_axis_pos hr hs hH h hz).ne' (by rw [e]; rfl)
  · have he := fderiv_topForm_apply (hr.contDiff.differentiable (by simp) y)
      (((contDiff_flat s).differentiable (by simp) y).congr_of_eventuallyEq hH) β ε (basisVector 3)
    rw [e, hr.fderiv_eq_zero h, h] at he
    norm_num [hH.fderiv_eq] at he
    linarith

/-- Where the factor is constant and near one, the zero level is regular for any middle term of
bounded gradient. -/
theorem fderiv_topForm_height_ne_zero (hH : DifferentiableAt ℝ H y) {C ρ : ℝ}
    (hC : |fderiv ℝ H y (basisVector 3)| ≤ C) (hrho : r =ᶠ[𝓝 y] fun _ => ρ) (hρ : ρ ≤ 1)
    (hμ : (1 - ρ) * C < 2 * β) (hβ : 0 < β) : fderiv ℝ (topForm r H β ε) y ≠ 0 := fun e => by
  have he := fderiv_topForm_apply (r := r)
    ((differentiableAt_const ρ).congr_of_eventuallyEq hrho) hH β ε (basisVector 3)
  rw [e, hrho.fderiv_eq, hrho.self_of_nhds] at he
  simp at he
  nlinarith [abs_le.1 hC, mul_le_mul_of_nonneg_left hρ hβ.le,
    mul_le_mul_of_nonneg_left (abs_le.1 hC).1 (sub_nonneg.2 hρ)]

/-- Off the block the field is the first axis. -/
theorem flowField_eq_axis (h : 55 ^ 2 ≤ y 0 ^ 2 ∨ 78 ^ 2 ≤ transSq y) (s : Fin 3 → ℝ)
    (hs : ∀ i, s i ^ 2 = 1) : flowField s y = basisVector 0 := by
  have hQ := abs_le.1 (abs_transForm_le hs y)
  have h0 : blockCutoff s y = 0 := by
    unfold blockCutoff
    rcases h with h | h
    · rw [squareCutoff_eq_zero (by linarith)]; ring
    · rcases le_total 0 (transForm s y) with hp | hn
      · rw [squareCutoff_eq_zero (x := (transSq y + transForm s y) / 2) (by linarith)]; ring
      · rw [squareCutoff_eq_zero (x := (transSq y - transForm s y) / 2) (by linarith)]; ring
  simp [flowField, h0]

/-- With a factor slightly less than one on the block, the top wall of the function with the pair
is crossed upwards by the field. -/
theorem exists_topForm_flowField_pos (hε : 0 < ε) (hβ : 0 < β) :
    ∃ μ₀ ∈ Ioc (0 : ℝ) 1, ∀ μ ∈ Ioc 0 μ₀, ∀ y : Space 3, ‖y‖ ≤ 110 →
      topForm (fun z => (1 - μ) * plateau 55 78 z) (height (morseSign 1) 0) β ε y = 0 →
      0 < fderiv ℝ (topForm (fun z => (1 - μ) * plateau 55 78 z) (height (morseSign 1) 0) β ε) y
        (flowField (morseSign 1) y) := by
  have hs := morseSign_sq (m := 3) 1
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space 3) 110).exists_bound_of_continuousOn
    (contDiff_height (morseSign 1) 0).continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self (by norm_num)))
  refine ⟨min (1 / 2) (ε * β / (M + 1)),
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans (by norm_num)⟩,
    fun μ hμ y hy hz => ?_⟩
  have hμ1 : μ ≤ 1 / 2 := hμ.2.trans (min_le_left _ _)
  have hμ2 : μ * (M + 1) ≤ ε * β := by
    rw [← le_div_iff₀ (by linarith)]
    exact hμ.2.trans (min_le_right _ _)
  set r := fun z : Space 3 => (1 - μ) * plateau 55 78 z
  have hp := isTopShape_plateau (A := 55) (B := 78) le_rfl (by norm_num) (by norm_num)
  have hr : IsTopShape r := by
    simpa [r] using hp.add hp (sub_nonneg.2 (by linarith : μ ≤ 1)) le_rfl (by linarith [hμ.1])
  by_cases hin : y 0 ^ 2 ≤ 55 ^ 2 ∧ transSq y ≤ 78 ^ 2
  · have hry : r y = 1 - μ := by
      simp [r, plateau_eq_one (A := 55) (B := 78) (by norm_num) (by norm_num) hin.1 hin.2]
    have hdr : fderiv ℝ r y = 0 := IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun x => by
      rw [hry]
      exact mul_le_of_le_one_right (by linarith) (plateau_mem_Icc _ _ x).2)
    have hH := abs_le.1 (hM y (mem_closedBall_zero_iff.2 hy))
    rw [topForm, hry] at hz
    have h3 : 0 < y 3 := by
      by_contra! h3
      nlinarith [mul_le_mul_of_nonneg_left hH.2 hμ.1.le,
        mul_le_mul_of_nonneg_left h3 (mul_nonneg (by linarith [hμ.1] : (0 : ℝ) ≤ 2 + μ) hβ.le),
        mul_pos hε hβ, mul_nonneg hμ.1.le (mul_pos hε hβ).le]
    have hne : ∀ u : ℝ, y ≠ axisPoint 3 u := fun u e => by
      rw [e, show (3 : Fin 4) = (2 : Fin 3).succ from rfl, axisPoint_apply_succ] at h3
      exact lt_irrefl _ h3
    rw [fderiv_topForm_apply (hr.contDiff.differentiable (by simp) y)
      ((contDiff_height _ _).differentiable (by simp) y), hdr, hry,
      show (3 : Fin 4) = (2 : Fin 3).succ from rfl, flowField_apply_succ]
    have hpos := fderiv_height_flowField_pos hs (hne 1) (hne (-1))
    have hsg : morseSign (n := 3) 1 2 = 1 := by norm_num [morseSign]
    have hcut := (blockCutoff_mem_Icc (morseSign 1) y).1
    rw [hsg]
    simp only [zero_apply, mul_zero, sub_zero, one_mul]
    have h3' : 0 ≤ blockCutoff (morseSign 1) y * y (2 : Fin 3).succ := mul_nonneg hcut h3.le
    nlinarith [mul_pos hμ.1 hpos, mul_nonneg hβ.le h3']
  · have hout : 55 ^ 2 ≤ y 0 ^ 2 ∨ 78 ^ 2 ≤ transSq y := by
      rcases not_and_or.1 hin with h | h
      exacts [.inl (not_le.1 h).le, .inr (not_le.1 h).le]
    have h46 : (2048 : ℝ) < ‖y‖ ^ 2 := by
      rw [norm_sq_eq]
      rcases hout with h | h <;> nlinarith [transSq_nonneg y, sq_nonneg (y 0)]
    have hH : height (morseSign 1) 0 =ᶠ[𝓝 y] flat (morseSign 1) :=
      ((continuous_norm.pow 2).continuousAt.eventually (eventually_gt_nhds h46)).mono fun z hz =>
        height_zero_eq_flat _ hz.le
    rw [flowField_eq_axis hout _ hs]
    refine fderiv_topForm_axis_pos hr hs hH ?_ hz
    nlinarith [(plateau_mem_Icc 55 78 y).2, (plateau_mem_Icc 55 78 y).1, hμ.1]

end HandleCalculus.BirthModel

end
