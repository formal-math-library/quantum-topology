/-
Radial maps that contract a ball.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Contractions of a ball

A ball in a Euclidean space is contracted to a smaller ball by a smooth family of radial maps which
rest outside a slightly larger ball.

## Main definitions

* `FurtherNotions.KirbyValue.contraction`: this family.

## Main results

* `FurtherNotions.KirbyValue.contraction_of_norm_le`: on the ball the maps are homotheties.
* `FurtherNotions.KirbyValue.exists_fderiv_contraction`: the differentials.
* `FurtherNotions.KirbyValue.exists_contraction_eq`: the points on a ray.
-/

open Set Function Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbyValue

variable {E : Type*} [NormedAddCommGroup E] {a b : ℝ}

/-- The function which is `1` up to the radius `a` and vanishes from the radius `b` on. -/
def plateau (a b : ℝ) (w : E) : ℝ :=
  Real.smoothTransition ((b ^ 2 - ‖w‖ ^ 2) / (b ^ 2 - a ^ 2))

/-- On the ball of radius `a` the function `plateau a b` is `1`. -/
theorem plateau_of_norm_le (ha : 0 ≤ a) (hab : a < b) {w : E} (hw : ‖w‖ ≤ a) :
    plateau a b w = 1 :=
  Real.smoothTransition.one_of_one_le <| by
    rw [one_le_div (by nlinarith)]
    nlinarith [norm_nonneg w]

/-- Outside the open ball of radius `b` the function `plateau a b` is `0`. -/
theorem plateau_of_le_norm (ha : 0 ≤ a) (hab : a < b) {w : E} (hw : b ≤ ‖w‖) :
    plateau a b w = 0 :=
  Real.smoothTransition.zero_of_nonpos <|
    div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by nlinarith)

/-- The values of the function `plateau a b` lie between `0` and `1`. -/
theorem plateau_mem (a b : ℝ) (w : E) : plateau a b w ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The factors of the contractions below are positive. -/
theorem factor_pos {κ s : ℝ} (hκ : κ ∈ Ico (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (a b : ℝ) (w : E) :
    0 < 1 - s * κ * plateau a b w := by
  obtain ⟨h1, h2⟩ := plateau_mem a b w
  have h3 : s * κ ≤ κ := mul_le_of_le_one_left hκ.1 hs.2
  nlinarith [mul_nonneg hs.1 hκ.1, hκ.2]

variable [InnerProductSpace ℝ E]

/-- The maps which contract the ball of radius `a` round the point `c` by the factor `1 - s κ`, and
rest outside the ball of radius `b`. -/
def contraction (c : E) (κ a b s : ℝ) (p : E) : E :=
  c + (1 - s * κ * plateau a b (p - c)) • (p - c)

variable {c p : E} {κ s : ℝ}

/-- The function `plateau a b` is smooth. -/
theorem contDiff_plateau (a b : ℝ) : ContDiff ℝ ∞ (plateau a b : E → ℝ) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

/-- The contractions depend smoothly on the parameter and on the point. -/
theorem contDiff_contraction (c : E) (κ a b : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × E => contraction c κ a b q.1 q.2 := by
  have h : ContDiff ℝ ∞ fun q : ℝ × E => q.2 - c := contDiff_snd.sub contDiff_const
  exact contDiff_const.add ((contDiff_const.sub ((contDiff_fst.mul contDiff_const).mul
    ((contDiff_plateau a b).comp h))).smul h)

/-- For the parameter `0` all points rest. -/
theorem contraction_zero (c : E) (κ a b : ℝ) (p : E) : contraction c κ a b 0 p = p := by
  simp [contraction]

/-- On the ball the maps are homotheties. -/
theorem contraction_of_norm_le (ha : 0 ≤ a) (hab : a < b) (hp : ‖p - c‖ ≤ a) :
    contraction c κ a b s p = c + (1 - s * κ) • (p - c) := by
  rw [contraction, plateau_of_norm_le ha hab hp, mul_one]

/-- Outside the larger ball the maps rest. -/
theorem contraction_of_le_norm (ha : 0 ≤ a) (hab : a < b) (hp : b ≤ ‖p - c‖) :
    contraction c κ a b s p = p := by
  rw [contraction, plateau_of_le_norm ha hab hp, mul_zero, sub_zero, one_smul, add_sub_cancel]

/-- The maps do not increase the distance from the centre. -/
theorem norm_contraction_sub_le (hκ : κ ∈ Ico (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (a b : ℝ)
    (p : E) : ‖contraction c κ a b s p - c‖ ≤ ‖p - c‖ := by
  have h1 := factor_pos hκ hs a b (p - c)
  have h2 := mul_nonneg (mul_nonneg hs.1 hκ.1) (plateau_mem a b (p - c)).1
  rw [contraction, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h1.le]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

/-- **The differentials of the contractions**: their eigenspaces are the radial line and its
complement. -/
theorem exists_fderiv_contraction (ha : 0 ≤ a) (hab : a < b) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (p : E) :
    ∃ β, 0 ≤ β ∧ ∀ u, fderiv ℝ (contraction c κ a b s) p u =
      (1 - s * κ * plateau a b (p - c)) • u + (β * inner ℝ (p - c) u) • (p - c) := by
  have h : 0 < b ^ 2 - a ^ 2 := by nlinarith
  set x := (b ^ 2 - ‖p - c‖ ^ 2) / (b ^ 2 - a ^ 2)
  refine ⟨s * κ * (deriv Real.smoothTransition x * (2 / (b ^ 2 - a ^ 2))),
    mul_nonneg (mul_nonneg hs hκ) (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg
      (by positivity)), fun u => ?_⟩
  have h0 : HasFDerivAt (fun p : E => p - c) (ContinuousLinearMap.id ℝ E) p :=
    (hasFDerivAt_id p).sub_const c
  have h1 : HasFDerivAt (fun p : E => (b ^ 2 - ‖p - c‖ ^ 2) / (b ^ 2 - a ^ 2)) _ p :=
    ((h0.norm_sq.const_sub (b ^ 2)).mul_const (b ^ 2 - a ^ 2)⁻¹)
  have hx : HasDerivAt Real.smoothTransition _ x :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt
  have h2 : HasFDerivAt (fun p : E => plateau a b (p - c)) _ p := hx.comp_hasFDerivAt p h1
  have h3 := ((h2.const_mul (s * κ)).const_sub 1).smul h0 |>.const_add c
  rw [show fderiv ℝ (contraction c κ a b s) p = _ from h3.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
  congr 2
  ring

/-- The differentials of the contractions are injective. -/
theorem injective_fderiv_contraction (ha : 0 ≤ a) (hab : a < b) (hκ : κ ∈ Ico (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (p : E) : Injective (fderiv ℝ (contraction c κ a b s) p) := by
  obtain ⟨β, hβ, h⟩ := exists_fderiv_contraction (c := c) ha hab hκ.1 hs.1 p
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  have h1 := congrArg (inner ℝ u) ((h u).symm.trans hu)
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_zero_right,
    real_inner_self_eq_norm_sq, real_inner_comm] at h1
  have h2 := mul_nonneg hβ (mul_self_nonneg (inner ℝ u (p - c)))
  have h3 := factor_pos hκ hs a b (p - c)
  have h4 : ‖u‖ ^ 2 = 0 := by
    by_contra h5
    have h6 : 0 < ‖u‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h5)
    nlinarith [mul_pos h3 h6]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)

/-- The contractions are injective. -/
theorem injective_contraction (hab : a < b) (ha : 0 ≤ a) (hκ : κ ∈ Ico (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) : Injective (contraction c κ a b s) := by
  intro p q h
  have h0 : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have h1 : (1 - s * κ * plateau a b (p - c)) • (p - c) =
      (1 - s * κ * plateau a b (q - c)) • (q - c) := add_left_cancel h
  have hn := congrArg norm h1
  have hp := factor_pos hκ hs a b (p - c)
  have hq := factor_pos hκ hs a b (q - c)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le] at hn
  -- the factors increase with the radius
  have key : ∀ v w : E, ‖v‖ ≤ ‖w‖ → plateau a b w ≤ plateau a b v := fun v w hvw =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right
      (by nlinarith [norm_nonneg v]) h0.le)
  have hsκ := mul_nonneg hs.1 hκ.1
  have h2 : ‖p - c‖ = ‖q - c‖ := by
    rcases lt_trichotomy ‖p - c‖ ‖q - c‖ with h3 | h3 | h3
    · have h4 := mul_le_mul_of_nonneg_left (key _ _ h3.le) hsκ
      nlinarith [norm_nonneg (p - c)]
    · exact h3
    · have h4 := mul_le_mul_of_nonneg_left (key _ _ h3.le) hsκ
      nlinarith [norm_nonneg (q - c)]
  have h3 : plateau a b (p - c) = plateau a b (q - c) := le_antisymm (key _ _ h2.ge) (key _ _ h2.le)
  rw [h3] at h1
  exact sub_left_injective (smul_right_injective E hq.ne' h1)

/-- The points outside the image of a small ball are images of points on the same rays. -/
theorem exists_contraction_eq {r : ℝ} (hr : 0 < r) (hra : r ≤ a) (hab : a < b)
    (hκ : κ ∈ Ico (0 : ℝ) 1) (h1 : (1 - κ) * r ≤ ‖p - c‖) (h2 : ‖p - c‖ ≤ b) :
    ∃ l > (0 : ℝ), r ≤ l * ‖p - c‖ ∧ l * ‖p - c‖ ≤ b ∧
      contraction c κ a b 1 (c + l • (p - c)) = p := by
  have h0 : 0 < ‖p - c‖ := lt_of_lt_of_le (mul_pos (by linarith [hκ.2]) hr) h1
  have ha := hr.trans_le hra
  let f : ℝ → ℝ := fun l => (1 - 1 * κ * plateau a b (l • (p - c))) * l
  have hf : Continuous f := (continuous_const.sub (continuous_const.mul
    ((contDiff_plateau a b).continuous.comp (continuous_id.smul continuous_const)))).mul
      continuous_id
  have hl : r / ‖p - c‖ ≤ b / ‖p - c‖ := div_le_div_of_nonneg_right (hra.trans hab.le) h0.le
  have hn : ∀ x : ℝ, 0 ≤ x → ‖(x / ‖p - c‖) • (p - c)‖ = x := fun x hx => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h0.ne']
  have hfr : f (r / ‖p - c‖) ≤ 1 := by
    simp only [f]
    rw [plateau_of_norm_le ha.le hab ((hn r hr.le).trans_le hra), one_mul, mul_one, ← mul_div_assoc]
    exact (div_le_one h0).2 h1
  have hfb : 1 ≤ f (b / ‖p - c‖) := by
    simp only [f]
    rw [plateau_of_le_norm ha.le hab (hn b (ha.trans hab).le).ge, mul_zero, sub_zero, one_mul]
    exact (one_le_div h0).2 h2
  obtain ⟨l, hl1, hl2⟩ := intermediate_value_Icc hl hf.continuousOn ⟨hfr, hfb⟩
  have h3 : r ≤ l * ‖p - c‖ := (div_le_iff₀ h0).1 hl1.1
  refine ⟨l, pos_of_mul_pos_left (hr.trans_le h3) h0.le, h3, (le_div_iff₀ h0).1 hl1.2, ?_⟩
  rw [contraction, add_sub_cancel_left, smul_smul, show (1 - 1 * κ * plateau a b (l • (p - c))) * l
    = 1 from hl2, one_smul, add_sub_cancel]

end FurtherNotions.KirbyValue

end
