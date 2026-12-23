/-
One turn around the origin along the sides of a quadrangle.
-/
import Canon.Lemmas.FundamentalGroup.TurnLoop

/-!
# One turn along the sides of a quadrangle

For two linearly independent vectors `v`, `w` the loop `t ↦ cos (2πt) v + sin (2πt) w` is homotopic,
in the space of nonzero vectors, to the boundary of the quadrangle with corners `v`, `w`, `-v`, `-w`.

* `Path.side`: the straight path from `v` to `w`.
* `Path.turn_homotopic_sides`: the loop is homotopic to the four sides.
-/

open unitInterval

noncomputable section

namespace Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The segment between two linearly independent vectors avoids the origin. -/
theorem side_ne_zero {v w : E} (hw : LinearIndependent ℝ ![v, w]) (t : ℝ) :
    (1 - t) • v + t • w ≠ 0 := fun h => by
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hw _ _ h
  linarith

/-- The straight path between two linearly independent vectors. -/
def side {v w : {u : E // u ≠ 0}} (hw : LinearIndependent ℝ ![v.1, w.1]) : Path v w where
  toFun t := ⟨(1 - (t : ℝ)) • v.1 + (t : ℝ) • w.1, side_ne_zero hw t⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

theorem side_apply {v w : {u : E // u ≠ 0}} (hw : LinearIndependent ℝ ![v.1, w.1]) (t : I) :
    (side hw t).1 = (1 - (t : ℝ)) • v.1 + (t : ℝ) • w.1 :=
  rfl

/-- The segment between two combinations of independent vectors avoids the origin when a linear
form is positive at both. -/
theorem quarter_ne_zero {v w : E} (hw : LinearIndependent ℝ ![v, w]) {c d x y s ε η : ℝ}
    (hcd : 0 < ε * c + η * d) (hxy : 0 < ε * x + η * y) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (1 - s) • (c • v + d • w) + s • (x • v + y • w) ≠ 0 := fun h => by
  have h' : ((1 - s) * c + s * x) • v + ((1 - s) * d + s * y) • w = 0 := by
    rw [← h]
    module
  obtain ⟨e1, e2⟩ := LinearIndependent.pair_iff.1 hw _ _ h'
  have e3 : (1 - s) * (ε * c + η * d) + s * (ε * x + η * y) = 0 := by
    linear_combination ε * e1 + η * e2
  rcases h0.eq_or_lt with rfl | h0
  · linarith
  · nlinarith [mul_pos h0 hxy, mul_nonneg (sub_nonneg.2 h1) hcd.le]

/-- **One turn around the origin** is homotopic to the four sides of a quadrangle. -/
theorem turn_homotopic_sides {v w v' w' : {u : E // u ≠ 0}} (hw : LinearIndependent ℝ ![v.1, w.1])
    (h1 : LinearIndependent ℝ ![w.1, v'.1]) (h2 : LinearIndependent ℝ ![v'.1, w'.1])
    (h3 : LinearIndependent ℝ ![w'.1, v.1]) (hv' : v'.1 = -v.1) (hw' : w'.1 = -w.1) :
    (turn v.1 w.1 hw).Homotopic (((side hw).trans (side h1)).trans ((side h2).trans (side h3))) := by
  have hpi := Real.pi_pos
  refine homotopic_of_segment_ne_zero _ _ fun t s => ?_
  obtain ⟨t, ht0, ht1⟩ := t
  obtain ⟨s, hs0, hs1⟩ := s
  have key : ∀ {c d : ℝ}, c ^ 2 + d ^ 2 = 1 → ∀ {ε η : ℝ}, ε ^ 2 = 1 → η ^ 2 = 1 → 0 ≤ ε * c →
      0 ≤ η * d → 0 < ε * c + η * d := fun {c d} h {ε η} hε hη h1 h2 => by
    have h3 : (ε * c) ^ 2 + (η * d) ^ 2 = 1 := by
      rw [mul_pow, mul_pow, hε, hη, one_mul, one_mul, h]
    by_contra h4
    have h5 : ε * c = 0 := by linarith
    have h6 : η * d = 0 := by linarith
    rw [h5, h6] at h3
    norm_num at h3
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  rw [turn_apply, trans_apply]
  split_ifs with h <;> rw [trans_apply] <;> split_ifs with h' <;> rw [side_apply] <;>
    dsimp only at h h' ⊢
  · have a1 : 0 ≤ Real.cos (2 * Real.pi * t) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
    have a2 : 0 ≤ Real.sin (2 * Real.pi * t) :=
      Real.sin_nonneg_of_mem_Icc ⟨by positivity, by nlinarith⟩
    exact quarter_ne_zero (ε := 1) (η := 1) hw
      (key hcs (by norm_num) (by norm_num) (by linarith) (by linarith)) (by linarith) hs0 hs1
  · have a1 : Real.cos (2 * Real.pi * t) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
    have a2 : 0 ≤ Real.sin (2 * Real.pi * t) :=
      Real.sin_nonneg_of_mem_Icc ⟨by positivity, by nlinarith⟩
    rw [hv', smul_neg, ← neg_smul, add_comm ((1 - (2 * (2 * t) - 1)) • w.1)]
    exact quarter_ne_zero (ε := -1) (η := 1) hw
      (key hcs (by norm_num) (by norm_num) (by linarith) (by linarith)) (by linarith) hs0 hs1
  · have a1 : Real.cos (2 * Real.pi * t) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
    have a2 : Real.sin (2 * Real.pi * t) ≤ 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)
    rw [hv', hw', smul_neg, smul_neg, ← neg_smul, ← neg_smul]
    exact quarter_ne_zero (ε := -1) (η := -1) hw
      (key hcs (by norm_num) (by norm_num) (by linarith) (by linarith)) (by linarith) hs0 hs1
  · have a1 : 0 ≤ Real.cos (2 * Real.pi * t) := by
      rw [← Real.cos_sub_two_pi]
      exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
    have a2 : Real.sin (2 * Real.pi * t) ≤ 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)
    rw [hw', smul_neg, ← neg_smul, add_comm (-(1 - (2 * (2 * t - 1) - 1)) • w.1)]
    exact quarter_ne_zero (ε := 1) (η := -1) hw
      (key hcs (by norm_num) (by norm_num) (by linarith) (by linarith)) (by linarith) hs0 hs1

end Path

end
