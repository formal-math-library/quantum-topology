/-
Points moved little by meridians, and turnovers of ends.
-/
import Canon.Lemmas.Hyperbolic.Branched.System
import Canon.Lemmas.Geometry.Metric.HypConvex.Turnover

/-!
# Turnovers of ends

A point that a meridian moves by at most `3` is within `6` of the tube.  So if the meridians of
three ends multiply to one, some point is within `6` of two of the tubes.

## Main results

* `Hyperbolic.Branched.IsEndSystem.infDist_le_of_dist_mer_le`.
* `Hyperbolic.Branched.IsEndSystem.exists_near_two`.
-/

open Real Set Metric HypConvex

noncomputable section

namespace Hyperbolic.Branched.IsEndSystem

variable {X ι : Type*} [MetricSpace X] [CompleteSpace X] {D : X → UpperHalfSpace} {Sing : Set X}
  {E : ι → EndData X} {t₁ : ℝ} (hS : IsEndSystem D Sing E t₁)
  (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r)
include hS hX

/-- A point of an end is moved little. -/
theorem dist_mer_le_of_mem {i : ι} {a : X} (ha : a ∈ (E i).carrier) :
    dist a ((E i).mer a) ≤ 1 / 80 := by
  have hR := hS.ten_thousand_lt_radius i
  have h := IsEnd.sinh_dist_mer_le hX hS.developing (hS.isEnd i)
    (hS.free hX (i := i) (x := a) (by rw [infDist_zero_of_mem ha]; linarith))
    (by linarith [hS.outer_le_forty i])
  rw [infDist_zero_of_mem ha, EndData.profile_zero] at h
  linarith [hS.outer_sub_inner_le i, hS.level_le,
    self_le_sinh_iff.2 (div_nonneg (dist_nonneg (x := a) (y := (E i).mer a)) zero_le_two)]

/-- **Beyond a tube the displacement is large**: a point moved by at most `3` is within `6`. -/
theorem infDist_le_of_dist_mer_le {i : ι} {x : X} (h : dist x ((E i).mer x) ≤ 3) :
    infDist x (E i).carrier ≤ (E i).radius (1 / 20) + 6 := by
  set R := (E i).radius (1 / 20) with hR
  have hR0 : 10000 < R := hS.ten_thousand_lt_radius i
  set r := infDist x (E i).carrier with hr
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨a, ha, had⟩ :=
    exists_foot hX (hS.isEnd i).convex (hS.isEnd i).nonempty (hS.isEnd i).isClosed x
  obtain ⟨c, hc⟩ := exists_segment_of_forall hX a x
  have hax : dist a x = r := by rw [dist_comm, had]
  have hr0 : 0 < r := by linarith
  have ht : R / r ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hr0).2 (by linarith)⟩
  have hc1 : infDist (c (R / r)) (E i).carrier = R := by
    refine le_antisymm ((infDist_le_dist_of_mem ha).trans_eq (by
      rw [dist_comm, hc.dist_left ht, hax, div_mul_cancel₀ _ hr0.ne'])) ?_
    have h := infDist_le_infDist_add_dist (x := x) (y := c (R / r)) (s := (E i).carrier)
    rw [dist_comm x, hc.dist_right ht, hax, ← hr, sub_mul, one_mul,
      div_mul_cancel₀ _ hr0.ne'] at h
    linarith
  have hsinh := IsEnd.sinh_dist_mer hX hS.developing (hS.isEnd i)
    (hS.free hX (i := i) (x := c (R / r)) (by linarith)) (by linarith [hS.outer_le_forty i])
    (by linarith)
  rw [hc1, hR, EndData.profile_radius (hS.isEnd i).outer_pos (hS.isEnd i).inner_nonneg
    (by norm_num)] at hsinh
  have hτ : 1 / 12 ≤ dist (c (R / r)) ((E i).mer (c (R / r))) := by
    by_contra hlt'
    rw [not_le] at hlt'
    have h1 : sinh (dist (c (R / r)) ((E i).mer (c (R / r))) / 2) < sinh (1 / 24) :=
      sinh_lt_sinh.2 (by linarith)
    have h2 : exp (1 / 24 : ℝ) ≤ 1 / (1 - 1 / 24) :=
      exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    have h3 := one_sub_le_exp_neg (1 / 24 : ℝ)
    rw [hsinh, sinh_eq] at h1
    norm_num at h2
    linarith
  have hgrow := height_le hX (E i).mer hc ht (hS.dist_mer_le_of_mem hX ha)
    (τ := 1 / 12) (by norm_num) (by norm_num) (by norm_num) hτ h
  rw [hax, sub_mul, one_mul, div_mul_cancel₀ _ hr0.ne'] at hgrow
  have hlog : log (8 * sinh (3 / 2) / (1 / 12)) ≤ 6 := by
    have hsp : 0 < sinh (3 / 2 : ℝ) := sinh_pos_iff.2 (by norm_num)
    rw [log_le_iff_le_exp (by positivity)]
    have e1 : sinh (3 / 2 : ℝ) ≤ exp (3 / 2) / 2 := by
      rw [sinh_eq]; linarith [exp_pos (-(3 / 2) : ℝ)]
    have e2 : exp (6 : ℝ) = exp (3 / 2) * exp (9 / 2) := by rw [← exp_add]; norm_num
    have e3 : (48 : ℝ) ≤ exp (9 / 2) := by
      have h1 : exp (9 / 2 : ℝ) = exp 1 ^ 4 * exp (1 / 2) := by
        rw [← exp_nat_mul, ← exp_add]; norm_num
      have h2 : (27 / 10 : ℝ) ^ 4 ≤ exp 1 ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 4
      have h3 : (1 : ℝ) ≤ exp (1 / 2) := one_le_exp (by norm_num)
      nlinarith
    rw [e2]
    nlinarith [mul_le_mul_of_nonneg_left e3 (exp_pos (3 / 2 : ℝ)).le]
  rcases le_max_iff.1 hgrow with h' | h' <;> linarith

/-- **Turnover**: if isometries displacing as three meridians multiply to one, some point is
within `6` of the first two tubes. -/
theorem exists_near_two (i j k : ι) {m n l : X ≃ᵢ X}
    (hm : ∀ x, dist x (m x) = dist x ((E i).mer x))
    (hn : ∀ x, dist x (n x) = dist x ((E j).mer x))
    (hl : ∀ x, dist x (l x) = dist x ((E k).mer x)) (hrel : ∀ x, m (n (l x)) = x) :
    ∃ w, infDist w (E i).carrier ≤ (E i).radius (1 / 20) + 6 ∧
      infDist w (E j).carrier ≤ (E j).radius (1 / 20) + 6 := by
  obtain ⟨u, hu⟩ := (hS.isEnd i).nonempty
  obtain ⟨v, hv⟩ := (hS.isEnd j).nonempty
  obtain ⟨z, hz⟩ := (hS.isEnd k).nonempty
  obtain ⟨c, hc⟩ := exists_segment_of_forall hX u v
  have hz' : dist z (m (n z)) ≤ 1 / 80 := by
    have h := hrel (l.symm z)
    rw [l.apply_symm_apply] at h
    have e : dist z (l.symm z) = dist z (l z) := by
      conv_lhs => rw [← l.dist_eq z (l.symm z), l.apply_symm_apply]
      exact dist_comm _ _
    rw [h, e, hl]
    exact hS.dist_mer_le_of_mem hX hz
  obtain ⟨t₀, ht₀, hleft, hright⟩ := exists_dist_map_le_turnover hX m n hc (by norm_num)
    ((hm u).trans_le (hS.dist_mer_le_of_mem hX hu))
    ((hn v).trans_le (hS.dist_mer_le_of_mem hX hv)) hz'
  exact ⟨c t₀,
    hS.infDist_le_of_dist_mer_le hX ((hm _).symm.trans_le (hleft t₀ ⟨ht₀.1, le_rfl⟩)),
    hS.infDist_le_of_dist_mer_le hX ((hn _).symm.trans_le (hright t₀ ⟨le_rfl, ht₀.2⟩))⟩

end Hyperbolic.Branched.IsEndSystem
