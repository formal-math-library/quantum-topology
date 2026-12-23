/-
The turn of the legs of the plumbing model along straight edges.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.LipschitzFamily
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.Model
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The straight turn of the legs

Between the heights `3 / 4` and `5 / 4` the four legs of the knot of the plumbing model make a full
turn about the axis.  In four straight quarter turns they do the same up to a homeomorphism of space
near the legs.

## Main definitions

* `legTurn`: the turn in four straight quarter turns.

## Main results

* `exists_homeomorph_legTurn`: the homeomorphism.
-/

open Set Function
open scoped ContDiff NNReal

noncomputable section

namespace FurtherProofs.HaydenSundberg.Plumbing

/-- The time of the straight turn, from `0` to `4`. -/
def legTime (z : ℝ) : ℝ := max 0 (min 4 (8 * z - 6))

/-- The full turn in four straight quarter turns, clockwise. -/
def legTurn (z : ℝ) : ℂ :=
  ⟨|legTime z - 2| - 1, |legTime z - 1| - |legTime z - 3| - legTime z + 2⟩

/-- There is no turn away from the heights between `3 / 4` and `5 / 4`. -/
theorem legTurn_eq_one {z : ℝ} (hz : z ≤ 3 / 4 ∨ 5 / 4 ≤ z) : legTurn z = 1 := by
  rcases hz with hz | hz
  · have h : legTime z = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [legTurn, h]
    refine Complex.ext ?_ ?_ <;> norm_num [abs_of_pos, abs_of_neg]
  · have h : legTime z = 4 := by
      rw [legTime, min_eq_left (by linarith), max_eq_right (by norm_num)]
    rw [legTurn, h]
    refine Complex.ext ?_ ?_ <;> norm_num [abs_of_pos, abs_of_neg]

/-- The turn does not change fast. -/
private theorem exists_lipschitzWith_turn : ∃ K : ℝ≥0, LipschitzWith K fun z => (turn z : ℂ) := by
  have hs : HasCompactSupport fun z => (turn z : ℂ) - 1 :=
    HasCompactSupport.intro (isCompact_Icc (a := (3 : ℝ) / 4) (b := 5 / 4)) fun z hz => by
      have h : turn z = 1 := by
        by_cases h : z ≤ 3 / 4
        · exact turn_of_le h
        · exact turn_of_ge (le_of_not_gt fun h' => hz ⟨(not_le.1 h).le, h'.le⟩)
      rw [h, Circle.coe_one, sub_self]
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs
    (contDiff_turn.sub contDiff_const) (by simp)
  exact ⟨K, fun x y => by simpa [edist_sub_right] using hK x y⟩

/-- The straight turn does not change fast. -/
private theorem lipschitzWith_legTurn : LipschitzWith 32 legTurn := by
  have h : LipschitzWith 8 legTime := by
    refine LipschitzWith.const_max (LipschitzWith.const_min (LipschitzWith.of_dist_le_mul
      fun x y => ?_) 4) 0
    rw [Real.dist_eq, Real.dist_eq, show 8 * x - 6 - (8 * y - 6) = 8 * (x - y) by ring, abs_mul]
    norm_num
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 := h.dist_le_mul x y
  have h2 := abs_abs_sub_abs_le_abs_sub (legTime x - 2) (legTime y - 2)
  have h3 := abs_abs_sub_abs_le_abs_sub (legTime x - 1) (legTime y - 1)
  have h4 := abs_abs_sub_abs_le_abs_sub (legTime x - 3) (legTime y - 3)
  rw [sub_sub_sub_cancel_right] at h2 h3 h4
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h5 : (legTurn x - legTurn y).re = |legTime x - 2| - |legTime y - 2| := by
    rw [Complex.sub_re]
    show |legTime x - 2| - 1 - (|legTime y - 2| - 1) = _
    ring
  have h6 : (legTurn x - legTurn y).im = (|legTime x - 1| - |legTime y - 1|) -
      (|legTime x - 3| - |legTime y - 3|) - (legTime x - legTime y) := by
    rw [Complex.sub_im]
    show |legTime x - 1| - |legTime x - 3| - legTime x + 2 -
      (|legTime y - 1| - |legTime y - 3| - legTime y + 2) = _
    ring
  rw [h5, h6]
  have h7 := abs_sub (|legTime x - 1| - |legTime y - 1| - (|legTime x - 3| - |legTime y - 3|))
    (legTime x - legTime y)
  have h8 := abs_sub (|legTime x - 1| - |legTime y - 1|) (|legTime x - 3| - |legTime y - 3|)
  rw [Real.dist_eq] at h1
  norm_num at h1 ⊢
  linarith

/-- The two turns are never opposite. -/
private theorem turn_combo_ne_zero {u z : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 - u) • legTurn z + u • (turn z : ℂ) ≠ 0 := by
  have him : (turn z : ℂ).im = -Real.sin (2 * Real.pi * Real.smoothTransition (2 * z - 3 / 2)) := by
    rw [turn, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hhalf : Real.smoothTransition (1 / 2) = 1 / 2 := by
    have h := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    norm_num
  intro h0
  have h1 := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, Complex.zero_im] at h1
  have hπ := Real.pi_pos
  rcases le_or_gt z (3 / 4) with hz | hz
  · rw [legTurn_eq_one (Or.inl hz), turn_of_le hz, Circle.coe_one, ← add_smul] at h0
    simp at h0
  rcases le_or_gt (5 / 4) z with hz' | hz'
  · rw [legTurn_eq_one (Or.inr hz'), turn_of_ge hz', Circle.coe_one, ← add_smul] at h0
    simp at h0
  have ht : legTime z = 8 * z - 6 := by
    rw [legTime, min_eq_right (by linarith), max_eq_right (by linarith)]
  have hu1 : u ≠ 1 := fun h => by
    rw [h] at h0
    simp at h0
  rcases lt_trichotomy z 1 with h | rfl | h
  · have h2 : Real.smoothTransition (2 * z - 3 / 2) ≤ 1 / 2 :=
      hhalf ▸ Real.smoothTransition.monotone (by linarith)
    have h3 : (turn z : ℂ).im ≤ 0 := by
      rw [him, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)) (by nlinarith)
    have h4 : (legTurn z).im < 0 := by
      show |legTime z - 1| - |legTime z - 3| - legTime z + 2 < 0
      rw [ht, abs_of_neg (show 8 * z - 6 - 3 < 0 by linarith)]
      have := abs_lt.2 (⟨by linarith, by linarith⟩ : -1 < 8 * z - 6 - 1 ∧ 8 * z - 6 - 1 < 1)
      linarith
    nlinarith [hu.1, hu.2, lt_of_le_of_ne hu.2 hu1]
  · have h2 : (turn 1 : ℂ).re = -1 := by
      rw [turn, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, show (2 : ℝ) * 1 - 3 / 2 = 1 / 2 by
        norm_num, hhalf, Real.cos_neg, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
    have h3 : (legTurn 1).re = -1 := by
      show |legTime 1 - 2| - 1 = -1
      rw [ht]
      norm_num
    have h4 := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.zero_re, h2, h3] at h4
    linarith
  · have h2 : 1 / 2 ≤ Real.smoothTransition (2 * z - 3 / 2) :=
      hhalf ▸ Real.smoothTransition.monotone (by linarith)
    have h3 : 0 ≤ (turn z : ℂ).im := by
      rw [him, neg_nonneg, ← Real.sin_sub_two_pi]
      have h5 := Real.smoothTransition.le_one (2 * z - 3 / 2)
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)
    have h4 : 0 < (legTurn z).im := by
      show 0 < |legTime z - 1| - |legTime z - 3| - legTime z + 2
      rw [ht, abs_of_pos (show 0 < 8 * z - 6 - 1 by linarith)]
      have := abs_lt.2 (⟨by linarith, by linarith⟩ : -1 < 8 * z - 6 - 3 ∧ 8 * z - 6 - 3 < 1)
      linarith
    nlinarith [hu.1, hu.2, lt_of_le_of_ne hu.2 hu1]

/-- The straight turn is short. -/
private theorem norm_legTurn_le (z : ℝ) : ‖legTurn z‖ ≤ 1 := by
  have h0 : 0 ≤ legTime z := le_max_left _ _
  have h4 : legTime z ≤ 4 := max_le (by norm_num) (min_le_left _ _)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  show |(|legTime z - 2| - 1)| + |(|legTime z - 1| - |legTime z - 3| - legTime z + 2)| ≤ 1
  rcases abs_cases (legTime z - 2) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rcases abs_cases (legTime z - 1) with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases abs_cases (legTime z - 3) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
    rcases abs_cases (|legTime z - 2| - 1) with ⟨h, -⟩ | ⟨h, -⟩ <;>
    rcases abs_cases (|legTime z - 1| - |legTime z - 3| - legTime z + 2) with
      ⟨h', -⟩ | ⟨h', -⟩ <;>
    linarith

/-- **The two turns of the legs** differ by a homeomorphism of space near the legs. -/
theorem exists_homeomorph_legTurn : ∃ H : ℂ × ℝ ≃ₜ ℂ × ℝ,
    (∀ (c : ℂ) (z : ℝ), ‖c‖ ≤ 3 → H (legTurn z * c, z) = (turn z * c, z)) ∧
    ∀ q : ℂ × ℝ, (q.2 ≤ 1 / 2 ∨ 3 / 2 ≤ q.2 ∨ 4 ≤ ‖q.1‖) → H q = q := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_turn
  let m : ℝ → ℝ → ℂ := fun u z => (1 - u) • legTurn z + u • (turn z : ℂ)
  have hout : ∀ u z, z ∉ Ioo (3 / 4 : ℝ) (5 / 4) → m u z = 1 := fun u z hz => by
    have h : z ≤ 3 / 4 ∨ 5 / 4 ≤ z := by
      by_contra h
      push Not at h
      exact hz h
    have h' : turn z = 1 := h.elim turn_of_le turn_of_ge
    show (1 - u) • legTurn z + u • (turn z : ℂ) = 1
    rw [legTurn_eq_one h, h', Circle.coe_one, ← add_smul, sub_add_cancel, one_smul]
  -- the turns between the two are not short
  obtain ⟨δ, hδ, hm⟩ : ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ z, δ ≤ ‖m u z‖ := by
    obtain ⟨δ, hδ, h⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (3 / 4 : ℝ) (5 / 4))).exists_forall_le' (f := fun p =>
        ‖m p.1 p.2‖) (a := 0) (by
          have h1 := lipschitzWith_legTurn.continuous
          have h2 := hK.continuous
          fun_prop) fun p hp => norm_pos_iff.2 (turn_combo_ne_zero hp.1)
    refine ⟨min δ 1, lt_min hδ one_pos, fun u hu z => ?_⟩
    by_cases hz : z ∈ Ioo (3 / 4 : ℝ) (5 / 4)
    · exact (min_le_left _ _).trans (h (u, z) ⟨hu, Ioo_subset_Icc_self hz⟩)
    · rw [hout u z hz, norm_one]
      exact min_le_right _ _
  have hm1 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z, ‖m u z‖ ≤ 1 := fun u hu z => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Circle.norm_coe, Real.norm_of_nonneg (sub_nonneg.2 hu.2),
      Real.norm_of_nonneg hu.1]
    nlinarith [norm_legTurn_le z, hu.1, hu.2]
  -- Lipschitz bounds
  have hlip : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z z', ‖m u z - m u z'‖ ≤ (32 + K) * |z - z'| :=
    fun u hu z z' => by
      have h1 := lipschitzWith_legTurn.dist_le_mul z z'
      have h2 := hK.dist_le_mul z z'
      rw [dist_eq_norm, Real.dist_eq] at h1 h2
      have h3 : m u z - m u z' = (1 - u) • (legTurn z - legTurn z') +
          u • ((turn z : ℂ) - turn z') := by
        simp only [m]
        module
      rw [h3]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hu.2), Real.norm_of_nonneg hu.1]
      have h4 : ((32 : ℝ≥0) : ℝ) = 32 := rfl
      rw [h4] at h1
      nlinarith [mul_le_of_le_one_left (norm_nonneg (legTurn z - legTurn z'))
        (sub_le_self 1 hu.1), mul_le_of_le_one_left (norm_nonneg ((turn z : ℂ) - turn z')) hu.2]
  have hdiff : ∀ z z', ‖(turn z - legTurn z) - (turn z' - legTurn z')‖ ≤ (32 + K) * |z - z'| :=
    fun z z' => by
      have h1 := lipschitzWith_legTurn.dist_le_mul z z'
      have h2 := hK.dist_le_mul z z'
      rw [dist_eq_norm, Real.dist_eq] at h1 h2
      rw [sub_sub_sub_comm]
      refine (norm_sub_le _ _).trans ?_
      have h4 : ((32 : ℝ≥0) : ℝ) = 32 := rfl
      rw [h4] at h1
      linarith
  let f : ℝ → {p : ℂ × ℝ // ‖p.1‖ ≤ 3} → ℂ × ℝ := fun u x => (m u x.1.2 * x.1.1, x.1.2)
  have hdisp : ∀ u v x, f v x - f u x = ((v - u) • ((turn x.1.2 - legTurn x.1.2) * x.1.1), 0) :=
    fun u v x => by
      refine Prod.ext ?_ (sub_self _)
      show ((1 - v) • legTurn x.1.2 + v • (turn x.1.2 : ℂ)) * x.1.1 -
        ((1 - u) • legTurn x.1.2 + u • (turn x.1.2 : ℂ)) * x.1.1 = _
      simp only [Complex.real_smul]
      push_cast
      ring
  set L : ℝ := 32 + K with hL
  have hL0 : 0 ≤ L := by positivity
  have hD : ∀ z, ‖(turn z : ℂ) - legTurn z‖ ≤ 2 := fun z => by
    refine (norm_sub_le _ _).trans ?_
    rw [Circle.norm_coe]
    linarith [norm_legTurn_le z]
  have h1 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ x y,
      ‖f v x - f u x - (f v y - f u y)‖ ≤
        (2 * (1 + 3 * L) / δ + 3 * L + 6) * |v - u| * ‖f u x - f u y‖ := fun u hu v _ x y => by
    obtain ⟨⟨c, z⟩, hc⟩ := x
    obtain ⟨⟨c', z'⟩, hc'⟩ := y
    set N := ‖f u ⟨(c, z), hc⟩ - f u ⟨(c', z'), hc'⟩‖
    have hN0 : 0 ≤ N := norm_nonneg _
    have hN1 : ‖m u z * c - m u z' * c'‖ ≤ N := norm_fst_le (f u ⟨(c, z), hc⟩ - f u ⟨(c', z'), hc'⟩)
    have hN2 : |z - z'| ≤ N := norm_snd_le (f u ⟨(c, z), hc⟩ - f u ⟨(c', z'), hc'⟩)
    have hcc : ‖c - c'‖ ≤ (1 + 3 * L) / δ * N := by
      have h3 : m u z * (c - c') = m u z * c - m u z' * c' - (m u z - m u z') * c' := by ring
      have h4 : δ * ‖c - c'‖ ≤ N + L * |z - z'| * 3 := by
        calc δ * ‖c - c'‖ ≤ ‖m u z * (c - c')‖ := by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hm u hu z) (norm_nonneg _)
          _ ≤ _ := by
              rw [h3]
              refine (norm_sub_le _ _).trans (add_le_add hN1 ?_)
              rw [norm_mul]
              exact mul_le_mul (hlip u hu z z') hc' (norm_nonneg _) (by positivity)
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      nlinarith
    have hDD : ‖(turn z - legTurn z) * c - (turn z' - legTurn z') * c'‖ ≤
        (2 * (1 + 3 * L) / δ + 3 * L + 6) * N := by
      have h3 : (turn z - legTurn z) * c - (turn z' - legTurn z') * c' =
          (turn z - legTurn z) * (c - c') + (turn z - legTurn z - (turn z' - legTurn z')) * c' := by
        ring
      have h4 : ‖(turn z - legTurn z) * (c - c')‖ ≤ 2 * ((1 + 3 * L) / δ * N) := by
        rw [norm_mul]
        exact mul_le_mul (hD z) hcc (norm_nonneg _) zero_le_two
      have h5 : ‖(turn z - legTurn z - (turn z' - legTurn z')) * c'‖ ≤ L * N * 3 := by
        rw [norm_mul]
        exact mul_le_mul ((hdiff z z').trans (mul_le_mul_of_nonneg_left hN2 hL0)) hc'
          (norm_nonneg _) (by positivity)
      rw [h3]
      refine (norm_add_le _ _).trans ((add_le_add h4 h5).trans ?_)
      rw [add_mul, add_mul, mul_div_assoc]
      linarith
    rw [hdisp, hdisp, Prod.mk_sub_mk, sub_zero, ← smul_sub, Prod.norm_mk, norm_zero,
      max_eq_left (norm_nonneg _), norm_smul, Real.norm_eq_abs, mul_right_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right hDD (abs_nonneg _)
  have h2 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖f v x - f u x‖ ≤ (2 * (1 + 3 * L) / δ + 3 * L + 6) * |v - u| := fun u _ v _ x => by
    rw [hdisp, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), norm_smul, norm_mul,
      Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h4 : 0 ≤ 2 * (1 + 3 * L) / δ := by positivity
    nlinarith [hD x.1.2, x.2, norm_nonneg x.1.1, norm_nonneg ((turn x.1.2 : ℂ) - legTurn x.1.2)]
  obtain ⟨H, hH, hHQ⟩ := exists_homeomorph_of_family (r := 1 / 4) (by norm_num) h1 h2
    (Q := {q | q.2 ≤ 1 / 2 ∨ 3 / 2 ≤ q.2 ∨ 4 ≤ ‖q.1‖}) fun x => by
      by_cases hx : x.1.2 ∈ Ioo (3 / 4 : ℝ) (5 / 4)
      · refine Or.inr fun u hu q hq => ?_
        rcases hq with hq | hq | hq
        · refine le_trans ?_ (norm_snd_le _)
          exact le_trans (by linarith [hx.1]) (le_abs_self (x.1.2 - q.2))
        · refine le_trans ?_ (norm_snd_le _)
          exact le_trans (by linarith [hx.2]) (neg_le_abs (x.1.2 - q.2))
        · refine le_trans ?_ (norm_fst_le _)
          have h4 : ‖m u x.1.2 * x.1.1‖ ≤ 3 := by
            rw [norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (hm1 u hu _)).trans x.2
          have h5 := norm_sub_norm_le q.1 (m u x.1.2 * x.1.1)
          rw [norm_sub_rev] at h5
          show 1 / 4 ≤ ‖m u x.1.2 * x.1.1 - q.1‖
          linarith
      · refine Or.inl fun u _ => ?_
        show (m u x.1.2 * x.1.1, x.1.2) = (m 0 x.1.2 * x.1.1, x.1.2)
        rw [hout u _ hx, hout 0 _ hx]
  refine ⟨H, fun c z hc => ?_, hHQ⟩
  have h := hH ⟨(c, z), hc⟩
  simpa [f, m] using h

end FurtherProofs.HaydenSundberg.Plumbing
