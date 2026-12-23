/-
The part of the saddle surface around its critical point is a disc.
-/
import Canon.Lemmas.Knot.Cobordism.SaddleSurface
import Canon.Lemmas.Topology.BallGluing

/-!
# The part of the saddle around its critical point

Between the times `7 / 16` and `9 / 16`, over the interval `|q| ≤ 3 / 4` of the second coordinate,
the saddle surface is a closed disc: the band of a saddle move.

Write `z = κ q (1 - q²)`, which falls from `1` to `0` as `|q|` rises from `0` to `3 / 4`, and
`τ = 8 (t - 7 / 16)`, which runs over `[0, 1]`. There the profile of the saddle is
`(4 - q²) / 16 * (1 - 29 z / 30 - τ z / 15)`. The first coordinate `p`, divided by the square root
of `(4 - q²) / 16 * (1 - 29 z / 30) * (1 + τ)`, is a number `u` of `[-1, 1]`, and for a given `u`
the number `± (1 - z)`, with the sign of `q`, runs over an interval symmetric about `0`, whose
half-length is a positive continuous function of `u`. So the piece is a square.

## Main results

* `Knot.nonempty_homeomorph_saddlePart`: the piece is homeomorphic to the closed unit disc.
-/

open Set

namespace Knot

/-! ### The bump in the profile -/

/-- The bump of the saddle is positive for `|q| < 3 / 4`. -/
theorem saddleBump_pos_of_sq_lt {q : ℝ} (h : q ^ 2 < 9 / 16) : 0 < saddleBump q := by
  have h1 : smoothStep (1 / 4) (9 / 16) (q ^ 2) < 1 :=
    Real.smoothTransition.lt_one_of_lt_one (by rw [div_lt_one (by norm_num)]; linarith)
  unfold saddleBump
  linarith

/-- The product of the bump and `1 - q²` decreases strictly on `[0, 3 / 4]`. -/
theorem saddleBump_mul_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 3 / 4) :
    saddleBump b * (1 - b ^ 2) < saddleBump a * (1 - a ^ 2) := by
  have h1 : a ^ 2 < b ^ 2 := by nlinarith
  have h2 : b ^ 2 ≤ 9 / 16 := by nlinarith
  have h3 : saddleBump b ≤ saddleBump a := by
    have := monotone_smoothStep (a := 1 / 4) (b := 9 / 16) (by norm_num) h1.le
    unfold saddleBump
    linarith
  have h4 := saddleBump_pos_of_sq_lt (h1.trans_le h2)
  calc saddleBump b * (1 - b ^ 2) ≤ saddleBump a * (1 - b ^ 2) :=
        mul_le_mul_of_nonneg_right h3 (by linarith)
    _ < saddleBump a * (1 - a ^ 2) := mul_lt_mul_of_pos_left (by linarith) h4

/-- The bump of the saddle is an even function. -/
theorem saddleBump_abs (q : ℝ) : saddleBump |q| = saddleBump q := by
  rw [saddleBump, saddleBump, sq_abs]

/-- A coordinate on `[-3 / 4, 3 / 4]`, increasing from `-1` to `1`, whose absolute value is
`1 - κ q (1 - q²)`. -/
theorem exists_saddle_coordinate : ∃ r : ℝ → ℝ, Continuous r ∧ InjOn r (Icc (-(3 / 4)) (3 / 4)) ∧
    SurjOn r (Icc (-(3 / 4)) (3 / 4)) (Icc (-1) 1) ∧
    ∀ q, q ^ 2 ≤ 9 / 16 → |r q| = 1 - saddleBump q * (1 - q ^ 2) := by
  have hz : Continuous fun q : ℝ => saddleBump q * (1 - q ^ 2) :=
    contDiff_saddleBump.continuous.mul (by fun_prop)
  have hz0 : saddleBump 0 * (1 - (0 : ℝ) ^ 2) = 1 := by
    norm_num [saddleBump_of_sq_le]
  have hle : ∀ q : ℝ, q ^ 2 ≤ 9 / 16 → saddleBump q * (1 - q ^ 2) ≤ 1 := fun q hq => by
    have h0 := saddleBump_nonneg q
    have h1 := saddleBump_le_one q
    nlinarith [sq_nonneg q]
  let r : ℝ → ℝ := fun q =>
    if 0 ≤ q then 1 - saddleBump q * (1 - q ^ 2) else saddleBump q * (1 - q ^ 2) - 1
  have hr : Continuous r := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id
      fun q hq => ?_
    rw [← hq, hz0]
  have hpos : ∀ q, 0 ≤ q → r q = 1 - saddleBump q * (1 - q ^ 2) := fun q hq => if_pos hq
  have hneg : ∀ q, q < 0 → r q = saddleBump q * (1 - q ^ 2) - 1 := fun q hq =>
    if_neg (not_le.2 hq)
  have hmono : StrictMonoOn r (Icc (-(3 / 4)) (3 / 4)) := by
    intro a ha b hb hab
    rcases le_or_gt 0 a with h0 | h0
    · rw [hpos a h0, hpos b (h0.trans hab.le)]
      have := saddleBump_mul_lt h0 hab hb.2
      linarith
    · have ha1 : saddleBump a * (1 - a ^ 2) < 1 := by
        have := saddleBump_mul_lt le_rfl (neg_pos.2 h0) (by linarith [ha.1])
        rwa [hz0, ← abs_of_neg h0, saddleBump_abs, sq_abs] at this
      rcases le_or_gt 0 b with h1 | h1
      · rw [hneg a h0, hpos b h1]
        have := hle b (by nlinarith [hb.2])
        linarith
      · rw [hneg a h0, hneg b h1]
        have := saddleBump_mul_lt (neg_pos.2 h1).le (neg_lt_neg hab) (by linarith [ha.1])
        rw [← abs_of_neg h0, ← abs_of_neg h1, saddleBump_abs, saddleBump_abs, sq_abs, sq_abs]
          at this
        linarith
  refine ⟨r, hr, hmono.injOn, ?_, fun q hq => ?_⟩
  · have h1 : r (3 / 4) = 1 := by
      rw [hpos _ (by norm_num), saddleBump_of_le_sq (by norm_num)]
      norm_num
    have h2 : r (-(3 / 4)) = -1 := by
      rw [hneg _ (by norm_num), saddleBump_of_le_sq (by norm_num)]
      norm_num
    have := intermediate_value_Icc (by norm_num : -(3 / 4 : ℝ) ≤ 3 / 4) hr.continuousOn
    rwa [h1, h2] at this
  · have h1 := hle q hq
    rcases le_or_gt 0 q with h0 | h0
    · rw [hpos q h0, abs_of_nonneg (by linarith)]
    · rw [hneg q h0, abs_of_nonpos (by linarith)]
      ring

/-- The profile between the times `7 / 16` and `9 / 16`. -/
theorem saddleProfile_of_mem {t : ℝ} (h : t ∈ Icc (7 / 16 : ℝ) (9 / 16)) (q : ℝ) :
    saddleProfile q t = (4 - q ^ 2) / 16 *
      (1 - 29 / 30 * (saddleBump q * (1 - q ^ 2)) -
        8 * (t - 7 / 16) * (saddleBump q * (1 - q ^ 2) / 15)) := by
  rw [saddleProfile, saddleTime_of_mem h.1 h.2]
  ring

/-! ### The equation of the piece -/

/-- On the piece the square `w` of the normalised first coordinate is at most `1`, and `1 - z` is
at most a function of `w`. -/
theorem saddle_equation_le {z τ w : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hw : 0 ≤ w)
    (h : w * ((1 - 29 / 30 * z) * (1 + τ)) = 1 - 29 / 30 * z - τ * (z / 15)) :
    w ≤ 1 ∧ 1 - z ≤ (2 - max 0 (1 - 2 * w)) / (2 + 29 * max 0 (1 - 2 * w)) := by
  have hg : 0 < 1 - 29 / 30 * z := by linarith
  have hw1 : w ≤ 1 := by
    have h1 : w * (1 - 29 / 30 * z) ≤ 1 * (1 - 29 / 30 * z) := by
      have h2 : 0 ≤ w * (1 - 29 / 30 * z) * τ := mul_nonneg (mul_nonneg hw hg.le) hτ0
      have h3 : 0 ≤ τ * (z / 15) := mul_nonneg hτ0 (by linarith)
      linarith
    exact le_of_mul_le_mul_right h1 hg
  refine ⟨hw1, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  rcases le_total (1 - 2 * w) 0 with h1 | h1
  · rw [max_eq_left h1]
    linarith
  · rw [max_eq_right h1]
    rcases hτ0.eq_or_lt with h2 | h2
    · rw [← h2] at h
      have : w = 1 := by
        have h3 : w * (1 - 29 / 30 * z) = 1 * (1 - 29 / 30 * z) := by linarith
        exact mul_right_cancel₀ hg.ne' h3
      linarith
    · have h3 : τ * (z / 15 - (1 - 2 * w) * (1 - 29 / 30 * z)) =
          (1 - τ) * ((1 - w) * (1 - 29 / 30 * z)) := by linarith
      have h4 : 0 ≤ (1 - τ) * ((1 - w) * (1 - 29 / 30 * z)) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) hg.le)
      have h5 : 0 ≤ z / 15 - (1 - 2 * w) * (1 - 29 / 30 * z) :=
        nonneg_of_mul_nonneg_right (h3 ▸ h4) h2
      linarith

/-- The equation of the piece is solvable in the time where `1 - z` is at most the function of
`w`. -/
theorem exists_saddle_equation {z w : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (h : 1 - z ≤ (2 - max 0 (1 - 2 * w)) / (2 + 29 * max 0 (1 - 2 * w))) :
    ∃ τ ∈ Icc (0 : ℝ) 1,
      w * ((1 - 29 / 30 * z) * (1 + τ)) = 1 - 29 / 30 * z - τ * (z / 15) := by
  have hg : 0 < 1 - 29 / 30 * z := by linarith
  have hm : (1 - 2 * w) * (1 - 29 / 30 * z) ≤ z / 15 := by
    rw [le_div_iff₀ (by positivity)] at h
    rcases le_total (1 - 2 * w) 0 with h1 | h1
    · have := mul_nonpos_of_nonpos_of_nonneg h1 hg.le
      linarith
    · rw [max_eq_right h1] at h
      linarith
  have hwg : 0 ≤ w * (1 - 29 / 30 * z) := mul_nonneg hw0 hg.le
  have hd : 0 < w * (1 - 29 / 30 * z) + z / 15 := by linarith
  refine ⟨(1 - 29 / 30 * z) * (1 - w) / (w * (1 - 29 / 30 * z) + z / 15),
    ⟨div_nonneg (mul_nonneg hg.le (by linarith)) hd.le, ?_⟩, ?_⟩
  · rw [div_le_one hd]
    linarith
  · have := div_mul_cancel₀ ((1 - 29 / 30 * z) * (1 - w)) hd.ne'
    linarith

/-- The equation of the piece has at most one solution in the time. -/
theorem saddle_equation_unique {z w τ τ' : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hw0 : 0 ≤ w)
    (h : w * ((1 - 29 / 30 * z) * (1 + τ)) = 1 - 29 / 30 * z - τ * (z / 15))
    (h' : w * ((1 - 29 / 30 * z) * (1 + τ')) = 1 - 29 / 30 * z - τ' * (z / 15)) : τ = τ' := by
  have hg : 0 < 1 - 29 / 30 * z := by linarith
  have hwg : 0 ≤ w * (1 - 29 / 30 * z) := mul_nonneg hw0 hg.le
  have hd : w * (1 - 29 / 30 * z) + z / 15 ≠ 0 := fun h0 => by
    have h1 : z / 15 = 0 := by linarith
    have h2 : w * (1 - 29 / 30 * z) = 0 := by linarith
    have h3 : w = 0 := (mul_eq_zero.1 h2).resolve_right hg.ne'
    rw [h3, h1] at h
    linarith
  exact mul_right_cancel₀ hd (by linarith)

/-! ### The piece is a square -/

/-- The piece of the saddle in the coordinates `(p, q, t)` is homeomorphic to a square. -/
theorem nonempty_homeomorph_saddlePart_square :
    Nonempty ({P : ℝ × ℝ × ℝ | P.1 ^ 2 = saddleProfile P.2.1 P.2.2 ∧
      P.2.2 ∈ Icc (7 / 16 : ℝ) (9 / 16) ∧ |P.2.1| ≤ 3 / 4} ≃ₜ
        (Icc (-1) 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ))) := by
  obtain ⟨r, hr, hinj, hsurj, habs⟩ := exists_saddle_coordinate
  set K : Set (ℝ × ℝ × ℝ) := {P | P.1 ^ 2 = saddleProfile P.2.1 P.2.2 ∧
    P.2.2 ∈ Icc (7 / 16 : ℝ) (9 / 16) ∧ |P.2.1| ≤ 3 / 4}
  -- the squares of the second coordinates and the values of the bump
  have hsq : ∀ q : ℝ, |q| ≤ 3 / 4 → q ^ 2 ≤ 9 / 16 := fun q hq => by
    rw [← sq_abs]
    nlinarith [abs_nonneg q]
  have hz0 : ∀ q : ℝ, |q| ≤ 3 / 4 → 0 ≤ saddleBump q * (1 - q ^ 2) := fun q hq =>
    mul_nonneg (saddleBump_nonneg q) (by linarith [hsq q hq])
  have hz1 : ∀ q : ℝ, |q| ≤ 3 / 4 → saddleBump q * (1 - q ^ 2) ≤ 1 := fun q hq => by
    have := habs q (hsq q hq)
    linarith [abs_nonneg (r q)]
  -- the square of the divisor of the first coordinate
  let A : ℝ × ℝ → ℝ := fun Q =>
    (4 - Q.1 ^ 2) / 16 * ((1 - 29 / 30 * (saddleBump Q.1 * (1 - Q.1 ^ 2))) *
      (1 + 8 * (Q.2 - 7 / 16)))
  have hAc : Continuous A := by
    have := contDiff_saddleBump.continuous
    fun_prop
  have hA : ∀ Q : ℝ × ℝ, |Q.1| ≤ 3 / 4 → Q.2 ∈ Icc (7 / 16 : ℝ) (9 / 16) → 0 < A Q :=
    fun Q h1 h2 => mul_pos (by linarith [hsq _ h1])
      (mul_pos (by linarith [hz1 _ h1]) (by linarith [h2.1]))
  -- the half-length of the interval over a value of the first coordinate
  let ρ : ℝ → ℝ := fun u =>
    (2 - max 0 (1 - 2 * u ^ 2)) / (2 + 29 * max 0 (1 - 2 * u ^ 2))
  have hρc : Continuous ρ := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun u => ?_
    positivity
  have hρ : ∀ u, 0 < ρ u := fun u => by
    refine div_pos ?_ (by positivity)
    have : max 0 (1 - 2 * u ^ 2) ≤ 1 := max_le zero_le_one (by linarith [sq_nonneg u])
    linarith
  -- the equation of the piece in the normalised first coordinate
  have hkey : ∀ (u q t : ℝ), |q| ≤ 3 / 4 → t ∈ Icc (7 / 16 : ℝ) (9 / 16) →
      ((u * √(A (q, t))) ^ 2 = saddleProfile q t ↔
        u ^ 2 * ((1 - 29 / 30 * (saddleBump q * (1 - q ^ 2))) * (1 + 8 * (t - 7 / 16))) =
          1 - 29 / 30 * (saddleBump q * (1 - q ^ 2)) -
            8 * (t - 7 / 16) * (saddleBump q * (1 - q ^ 2) / 15)) := fun u q t hq ht => by
    have h4 : (4 - q ^ 2) / 16 ≠ 0 := by
      have := hsq q hq
      exact ne_of_gt (by linarith)
    rw [mul_pow, Real.sq_sqrt (hA (q, t) hq ht).le, saddleProfile_of_mem ht q]
    show u ^ 2 * ((4 - q ^ 2) / 16 * _) = _ ↔ _
    rw [mul_left_comm, mul_right_inj' h4]
  have hs : ∀ P ∈ K, P.1 / √(A P.2) * √(A P.2) = P.1 := fun P hP =>
    div_mul_cancel₀ _ (Real.sqrt_pos.2 (hA P.2 hP.2.2 hP.2.1)).ne'
  have heq : ∀ P ∈ K, (P.1 / √(A P.2)) ^ 2 *
      ((1 - 29 / 30 * (saddleBump P.2.1 * (1 - P.2.1 ^ 2))) * (1 + 8 * (P.2.2 - 7 / 16))) =
        1 - 29 / 30 * (saddleBump P.2.1 * (1 - P.2.1 ^ 2)) -
          8 * (P.2.2 - 7 / 16) * (saddleBump P.2.1 * (1 - P.2.1 ^ 2) / 15) := fun P hP =>
    (hkey _ _ _ hP.2.2 hP.2.1).1 (by rw [hs P hP]; exact hP.1)
  -- the map to the square
  let F : K → (Icc (-1) 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)) := fun P =>
    ⟨(P.1.1 / √(A P.1.2), r P.1.2.1 / ρ (P.1.1 / √(A P.1.2))), by
      obtain ⟨h1, h2⟩ := saddle_equation_le (hz0 _ P.2.2.2) (hz1 _ P.2.2.2)
        (by linarith [P.2.2.1.1]) (by linarith [P.2.2.1.2]) (sq_nonneg _) (heq P.1 P.2)
      refine ⟨abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h1), abs_le.1 ?_⟩
      rw [abs_div, abs_of_pos (hρ _), div_le_one (hρ _), habs _ (hsq _ P.2.2.2)]
      exact h2⟩
  have hF : Continuous F := by
    have h1 : Continuous fun P : K => P.1.1 / √(A P.1.2) :=
      (continuous_fst.comp continuous_subtype_val).div
        (hAc.comp (continuous_snd.comp continuous_subtype_val)).sqrt
        fun P => (Real.sqrt_pos.2 (hA P.1.2 P.2.2.2 P.2.2.1)).ne'
    exact (h1.prodMk (((hr.comp (continuous_fst.comp
      (continuous_snd.comp continuous_subtype_val)))).div (hρc.comp h1)
        fun P => (hρ _).ne')).subtype_mk _
  have hinjF : Function.Injective F := by
    intro P Q h
    have h1 : P.1.1 / √(A P.1.2) = Q.1.1 / √(A Q.1.2) :=
      congrArg (fun x : (Icc (-1) 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)) => x.1.1) h
    have h2 : r P.1.2.1 / ρ (P.1.1 / √(A P.1.2)) = r Q.1.2.1 / ρ (Q.1.1 / √(A Q.1.2)) :=
      congrArg (fun x : (Icc (-1) 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)) => x.1.2) h
    rw [h1, div_left_inj' (hρ _).ne'] at h2
    have h3 : P.1.2.1 = Q.1.2.1 := hinj (abs_le.1 P.2.2.2) (abs_le.1 Q.2.2.2) h2
    have h4 := heq P.1 P.2
    rw [h1, h3] at h4
    have h5 := saddle_equation_unique (hz0 _ Q.2.2.2) (hz1 _ Q.2.2.2) (sq_nonneg _) h4
      (heq Q.1 Q.2)
    have h6 : P.1.2 = Q.1.2 := Prod.ext h3 (by linarith)
    have h7 : P.1.1 = Q.1.1 := by
      rw [← hs P.1 P.2, ← hs Q.1 Q.2, h1, h6]
    exact Subtype.ext (Prod.ext h7 h6)
  have hsurjF : Function.Surjective F := by
    rintro ⟨⟨u, v⟩, hu, hv⟩
    have hu1 : u ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one u).2 (abs_le.2 hu)
    have hv1 : |v| ≤ 1 := abs_le.2 hv
    have hρ1 : ρ u ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (by positivity)
      linarith [le_max_left 0 (1 - 2 * u ^ 2)]
    have hvρ : |v * ρ u| ≤ ρ u := by
      rw [abs_mul, abs_of_pos (hρ u)]
      exact mul_le_of_le_one_left (hρ u).le hv1
    obtain ⟨q, hq, hqr⟩ := hsurj (abs_le.1 (hvρ.trans hρ1))
    have hq1 : |q| ≤ 3 / 4 := abs_le.2 hq
    obtain ⟨τ, hτ, h⟩ := exists_saddle_equation (hz0 q hq1) (hz1 q hq1) (sq_nonneg u) hu1
      (by rw [← habs q (hsq q hq1), hqr]; exact hvρ)
    have ht : 7 / 16 + τ / 8 ∈ Icc (7 / 16 : ℝ) (9 / 16) :=
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have h8 : 8 * (7 / 16 + τ / 8 - 7 / 16) = τ := by ring
    have hA0 := Real.sqrt_pos.2 (hA (q, 7 / 16 + τ / 8) hq1 ht)
    refine ⟨⟨(u * √(A (q, 7 / 16 + τ / 8)), q, 7 / 16 + τ / 8),
      (hkey u q _ hq1 ht).2 (by rw [h8]; exact h), ht, hq1⟩, ?_⟩
    have h9 : u * √(A (q, 7 / 16 + τ / 8)) / √(A (q, 7 / 16 + τ / 8)) = u :=
      mul_div_cancel_right₀ _ hA0.ne'
    refine Subtype.ext (Prod.ext h9 ?_)
    show r q / ρ (u * √(A (q, 7 / 16 + τ / 8)) / √(A (q, 7 / 16 + τ / 8))) = v
    rw [h9, hqr, mul_div_cancel_right₀ _ (hρ u).ne']
  have hcpt : IsCompact K := by
    have hsub : K ⊆ Icc (-1) 1 ×ˢ (Icc (-(3 / 4)) (3 / 4) ×ˢ Icc (7 / 16) (9 / 16)) := by
      intro P hP
      have h1 : P.1 ^ 2 ≤ 1 := by
        rw [hP.1]
        exact (saddleProfile_lt_one (by linarith [hsq _ hP.2.2]) _).le
      exact ⟨abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h1), abs_le.1 hP.2.2, hP.2.1⟩
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset ?_ hsub
    have h1 : Continuous fun P : ℝ × ℝ × ℝ => saddleProfile P.2.1 P.2.2 :=
      contDiff_saddleProfile.continuous.comp continuous_snd
    exact (isClosed_eq (continuous_fst.pow 2) h1).inter
      ((isClosed_Icc.preimage (continuous_snd.comp continuous_snd)).inter
        (isClosed_le (continuous_fst.comp continuous_snd).abs continuous_const))
  have : CompactSpace K := isCompact_iff_compactSpace.1 hcpt
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinjF, hsurjF⟩) hF⟩

/-- The part of the saddle between the times `7 / 16` and `9 / 16` and over `|q| ≤ 3 / 4` is
homeomorphic to the closed unit disc. -/
theorem nonempty_homeomorph_saddlePart :
    Nonempty ({p : EuclideanSpace ℝ (Fin 3) × ℝ | p ∈ saddleCarrier ∧
      p.2 ∈ Icc (7 / 16 : ℝ) (9 / 16) ∧ |p.1 1| ≤ 3 / 4} ≃ₜ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph_saddlePart_square
  have hfr : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    simp
  obtain ⟨f, -⟩ := Convex.exists_homeomorph_of_finrank_eq hfr
    ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)) (isCompact_Icc.prod isCompact_Icc)
    (by
      rw [interior_prod_eq, interior_Icc]
      exact (nonempty_Ioo.2 (by norm_num)).prod (nonempty_Ioo.2 (by norm_num)))
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (isCompact_closedBall _ _)
    (by
      rw [interior_closedBall _ one_ne_zero]
      exact ⟨0, Metric.mem_ball_self one_pos⟩)
  have hmem : ∀ P ∈ {P : ℝ × ℝ × ℝ | P.1 ^ 2 = saddleProfile P.2.1 P.2.2 ∧
      P.2.2 ∈ Icc (7 / 16 : ℝ) (9 / 16) ∧ |P.2.1| ≤ 3 / 4},
      saddlePlaneIncl P ∈ {p : EuclideanSpace ℝ (Fin 3) × ℝ | p ∈ saddleCarrier ∧
        p.2 ∈ Icc (7 / 16 : ℝ) (9 / 16) ∧ |p.1 1| ≤ 3 / 4} := fun P hP => by
    refine ⟨⟨saddlePlaneIncl_fst_two _, ?_⟩, ?_⟩
    · rw [saddlePlaneIncl_fst_zero, saddlePlaneIncl_fst_one, saddlePlaneIncl_snd]
      exact hP.1
    · rw [saddlePlaneIncl_fst_one, saddlePlaneIncl_snd]
      exact hP.2
  exact ⟨Homeomorph.trans
    { toFun := fun p => ⟨saddlePlaneCoord p.1, p.2.1.2, p.2.2⟩
      invFun := fun P => ⟨saddlePlaneIncl P.1, hmem P.1 P.2⟩
      left_inv := fun p => Subtype.ext (saddlePlaneIncl_saddlePlaneCoord p.2.1.1)
      right_inv := fun P => Subtype.ext (saddlePlaneCoord_saddlePlaneIncl P.1)
      continuous_toFun := (saddlePlaneCoord.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (saddlePlaneIncl.continuous.comp continuous_subtype_val).subtype_mk
        fun P => hmem P.1 P.2 } (e.trans f)⟩

end Knot
