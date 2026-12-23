/-
The word of the curve half way between the lower arcs of Schubert's normal form.
-/
import Canon.Lemmas.Knot.PillowLink.Crossing
import Canon.Published3.Knot.TwoBridgeGroup

/-!
# The word of Schubert's normal form

The curve half way between the two lower arcs of Schubert's normal form runs along a line of the
pillowcase of the same direction.  It passes beneath the bridges at the heights `0, 1, …, 2p - 1`.
The passages are those of one of the arcs, forwards and backwards, and one around each of its ends.

## Main definitions and results

* `Knot.PillowLink.midline p q`: the half-way curve, by its height on the pillowcase.
* `Knot.PillowLink.IsCrossing.midline_cross`: the letter at an integral height.
* `Knot.PillowLink.IsCrossing.midline_word`: the whole word.
-/

open Real Set Metric Function Knot.TwoBridgeCover FundamentalGroup MulOpposite
open scoped unitInterval Topology

noncomputable section

namespace Knot.PillowLink

variable {Γ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
  {p : ℕ} {q b d : ℤ}

/-- The point of the torus depends continuously on its coordinates. -/
theorem continuous_torusPt {T : Type*} [TopologicalSpace T] {f g : T → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun t => torusPt (f t) (g t) :=
  (Circle.exp.continuous.comp (continuous_const.mul hf)).prodMk
    (Circle.exp.continuous.comp (continuous_const.mul hg))

/-- The curve half way between the two lower arcs, by the height on the pillowcase. -/
def midline (p : ℕ) (q : ℤ) : C(ℝ, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun s := equator (pillow (torusPt ((q * s - 2⁻¹) / p) s))
  continuous_toFun := continuous_equator.comp (continuous_pillow.comp
    (continuous_torusPt (by fun_prop) continuous_id))

/-- The half-way curve is the middle curve of the overlap. -/
theorem midline_eq_core (hΓ : IsExactTorusMap Γ q b p d) (hp : 0 < p) (s : ℝ) :
    midline p q s = core Γ (Circle.exp (π * ((s - d * 2⁻¹) / p))) := by
  have hdet : (q : ℝ) * d - b * p = 1 := by exact_mod_cast hΓ.1
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have e : core Γ (Circle.exp (π * ((s - d * 2⁻¹) / p))) =
      equator (Γ (pillow (torusPt ((s - d * 2⁻¹) / p) 2⁻¹))) := rfl
  rw [e, hΓ.2, torusFun_torusPt]
  change equator (pillow (torusPt _ _)) = _
  congr 3
  · field_simp
    linear_combination hdet
  · push_cast
    field_simp
    ring

/-- The inverse of a linear map of the pillowcase permutes the corners. -/
theorem mapsTo_corners_symm (hΓ : IsExactTorusMap Γ q b p d) : MapsTo Γ.symm corners corners := by
  have hT : IsTorusMap Γ q b p d := ⟨hΓ.1, 1, 1, one_pow 2, one_pow 2, hΓ.2⟩
  exact hT.symm.mapsTo_corners

/-- The half-way curve runs through the upper part and the caps. -/
theorem midline_mem_upper (hΓ : IsExactTorusMap Γ q b p d) (hp : 0 < p) (s : ℝ) :
    midline p q s ∈ upper := by
  rw [midline_eq_core hΓ hp]
  exact mem_upper_of_one_lt (core_mem (mapsTo_corners_symm hΓ) _).2

/-- The half-way curve passes beneath the bridges at the integral heights only. -/
theorem midline_mem_part (hΓ : IsExactTorusMap Γ q b p d) (hp : 0 < p) {s : ℝ}
    (hs : sin (π * s) ≠ 0) : midline p q s ∈ part 1 (Homeomorph.refl _) := by
  have h : 1 < gauge (shadow (midline p q s)) := by
    rw [midline_eq_core hΓ hp]
    exact (core_mem (mapsTo_corners_symm hΓ) _).2
  refine .inr ⟨fun hw => hs ?_, .inr h⟩
  exact (mem_wall_iff (Γ := Homeomorph.refl _) (sqrt_pos.2 zero_lt_two) (shadow_equator _)).1 hw

/-- The coordinates of the half-way curve. -/
theorem midline_apply (s : ℝ) : ∃ r : ℝ, 0 < r ∧
    r ^ 2 * (cos (π * ((q * s - 2⁻¹) / p)) ^ 2 + cos (π * s) ^ 2 +
      (sin (π * ((q * s - 2⁻¹) / p)) * sin (π * s)) ^ 2) = 1 ∧
    (midline p q s).1 1 = r * cos (π * s) ∧
    (midline p q s).1 3 = r * (sin (π * ((q * s - 2⁻¹) / p)) * sin (π * s)) := by
  set z := torusPt ((q * s - 2⁻¹) / p) s with hz
  have hn := norm_pos_iff.2 (pillowVec_ne_zero z.1 z.2)
  have hv : pillowVec z.1 z.2 = _ := pillowVec_torusPt ((q * s - 2⁻¹) / p) s
  have hsq := norm_sq_eq (pillowVec z.1 z.2)
  rw [hv] at hsq
  refine ⟨‖pillowVec z.1 z.2‖⁻¹, inv_pos.2 hn, ?_, ?_, ?_⟩
  · rw [hv, inv_pow, inv_mul_eq_one₀ (by rw [← hv]; positivity), hsq]
    simp
  · change (pillow z).1 1 = _
    rw [coe_pillow, PiLp.smul_apply, hv]
    simp
  · change (pillow z).1 2 = _
    rw [coe_pillow, PiLp.smul_apply, hv]
    simp

variable {Ψ : ∀ a b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Path a b → (FreeGroup (Fin 2))ᵐᵒᵖ}

/-- The passage of the half-way curve at an integral height. -/
theorem IsCrossing.midline_cross (h : IsCrossing Ψ) (hΓ : IsExactTorusMap Γ q b p d) (hp : 0 < p)
    {k : ℤ} {i : Fin 2} (hi : sgn i = cos (π * k)) {n : ℤ} (hn : n = 1 ∨ n = -1)
    (hs : n * sin (π * ((q * k - 2⁻¹) / p)) < 0) :
    Ψ _ _ (arcPath (midline p q) (k - 2⁻¹) (k + 2⁻¹)) = op (FreeGroup.of i ^ n) := by
  have hk0 : sin (π * k) = 0 := by rw [mul_comm]; exact sin_int_mul_pi k
  have hX : Continuous fun s : ℝ => n * sin (π * ((q * s - 2⁻¹) / p)) := by fun_prop
  have hnear : ∀ᶠ s in 𝓝 (k : ℝ), n * sin (π * ((q * s - 2⁻¹) / p)) < 0 ∧ abs (s - k) < 1 :=
    (hX.continuousAt.eventually_lt continuousAt_const hs).and
      (Metric.ball_mem_nhds (k : ℝ) one_pos)
  have hval : ∀ s, ∃ r : ℝ, 0 < r ∧ sgn i * (midline p q s).1 3 =
      r * (sin (π * ((q * s - 2⁻¹) / p)) * sin (π * (s - k))) := fun s => by
    obtain ⟨r, hr, -, -, h3⟩ := midline_apply (p := p) (q := q) s
    refine ⟨r, hr, ?_⟩
    rw [h3, hi, mul_sub, sin_sub, hk0]
    ring
  refine h.arcPath_cross (midline_mem_upper hΓ hp) (sub_lt_self _ (by norm_num))
    (lt_add_of_pos_right _ (by norm_num)) (fun s hs hsk => midline_mem_part hΓ hp fun h0 => ?_) ?_
    hn ?_ ?_
  · obtain ⟨m, hm⟩ := sin_eq_zero_iff.1 h0
    have hm' : s = m := by
      rw [mul_comm π] at hm
      exact (mul_right_cancel₀ pi_ne_zero hm).symm
    subst hm'
    have h1 : (m : ℝ) - k < 1 := by linarith [hs.2]
    have h2 : (k : ℝ) - m < 1 := by linarith [hs.1]
    have h1' : m - k < 1 := by exact_mod_cast h1
    have h2' : k - m < 1 := by exact_mod_cast h2
    exact hsk (by exact_mod_cast (by omega : m = k))
  · obtain ⟨r, hr, h1, h2, -⟩ := midline_apply (p := p) (q := q) k
    have hc := sin_sq_add_cos_sq (π * k)
    have hc' := sin_sq_add_cos_sq (π * ((q * k - 2⁻¹) / p))
    have hs' : 0 < sin (π * ((q * k - 2⁻¹) / p)) ^ 2 :=
      sq_pos_of_ne_zero fun h0 => by simp [h0] at hs
    change 1 < √2 * (sgn i * (midline p q k).1 1)
    rw [hk0] at hc h1
    have e : √2 * (cos (π * k) * (r * cos (π * k))) = √2 * r := by
      linear_combination √2 * r * hc
    rw [h2, hi, e, ← one_lt_sq_iff₀ (by positivity), mul_pow, sq_sqrt zero_le_two]
    nlinarith [sq_pos_of_pos hr]
  · filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hsk
    obtain ⟨r, hr, e⟩ := hval s
    have hneg : sin (π * (s - k)) < 0 := sin_neg_of_neg_of_neg_pi_lt
      (mul_neg_of_pos_of_neg pi_pos (sub_neg.2 hsk)) (by nlinarith [pi_pos, (abs_lt.1 hs.2).1])
    rw [e]
    nlinarith [mul_pos hr (mul_pos_of_neg_of_neg hs.1 hneg)]
  · filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hsk
    obtain ⟨r, hr, e⟩ := hval s
    have hpos : 0 < sin (π * (s - k)) := sin_pos_of_pos_of_lt_pi
      (mul_pos pi_pos (sub_pos.2 hsk)) (by nlinarith [pi_pos, (abs_lt.1 hs.2).2])
    rw [e]
    nlinarith [mul_pos hr (mul_pos_of_neg_of_neg hs.1 (neg_neg_of_pos hpos))]

/-- The sign of the sine between two multiples of `π`. -/
theorem sin_sign {a : ℕ} (hp : 0 < p) (ha : ¬p ∣ a) {δ : ℝ} (hδ : abs δ < 1) :
    0 < (-1) ^ (a / p) * sin (π * ((a + δ) / p)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hr : 1 ≤ a % p := Nat.one_le_iff_ne_zero.2 fun h => ha (Nat.dvd_of_mod_eq_zero h)
  have hr' : a % p + 1 ≤ p := Nat.mod_lt a hp
  have hr1 : (1 : ℝ) ≤ (a % p : ℕ) := by exact_mod_cast hr
  have hr2 : ((a % p : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast hr'
  have e : (a : ℝ) = p * (a / p : ℕ) + (a % p : ℕ) := by exact_mod_cast (Nat.div_add_mod a p).symm
  have e' : π * ((a + δ) / p) = π * (((a % p : ℕ) + δ) / p) + (a / p : ℕ) * π := by
    rw [e]
    field_simp
    ring
  rw [e', sin_add_nat_mul_pi, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  obtain ⟨h1, h2⟩ := abs_lt.1 hδ
  refine sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (div_pos (by linarith) hp')) ?_
  refine mul_lt_of_lt_one_right pi_pos ((div_lt_one hp').2 (by linarith))

/-- The bridge above the half-way curve at an integral height. -/
def side (k : ℕ) : Fin 2 := if Even k then 1 else 0

/-- The sign of the bridge at an integral height. -/
theorem sgn_side (k : ℕ) : sgn (side k) = cos (π * k) := by
  rw [mul_comm, cos_nat_mul_pi, side]
  split_ifs with h
  · simp [sgn, h.neg_one_pow]
  · simp [sgn, (Nat.not_even_iff_odd.1 h).neg_one_pow]

/-- The first letters of Schubert's word. -/
def firstLetters (p m j : ℕ) : FreeGroup (Fin 2) :=
  FreeGroup.mk <| (List.range j).map fun i =>
    (if Even i then 0 else 1, decide (Even ((i + 1) * m / p)))

/-- The next letter of Schubert's word. -/
theorem firstLetters_succ (p m j : ℕ) : firstLetters p m (j + 1) =
    firstLetters p m j * FreeGroup.of (side (j + 1)) ^ ((-1) ^ ((j + 1) * m / p) : ℤ) := by
  have e : FreeGroup.of (side (j + 1)) ^ ((-1) ^ ((j + 1) * m / p) : ℤ) =
      FreeGroup.mk [(if Even j then 0 else 1, decide (Even ((j + 1) * m / p)))] := by
    have hs : side (j + 1) = if Even j then 0 else 1 := by
      by_cases h : Even j <;> simp [side, Nat.even_add_one, h]
    rw [hs]
    by_cases h : Even ((j + 1) * m / p)
    · rw [h.neg_one_pow, zpow_one, decide_eq_true h]
      rfl
    · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow, zpow_neg_one, decide_eq_false h]
      rfl
  rw [e, firstLetters, firstLetters, FreeGroup.mul_mk, List.range_succ, List.map_append]
  rfl

/-- **The word of the half-way curve.** -/
theorem IsCrossing.midline_word {m : ℕ} (h : IsCrossing Ψ) (hΓ : IsExactTorusMap Γ m b p d)
    (hp : 0 < p) (hm : Odd m) (hpm : p.Coprime m) :
    Ψ _ _ (arcPath (midline p m) (-2⁻¹) (2 * p - 2⁻¹)) =
      op (Published3.twoBridgeWord p m * (FreeGroup.of (side p))⁻¹ *
        (Published3.twoBridgeWord p m)⁻¹ * FreeGroup.of 1) := by
  set Θ : ℝ → ℝ → (FreeGroup (Fin 2))ᵐᵒᵖ := fun a b => Ψ _ _ (arcPath (midline p m) a b) with hΘ
  have hmul : ∀ a b c, Θ a c = Θ a b * Θ b c := h.arcPath_mul (midline_mem_upper hΓ hp)
  have hself : ∀ a, Θ a a = 1 := fun a => mul_eq_left.1 (hmul a a a).symm
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hcross : ∀ (k : ℕ) {n : ℤ}, (n = 1 ∨ n = -1) → n * sin (π * ((m * k - 2⁻¹) / p)) < 0 →
      Θ (k - 2⁻¹) (k + 2⁻¹) = op (FreeGroup.of (side k) ^ n) := fun k n hn hs => by
    have : Θ ((k : ℤ) - 2⁻¹) ((k : ℤ) + 2⁻¹) = _ :=
      h.midline_cross hΓ hp (by simpa using sgn_side k) hn (by simpa using hs)
    rwa [Int.cast_natCast] at this
  have hsign : ∀ j, j + 1 < p → ∀ {δ : ℝ}, abs δ < 1 →
      0 < (-1) ^ ((j + 1) * m / p) * sin (π * ((m * (j + 1) + δ) / p)) := fun j hj δ hδ => by
    have := sin_sign hp (fun hd => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) hj
      (hpm.dvd_of_dvd_mul_right hd)) hδ
    rwa [Nat.cast_mul, Nat.cast_succ, mul_comm ((j : ℝ) + 1)] at this
  have hε : ∀ a : ℕ, ((-1) ^ a : ℤ) = 1 ∨ ((-1) ^ a : ℤ) = -1 := fun a => neg_one_pow_eq_or ℤ a
  -- forwards
  have hfwd : ∀ j < p, Θ 2⁻¹ (j + 2⁻¹) = op (firstLetters p m j)⁻¹ := by
    intro j
    induction j with
    | zero =>
      intro _
      have e : firstLetters p m 0 = 1 := rfl
      rw [e, Nat.cast_zero, zero_add, hself, inv_one, op_one]
    | succ j ih =>
      intro hj
      have e : (j : ℝ) + 2⁻¹ = (j + 1 : ℕ) - 2⁻¹ := by
        push_cast
        ring
      have hn := hsign j hj (δ := -2⁻¹) (by norm_num [abs_lt])
      rw [hmul _ (j + 2⁻¹), ih (by omega), e, hcross (j + 1) (n := -(-1) ^ ((j + 1) * m / p))
        (by rcases hε ((j + 1) * m / p) with h | h <;> simp [h]) (by
          push_cast
          rw [sub_eq_add_neg]
          linarith), firstLetters_succ, mul_inv_rev, op_mul, zpow_neg]
  -- backwards
  have hbwd : ∀ j < p, Θ (2 * p - j - 2⁻¹) (2 * p - 2⁻¹) = op (firstLetters p m j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have e : firstLetters p m 0 = 1 := rfl
      rw [e, Nat.cast_zero, sub_zero, hself, op_one]
    | succ j ih =>
      intro hj
      obtain ⟨k, hk⟩ : ∃ k, 2 * p = k + (j + 1) := ⟨2 * p - (j + 1), by omega⟩
      have hk' : (2 * p : ℝ) = k + (j + 1) := by exact_mod_cast hk
      have e1 : (2 * p : ℝ) - (j + 1 : ℕ) - 2⁻¹ = k - 2⁻¹ := by
        rw [hk']
        push_cast
        ring
      have e2 : (2 * p : ℝ) - j - 2⁻¹ = k + 2⁻¹ := by
        rw [hk']
        ring
      have hn := hsign j hj (δ := 2⁻¹) (by norm_num [abs_lt])
      have hs : side k = side (j + 1) := by
        have : Even k ↔ Even (j + 1) := by
          have := (even_two_mul p)
          rw [hk, Nat.even_add] at this
          exact this
        simp only [side, this]
      have hsin : sin (π * ((m * k - 2⁻¹) / p)) = -sin (π * ((m * (j + 1) + 2⁻¹) / p)) := by
        have : π * ((m * k - 2⁻¹) / p) =
            -(π * ((m * (j + 1) + 2⁻¹) / p)) + m * (2 * π) := by
          have hk2 : (k : ℝ) = 2 * p - (j + 1) := by linarith
          rw [hk2]
          field_simp
          ring
        rw [this, sin_add_nat_mul_two_pi, sin_neg]
      rw [hmul _ (2 * p - j - 2⁻¹), ih (by omega), e1, e2, hcross k (n := (-1) ^ ((j + 1) * m / p))
        (hε _) (by
          push_cast
          rw [hsin]
          linarith), firstLetters_succ, op_mul, hs]
  have hπp : 0 < π * (2⁻¹ / p) ∧ π * (2⁻¹ / p) < π := by
    refine ⟨by positivity, mul_lt_of_lt_one_right pi_pos ((div_lt_one hp').2 ?_)⟩
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hpos := sin_pos_of_pos_of_lt_pi hπp.1 hπp.2
  have h0 : Θ (-2⁻¹) 2⁻¹ = op (FreeGroup.of 1) := by
    have := hcross 0 (n := 1) (.inl rfl) (by
      rw [show π * ((m * (0 : ℕ) - 2⁻¹) / p) = -(π * (2⁻¹ / p)) by push_cast; ring, sin_neg]
      push_cast
      linarith)
    simpa [side] using this
  have h1 : Θ (p - 2⁻¹) (p + 2⁻¹) = op (FreeGroup.of (side p))⁻¹ := by
    have := hcross p (n := -1) (.inr rfl) (by
      rw [show π * ((m * p - 2⁻¹) / p) = -(π * (2⁻¹ / p)) + m * π by field_simp; ring,
        sin_add_nat_mul_pi, hm.neg_one_pow, sin_neg]
      push_cast
      linarith)
    rwa [zpow_neg_one] at this
  have e1 : (p : ℝ) - 2⁻¹ = (p - 1 : ℕ) + 2⁻¹ := by
    rw [Nat.cast_pred hp]
    ring
  have e2 : (p : ℝ) + 2⁻¹ = 2 * p - (p - 1 : ℕ) - 2⁻¹ := by
    rw [Nat.cast_pred hp]
    ring
  have e3 : firstLetters p m (p - 1) = Published3.twoBridgeWord p m := rfl
  change Θ _ _ = _
  rw [hmul _ 2⁻¹, hmul 2⁻¹ (p - 2⁻¹), hmul (p - 2⁻¹) (p + 2⁻¹), h0, h1, e1,
    hfwd _ (Nat.sub_lt hp one_pos), e2, hbwd _ (Nat.sub_lt hp one_pos), e3]
  simp only [← op_mul, mul_assoc]

end Knot.PillowLink
