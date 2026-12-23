import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# A homeomorphism of the plane that straightens the boundary of the square

The unit square of the plane is carried to the unit disc along the rays from the origin.  An
automorphism of the disc, repeated on every circle about the origin, then carries a given segment
in the middle of the lower side of the square to a half circle.  After a vertical shear the square
is the region between the segment from `-1` to `1` and the graph of twice the half circle, and the
given segment has become the graph.

* `exists_squareToDisc`: the square and the disc;
* `exists_squareToGraph`: the square and the region below the graph.
-/

noncomputable section

open Set Filter Topology

namespace FurtherProofs.HaydenSundberg

/-- A map that keeps norms and is continuous away from the origin is continuous. -/
theorem continuous_of_norm_eq {E F : Type*} [SeminormedAddCommGroup E] [NormedAddCommGroup F]
    {f : E → F} (h : ∀ z, ‖f z‖ = ‖z‖) (hc : ∀ z, ‖z‖ ≠ 0 → ContinuousAt f z) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : ‖z‖ = 0
  · have h0 : f z = 0 := norm_eq_zero.1 ((h z).trans hz)
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [h, hz] using (continuous_norm.tendsto z)
  · exact hc z hz

/-- The rotation of the circles about the origin that moves the points of each circle towards
`-1`, by the automorphism of the disc that fixes `1` and `-1`. -/
def circlePush (t : ℝ) (z : ℂ) : ℂ := ‖z‖ * ((z - t * ‖z‖) / (‖z‖ - t * z))

variable {t : ℝ}

/-- The denominator of `circlePush` does not vanish away from the origin. -/
theorem norm_sub_ne_zero (ht : |t| < 1) {z : ℂ} (hz : ‖z‖ ≠ 0) : (‖z‖ - t * z : ℂ) ≠ 0 := by
  intro h
  have h1 : ‖(‖z‖ : ℂ)‖ = ‖(t * z : ℂ)‖ := by rw [sub_eq_zero.1 h]
  rw [norm_mul, Complex.norm_real, Complex.norm_real, norm_norm, Real.norm_eq_abs] at h1
  have hz' : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
  nlinarith

/-- The map `circlePush` keeps the circles about the origin. -/
theorem norm_circlePush (ht : |t| < 1) (z : ℂ) : ‖circlePush t z‖ = ‖z‖ := by
  by_cases hz : ‖z‖ = 0
  · simp [circlePush, hz]
  have hne := norm_sub_ne_zero ht hz
  have key : ‖(z - t * ‖z‖ : ℂ)‖ = ‖(‖z‖ - t * z : ℂ)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    have hz2 : z.re * z.re + z.im * z.im = ‖z‖ * ‖z‖ := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, Complex.mul_im, zero_mul, sub_zero, mul_zero, add_zero,
      zero_sub]
    linear_combination (1 - t * t) * hz2
  rw [circlePush, norm_mul, norm_div, key, div_self (norm_ne_zero_iff.2 hne), mul_one,
    Complex.norm_real, norm_norm]

/-- The parameter `-t` inverts `circlePush`. -/
theorem circlePush_circlePush (ht : |t| < 1) (z : ℂ) : circlePush (-t) (circlePush t z) = z := by
  by_cases hz : ‖z‖ = 0
  · have : z = 0 := norm_eq_zero.1 hz
    simp [circlePush, this]
  have hne := norm_sub_ne_zero ht hz
  have h1 : (1 - t ^ 2 : ℂ) ≠ 0 := by
    have := abs_lt.1 ht
    have h2 : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith
    exact_mod_cast h2
  have hzc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hz
  have hn := norm_circlePush ht z
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d = ‖z‖ - t * z := ⟨_, rfl⟩
  rw [← hd] at hne
  have e1 : circlePush t z + t * ‖z‖ = ‖z‖ * (z * (1 - t ^ 2)) / d := by
    rw [circlePush, ← hd, eq_div_iff hne, add_mul, mul_assoc, div_mul_cancel₀ _ hne, hd]
    ring
  have e2 : ‖z‖ + t * circlePush t z = ‖z‖ * (‖z‖ * (1 - t ^ 2)) / d := by
    rw [circlePush, ← hd, eq_div_iff hne, add_mul, mul_assoc, mul_assoc, div_mul_cancel₀ _ hne, hd]
    ring
  conv_lhs => rw [circlePush]
  rw [hn, Complex.ofReal_neg, neg_mul, neg_mul, sub_neg_eq_add, sub_neg_eq_add, e1, e2]
  field_simp

/-- The homeomorphism of the plane that moves the points of each circle about the origin. -/
def circlePushHomeo (t : ℝ) (ht : |t| < 1) : ℂ ≃ₜ ℂ where
  toFun := circlePush t
  invFun := circlePush (-t)
  left_inv := circlePush_circlePush ht
  right_inv z := by
    have := circlePush_circlePush (t := -t) (by rwa [abs_neg]) z
    rwa [neg_neg] at this
  continuous_toFun := continuous_of_norm_eq (norm_circlePush ht) fun z hz => by
    unfold circlePush
    have h := norm_sub_ne_zero ht hz
    fun_prop (disch := exact h)
  continuous_invFun := continuous_of_norm_eq (norm_circlePush (by rwa [abs_neg])) fun z hz => by
    unfold circlePush
    have h := norm_sub_ne_zero (t := -t) (by rwa [abs_neg]) hz
    fun_prop (disch := exact h)

/-- The point of the complex plane with the coordinates of `z` turned by a quarter. -/
def quarterTurn (z : ℝ × ℝ) : ℂ := ⟨-z.2, z.1⟩

/-- A quarter turn keeps the points off the origin. -/
theorem norm_quarterTurn_ne_zero {z : ℝ × ℝ} (hz : ‖z‖ ≠ 0) : ‖quarterTurn z‖ ≠ 0 := fun h => by
  have h0 := norm_eq_zero.1 h
  have h1 : z.2 = 0 := neg_eq_zero.1 (congrArg Complex.re h0)
  have h2 : z.1 = 0 := congrArg Complex.im h0
  exact hz (by rw [show z = 0 from Prod.ext h2 h1, norm_zero])

/-- A quarter turn is continuous. -/
theorem continuous_quarterTurn : Continuous quarterTurn := by
  have : quarterTurn = fun z : ℝ × ℝ => ((-z.2 : ℝ) : ℂ) + (z.1 : ℝ) * Complex.I := by
    funext z
    exact Complex.ext (by simp [quarterTurn]) (by simp [quarterTurn])
  rw [this]
  fun_prop

/-- The map of `squareToDisc` carries the norm of the maximum to the Euclidean one. -/
theorem norm_mul_quarterTurn (z : ℝ × ℝ) :
    ‖((‖z‖ / ‖quarterTurn z‖ : ℝ) : ℂ) * quarterTurn z‖ = ‖z‖ := by
  by_cases hz : ‖z‖ = 0
  · rw [norm_eq_zero.1 hz]
    simp
  rw [norm_mul, Complex.norm_real, norm_div, norm_norm, norm_norm,
    div_mul_cancel₀ _ (norm_quarterTurn_ne_zero hz)]

/-- The homeomorphism of the plane that carries the squares about the origin to the discs with
the same half width, along the rays, followed by a quarter turn. -/
def squareToDisc : ℝ × ℝ ≃ₜ ℂ where
  toFun z := ((‖z‖ / ‖quarterTurn z‖ : ℝ) : ℂ) * quarterTurn z
  invFun ζ := (‖ζ‖ / ‖((ζ.im, -ζ.re) : ℝ × ℝ)‖) • ((ζ.im, -ζ.re) : ℝ × ℝ)
  left_inv z := by
    by_cases hz : ‖z‖ = 0
    · rw [norm_eq_zero.1 hz]
      simp [quarterTurn]
    have hq := norm_quarterTurn_ne_zero hz
    set a := ‖z‖ / ‖quarterTurn z‖ with ha
    have ha0 : 0 < a := div_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq))
    have e : (((a : ℂ) * quarterTurn z).im, -((a : ℂ) * quarterTurn z).re) = a • z := by
      ext <;> simp [quarterTurn]
    dsimp only
    rw [e, norm_mul, Complex.norm_real, norm_smul, smul_smul, Real.norm_of_nonneg ha0.le]
    have : a * ‖quarterTurn z‖ / (a * ‖z‖) * a = 1 := by
      rw [ha]
      field_simp
    rw [this, one_smul]
  right_inv ζ := by
    by_cases hζ : ζ = 0
    · simp [hζ, quarterTurn]
    set p : ℝ × ℝ := (ζ.im, -ζ.re) with hp
    have hqp : quarterTurn p = ζ := Complex.ext (neg_neg _) rfl
    have hp0 : ‖p‖ ≠ 0 := fun h => hζ (by
      rw [← hqp, norm_eq_zero.1 h]
      simp [quarterTurn]
      rfl)
    have hζ0 : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.2 hζ
    set a := ‖ζ‖ / ‖p‖ with ha
    have ha0 : 0 < a := div_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hζ0))
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0))
    have e : quarterTurn (a • p) = a * ζ := by
      rw [← hqp]
      exact Complex.ext (by simp [quarterTurn]) (by simp [quarterTurn])
    change ((‖a • p‖ / ‖quarterTurn (a • p)‖ : ℝ) : ℂ) * quarterTurn (a • p) = ζ
    rw [e, norm_mul, Complex.norm_real, norm_smul, Real.norm_of_nonneg ha0.le, ← mul_assoc,
      ← Complex.ofReal_mul]
    have : a * ‖p‖ / (a * ‖ζ‖) * a = 1 := by
      rw [ha]
      field_simp
    rw [this, Complex.ofReal_one, one_mul]
  continuous_toFun := continuous_of_norm_eq norm_mul_quarterTurn fun z hz => by
    have h := norm_quarterTurn_ne_zero hz
    have := continuous_quarterTurn
    fun_prop (disch := exact h)
  continuous_invFun := continuous_of_norm_eq (fun ζ => by
    by_cases hζ : ζ = 0
    · simp [hζ]
    rw [norm_smul, norm_div, norm_norm, norm_norm, div_mul_cancel₀]
    intro h
    have h' := Prod.ext_iff.1 (norm_eq_zero.1 h)
    exact hζ (Complex.ext (neg_eq_zero.1 h'.2) h'.1)) fun ζ hζ => by
    have h : ‖((ζ.im, -ζ.re) : ℝ × ℝ)‖ ≠ 0 := fun h => by
      have h' := Prod.ext_iff.1 (norm_eq_zero.1 h)
      exact hζ (by rw [show ζ = 0 from Complex.ext (neg_eq_zero.1 h'.2) h'.1, norm_zero])
    have hc : Continuous fun ζ : ℂ => ((ζ.im, -ζ.re) : ℝ × ℝ) :=
      Complex.continuous_im.prodMk Complex.continuous_re.neg
    exact (continuous_norm.continuousAt.div hc.norm.continuousAt h).smul hc.continuousAt

/-- For every `ε` between `0` and `1` some homeomorphism of the plane carries the squares about the
origin to discs of the same half width, and the segment of length `2 ε` in the middle of the
lower side of the unit square to the right half of the unit circle. -/
theorem exists_squareToDisc {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ f : ℝ × ℝ ≃ₜ ℂ,
    (∀ z, ‖f z‖ = ‖z‖) ∧ ∀ z, ‖z‖ = 1 →
      (0 < (f z).re ↔ z.2 = -1 ∧ |z.1| < ε) ∧ ((f z).re = 0 ↔ z.2 = -1 ∧ |z.1| = ε) := by
  set b := √(1 + ε ^ 2) with hb
  have hb2 : b ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hb0 : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hbε : ε < b := Real.lt_sqrt_of_sq_lt (by linarith)
  set t := b - ε with ht
  have ht0 : 0 < t := sub_pos.2 hbε
  have ht1 : t < 1 := sub_lt_iff_lt_add.2 ((Real.sqrt_lt' (by linarith)).2 (by
    rw [add_sq]
    linarith))
  have htb : 1 + t ^ 2 = 2 * b * t := by
    rw [ht]
    linear_combination -hb2
  have hta : |t| < 1 := by rwa [abs_of_pos ht0]
  refine ⟨squareToDisc.trans (circlePushHomeo t hta), fun z => ?_, fun z hz => ?_⟩
  · exact (norm_circlePush hta _).trans (norm_mul_quarterTurn z)
  have hq : 0 < ‖quarterTurn z‖ := lt_of_le_of_ne (norm_nonneg _)
    (Ne.symm (norm_quarterTurn_ne_zero (by rw [hz]; exact one_ne_zero)))
  have hq2 : ‖quarterTurn z‖ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [quarterTurn]
    ring
  obtain ⟨k, hk, e⟩ : ∃ k > 0, ((squareToDisc.trans (circlePushHomeo t hta)) z).re =
      k * (b * -z.2 - ‖quarterTurn z‖) := by
    have hu : ‖squareToDisc z‖ = 1 := (norm_mul_quarterTurn z).trans hz
    have hur : (squareToDisc z).re = -z.2 / ‖quarterTurn z‖ := by
      change (((‖z‖ / ‖quarterTurn z‖ : ℝ) : ℂ) * quarterTurn z).re = _
      rw [Complex.re_ofReal_mul, hz]
      simp only [quarterTurn]
      ring
    have hne := norm_sub_ne_zero hta (z := squareToDisc z) (by rw [hu]; exact one_ne_zero)
    rw [hu] at hne
    have hns : 0 < Complex.normSq ((1 : ℝ) - t * squareToDisc z) := Complex.normSq_pos.2 hne
    refine ⟨2 * t / (‖quarterTurn z‖ * Complex.normSq ((1 : ℝ) - t * squareToDisc z)),
      by positivity, ?_⟩
    change (circlePush t (squareToDisc z)).re = _
    have hu2 : (squareToDisc z).re * (squareToDisc z).re + (squareToDisc z).im *
        (squareToDisc z).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
    rw [circlePush, hu, Complex.re_ofReal_mul, one_mul, Complex.div_re]
    have h1 : (squareToDisc z - t * (1 : ℝ)).re * ((1 : ℝ) - t * squareToDisc z).re +
        (squareToDisc z - t * (1 : ℝ)).im * ((1 : ℝ) - t * squareToDisc z).im =
        2 * t * (b * (squareToDisc z).re - 1) := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, Complex.mul_im, zero_mul, sub_zero, mul_zero, add_zero,
        zero_sub, mul_one]
      linear_combination (squareToDisc z).re * htb - t * hu2
    rw [← add_div, h1, hur]
    field_simp
  rw [e]
  have hm : max |z.1| |z.2| = 1 := hz
  have h1 : |z.1| ≤ 1 := hm ▸ le_max_left _ _
  have h2 : |z.2| ≤ 1 := hm ▸ le_max_right _ _
  have h3 : |z.1| = 1 ∨ |z.2| = 1 := by
    rcases max_choice |z.1| |z.2| with h | h
    · exact Or.inl (h.symm.trans hm)
    · exact Or.inr (h.symm.trans hm)
  set q := ‖quarterTurn z‖
  rw [mul_pos_iff_of_pos_left hk, mul_eq_zero, or_iff_right hk.ne']
  rcases le_or_gt 0 z.2 with h0 | h0
  · have hneg : b * -z.2 - q < 0 := by linarith [mul_nonneg hb0.le h0]
    exact ⟨⟨fun h => absurd h hneg.not_gt, fun h => by linarith [h.1]⟩,
      ⟨fun h => absurd h hneg.ne, fun h => by linarith [h.1]⟩⟩
  have hs : 0 < b * -z.2 + q := add_pos (mul_pos hb0 (neg_pos.2 h0)) hq
  have hprod : (b * -z.2 - q) * (b * -z.2 + q) = (ε * |z.2| - |z.1|) * (ε * |z.2| + |z.1|) := by
    have e1 := sq_abs z.1
    have e2 := sq_abs z.2
    linear_combination z.2 ^ 2 * hb2 - hq2 + e1 - ε ^ 2 * e2
  rw [abs_of_neg h0] at hprod h2 h3
  have hs' : 0 < ε * -z.2 + |z.1| :=
    add_pos_of_pos_of_nonneg (mul_pos hε (neg_pos.2 h0)) (abs_nonneg _)
  have hz2 : |z.1| ≤ ε * -z.2 → z.2 = -1 := fun h => by
    rcases h3 with h3 | h3
    · linarith [mul_le_mul_of_nonneg_left h2 hε.le]
    · linarith
  constructor
  · rw [← mul_pos_iff_of_pos_right hs, hprod, mul_pos_iff_of_pos_right hs', sub_pos]
    exact ⟨fun h => ⟨hz2 h.le, by rwa [hz2 h.le, neg_neg, mul_one] at h⟩,
      fun h => by rw [h.1, neg_neg, mul_one]; exact h.2⟩
  · rw [← mul_eq_zero_iff_right hs.ne', hprod, mul_eq_zero_iff_right hs'.ne', sub_eq_zero]
    exact ⟨fun h => ⟨hz2 h.ge, by rw [hz2 h.ge, neg_neg, mul_one] at h; exact h.symm⟩,
      fun h => by rw [h.1, neg_neg, mul_one]; exact h.2.symm⟩

/-- The homeomorphism from the complex plane to the plane that straightens the left half of the
unit circle to the segment from `-1` to `1` of the first axis. -/
def straighten : ℂ ≃ₜ ℝ × ℝ where
  toFun ζ := (ζ.im, ζ.re + √(1 - ζ.im ^ 2))
  invFun p := ⟨p.2 - √(1 - p.1 ^ 2), p.1⟩
  left_inv ζ := Complex.ext (by simp) rfl
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have : (fun p : ℝ × ℝ => (⟨p.2 - √(1 - p.1 ^ 2), p.1⟩ : ℂ)) =
        fun p => ((p.2 - √(1 - p.1 ^ 2) : ℝ) : ℂ) + (p.1 : ℝ) * Complex.I := by
      funext p
      exact Complex.ext (by simp) (by simp)
    rw [this]
    fun_prop

/-- For every `ε` between `0` and `1` some homeomorphism of the plane carries the unit square to
the region over the segment from `-1` to `1` below twice the unit half circle; the segment of
length `2 ε` in the middle of the lower side becomes the upper boundary. -/
theorem exists_squareToGraph {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ f : ℝ × ℝ ≃ₜ ℝ × ℝ,
    (∀ z, |(f z).1| ≤ 1 ∧ (f z).2 = 0 ↔ ‖z‖ = 1 ∧ ¬ (z.2 = -1 ∧ |z.1| < ε)) ∧
    (∀ z, |(f z).1| < 1 ∧ (f z).2 = 2 * √(1 - (f z).1 ^ 2) ↔ z.2 = -1 ∧ |z.1| < ε) ∧
    (∀ z, |(f z).1| ≤ 1 ∧ 0 ≤ (f z).2 ∧ (f z).2 ≤ 2 * √(1 - (f z).1 ^ 2) ↔ ‖z‖ ≤ 1) ∧
    (∀ z, |(f z).1| = 1 ∧ (f z).2 = 0 ↔ z.2 = -1 ∧ |z.1| = ε) ∧
    ∀ η z, 0 < η → |(f z).1| < 1 → -η < (f z).2 → (f z).2 < 2 * √(1 - (f z).1 ^ 2) + η →
      ‖z‖ < 1 + η := by
  obtain ⟨f, hf, hg⟩ := exists_squareToDisc hε hε1
  have hn : ∀ z, (f z).im ^ 2 + (f z).re ^ 2 = ‖z‖ ^ 2 := fun z => by
    rw [← hf, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hs : ∀ x : ℝ, |x| ≤ 1 → √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := fun x hx =>
    Real.sq_sqrt (sub_nonneg.2 ((sq_le_one_iff_abs_le_one x).2 hx))
  have hs0 : ∀ x : ℝ, 0 ≤ √(1 - x ^ 2) := fun x => Real.sqrt_nonneg _
  have hone : ∀ z : ℝ × ℝ, ‖z‖ ^ 2 = 1 → ‖z‖ = 1 := fun z h =>
    (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 h
  have hgap : ∀ z : ℝ × ℝ, z.2 = -1 → |z.1| ≤ ε → ‖z‖ = 1 := fun z h1 h2 => by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, h1, abs_neg, abs_one]
    exact max_eq_right (by linarith)
  have him : ∀ z, ‖z‖ ≤ 1 → |(f z).im| ≤ 1 := fun z hz => by
    rw [← sq_le_one_iff_abs_le_one]
    have := hn z
    have := norm_nonneg z
    nlinarith [sq_nonneg (f z).re]
  refine ⟨f.trans straighten, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_, fun η z => ?_⟩
  · change |(f z).im| ≤ 1 ∧ (f z).re + √(1 - (f z).im ^ 2) = 0 ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := hs _ h1
      have h4 := hone z (by
        rw [← hn, ← eq_sub_iff_add_eq', ← h3, ← neg_eq_iff_add_eq_zero.2 h2]
        ring)
      refine ⟨h4, fun h => ?_⟩
      have h5 := ((hg z h4).1).2 h
      have h6 := hs0 (f z).im
      linarith
    · rintro ⟨h1, h2⟩
      have h3 := him z h1.le
      have h4 := hs _ h3
      have h5 : (f z).re ≤ 0 := le_of_not_gt fun h => h2 ((hg z h1).1.1 h)
      refine ⟨h3, ?_⟩
      have h6 := hn z
      rw [h1] at h6
      have h7 : (-(f z).re) ^ 2 = √(1 - (f z).im ^ 2) ^ 2 := by
        rw [h4]
        linarith
      rw [sq_eq_sq₀ (by linarith) (hs0 _)] at h7
      linarith
  · change |(f z).im| < 1 ∧ (f z).re + √(1 - (f z).im ^ 2) = 2 * √(1 - (f z).im ^ 2) ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := hs _ h1.le
      have h4 : (f z).re = √(1 - (f z).im ^ 2) := by linarith
      have h5 := hone z (by rw [← hn, h4, h3]; ring)
      refine (hg z h5).1.1 ?_
      rw [h4, Real.sqrt_pos, sub_pos, sq_lt_one_iff_abs_lt_one]
      exact h1
    · intro h
      have h1 := hgap z h.1 h.2.le
      have h2 := (hg z h1).1.2 h
      have h3 := him z h1.le
      have h4 := hs _ h3
      have h5 := hn z
      rw [h1] at h5
      have h6 : (f z).re ^ 2 = √(1 - (f z).im ^ 2) ^ 2 := by linarith
      rw [sq_eq_sq₀ h2.le (hs0 _)] at h6
      refine ⟨?_, by linarith⟩
      rw [← sq_lt_one_iff_abs_lt_one]
      nlinarith
  · change |(f z).im| ≤ 1 ∧ 0 ≤ (f z).re + √(1 - (f z).im ^ 2) ∧
      (f z).re + √(1 - (f z).im ^ 2) ≤ 2 * √(1 - (f z).im ^ 2) ↔ _
    have h0 : |(f z).re| ≤ √(1 - (f z).im ^ 2) ↔ 0 ≤ (f z).re + √(1 - (f z).im ^ 2) ∧
        (f z).re + √(1 - (f z).im ^ 2) ≤ 2 * √(1 - (f z).im ^ 2) := by
      rw [abs_le]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← h0]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := sq_le_sq' (by linarith [abs_nonneg (f z).re, hs0 (f z).im]) h2
      rw [sq_abs, hs _ h1] at h3
      rw [← sq_le_one_iff₀ (norm_nonneg z), ← hn]
      linarith
    · intro h
      have h1 := him z h
      refine ⟨h1, Real.abs_le_sqrt ?_⟩
      have h2 := hn z
      have h3 := (sq_le_one_iff₀ (norm_nonneg z)).2 h
      linarith
  · change |(f z).im| = 1 ∧ (f z).re + √(1 - (f z).im ^ 2) = 0 ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : √(1 - (f z).im ^ 2) = 0 := by
        rw [← sq_abs, h1, one_pow, sub_self, Real.sqrt_zero]
      rw [h3, add_zero] at h2
      have h4 := hone z (by rw [← hn, h2, ← sq_abs, h1]; ring)
      exact (hg z h4).2.1 h2
    · intro h
      have h1 := hgap z h.1 h.2.le
      have h2 := (hg z h1).2.2 h
      have h3 := hn z
      rw [h1, h2] at h3
      have h4 : (f z).im ^ 2 = 1 := by linarith
      rw [h2, h4, sub_self, Real.sqrt_zero, add_zero]
      rw [← sq_abs] at h4
      exact ⟨(pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 h4, rfl⟩
  · change 0 < η → |(f z).im| < 1 → -η < (f z).re + √(1 - (f z).im ^ 2) →
      (f z).re + √(1 - (f z).im ^ 2) < 2 * √(1 - (f z).im ^ 2) + η → _
    intro hη h1 h2 h3
    have h4 := hs _ h1.le
    have h5 := hs0 (f z).im
    have h6 := hn z
    have h7 : √(1 - (f z).im ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
    have h8 : |(f z).re| < √(1 - (f z).im ^ 2) + η := abs_lt.2 ⟨by linarith, by linarith⟩
    have h9 := abs_nonneg (f z).re
    have h10 : (f z).re ^ 2 < (√(1 - (f z).im ^ 2) + η) ^ 2 := by
      rw [← sq_abs]
      exact pow_lt_pow_left₀ h8 h9 two_ne_zero
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    nlinarith

end FurtherProofs.HaydenSundberg
