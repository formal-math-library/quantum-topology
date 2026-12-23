/-
Polar coordinates at the special points of the flat structures of the proofs.
-/
import Canon.Lemmas.Links2.HalfTranslation.PolarChart
import Canon.Lemmas.Surface.FlatCover.Star

/-!
# Polar coordinates of flat covers

The star of a special point consists of quarter discs. Together they are one map of a left half
plane, with the logarithm of the distance as real and the angle as imaginary part.

## Main results

* `Published2.Links.FlatCover.polar`: the point with given polar coordinates.
* `Published2.Links.FlatCover.isPolar`: these are polar coordinates for the natural charts.
* `Published2.Links.FlatCover.polar_eq_iff`: when two of them belong to the same point.
-/

open Complex Filter Set Topology
open Published2.Links.HalfTranslation
open scoped Real

namespace Published2.Links.FlatCover

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] (D : Surface.FlatCover G X)

/-- The point of the star of `q` at distance `exp (re ζ)` and angle `im ζ`. -/
noncomputable def polar (q : D.Special) (ζ : ℂ) : X :=
  D.quarter q ⌊ζ.im / (π / 2)⌋ (exp (ζ - ⌊ζ.im / (π / 2)⌋ * (π / 2) * I))

variable {D} {q q' : D.Special}

/-- The angle within its quarter. -/
theorem im_sub_mem_Ico (ζ : ℂ) :
    (ζ - ⌊ζ.im / (π / 2)⌋ * (π / 2) * I).im ∈ Ico 0 (π / 2) := by
  have hπ : (0 : ℝ) < π / 2 := by positivity
  have h1 := (le_div_iff₀ hπ).1 (Int.floor_le (ζ.im / (π / 2)))
  have h2 := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one (ζ.im / (π / 2)))
  have h : (ζ - ⌊ζ.im / (π / 2)⌋ * (π / 2) * I).im = ζ.im - ⌊ζ.im / (π / 2)⌋ * (π / 2) := by
    simp
  rw [h]
  constructor <;> linarith

/-- The coordinate within the quarter. -/
theorem exp_mem_quarterDisc {ζ : ℂ} {r : ℝ} (hr : 0 < r) (hζ : ζ.re < Real.log r)
    (h : ζ.im ∈ Ico 0 (π / 2)) : exp ζ ∈ Surface.quarterDisc r ∧ 0 < (exp ζ).re := by
  have hre : 0 < (exp ζ).re := by
    rw [exp_re]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1, Real.pi_pos], h.2⟩)
  refine ⟨⟨hre.le, ?_, exp_ne_zero _, ?_⟩, hre⟩
  · rw [exp_im]
    exact mul_nonneg (Real.exp_pos _).le
      (Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2, Real.pi_pos]))
  · rw [norm_exp]
    exact (Real.lt_log_iff_exp_lt hr).1 hζ

/-- In polar coordinates the full angle at a special point is its number of quarters. -/
theorem polar_eq_iff {ζ ζ' : ℂ} (hζ : ζ.re < Real.log D.radius) (hζ' : ζ'.re < Real.log D.radius) :
    polar D q ζ = polar D q' ζ' ↔
      q = q' ∧ ∃ m : ℤ, ζ' = ζ + m * (D.period q * (π / 2) * I) := by
  have hmem : ∀ ζ : ℂ, ζ.re < Real.log D.radius →
      exp (ζ - ⌊ζ.im / (π / 2)⌋ * (π / 2) * I) ∈ Surface.quarterDisc D.radius ∧
        0 < (exp (ζ - ⌊ζ.im / (π / 2)⌋ * (π / 2) * I)).re := fun ζ hζ =>
    exp_mem_quarterDisc D.radius_pos (by simpa using hζ) (im_sub_mem_Ico ζ)
  constructor
  · intro h
    obtain ⟨rfl, hz, m, hm⟩ := D.quarter_injective q q' _ _ _ _ (hmem ζ hζ).1 (hmem ζ' hζ').1
      (hmem ζ hζ).2 (hmem ζ' hζ').2 h
    refine ⟨rfl, m, ?_⟩
    have h1 := congrArg log hz
    have hlog : ∀ ζ : ℂ, log (exp (ζ - ⌊ζ.im / (π / 2)⌋ * (π / 2) * I)) =
        ζ - ⌊ζ.im / (π / 2)⌋ * (π / 2) * I := fun ζ => by
      have := im_sub_mem_Ico ζ
      exact log_exp (by linarith [this.1, Real.pi_pos]) (by linarith [this.2, Real.pi_pos])
    rw [hlog, hlog] at h1
    have hm' := congrArg (fun n : ℤ => (n : ℂ)) hm
    push_cast at hm'
    linear_combination -h1 + (π / 2 * I) * hm'
  · rintro ⟨rfl, m, rfl⟩
    have hfloor : ⌊(ζ + m * (D.period q * (π / 2) * I)).im / (π / 2)⌋ =
        ⌊ζ.im / (π / 2)⌋ + m * D.period q := by
      rw [← Int.floor_add_intCast]
      congr 1
      have : (ζ + m * (D.period q * (π / 2) * I)).im = ζ.im + m * D.period q * (π / 2) := by
        simp [mul_assoc]
      rw [this]
      push_cast
      field_simp
    rw [polar, polar, hfloor, Surface.FlatCover.quarter_eq_of_dvd q (k := ⌊ζ.im / (π / 2)⌋)
      (k' := ⌊ζ.im / (π / 2)⌋ + m * D.period q) ⟨m, by ring⟩]
    congr 2
    push_cast
    ring

/-- A point of a quarter in polar coordinates. -/
theorem quarter_eq_polar (q : D.Special) (k : ℤ) {z : ℂ} (hz : z ∈ Surface.quarterDisc D.radius) :
    D.quarter q k z = polar D q (log z + k * (π / 2) * I) := by
  have hπ : (0 : ℝ) < π / 2 := by positivity
  have key : ∀ (k : ℤ) {z : ℂ}, 0 < z.re → 0 ≤ z.im →
      D.quarter q k z = polar D q (log z + k * (π / 2) * I) := fun k z hre him => by
    have hf : ⌊(log z + k * (π / 2) * I).im / (π / 2)⌋ = k := by
      have h1 : (log z + k * (π / 2) * I).im = arg z + k * (π / 2) := by simp [log_im]
      rw [h1, Int.floor_eq_iff, le_div_iff₀ hπ, div_lt_iff₀ hπ]
      have h2 := arg_nonneg_iff.2 him
      have h3 := (arg_lt_pi_div_two_iff).2 (Or.inl hre)
      constructor <;> linarith
    rw [polar, hf, add_sub_cancel_right, exp_log fun h => by simp [h] at hre]
  rcases hz.1.eq_or_lt with h | h
  · have e : z = (z.im : ℂ) * I := Complex.ext (by simp [← h]) (by simp)
    have him : 0 < z.im := hz.2.1.lt_of_ne fun h' => hz.2.2.1 (Complex.ext h.symm h'.symm)
    have hlt : z.im < D.radius := (le_abs_self _).trans_lt ((abs_im_le_norm z).trans_lt hz.2.2.2)
    conv_lhs => rw [e, D.quarter_glue q k z.im him hlt]
    have hlog : log z = log (z.im : ℂ) + π / 2 * I := by
      conv_lhs => rw [e, log_ofReal_mul him I_ne_zero, log_I, ofReal_log him.le]
    rw [key (k + 1) (by simpa using him) (by simp), hlog]
    congr 1
    push_cast
    ring
  · exact key k h hz.2.1

/-- A point of a half disc in polar coordinates. -/
theorem halfMap_eq_polar (q : D.Special) (j : ℤ) {w : ℂ} (hw : w ∈ Surface.halfDisc D.radius) :
    D.halfMap q j w = polar D q (log w + j * π * I) := by
  rcases le_total 0 w.re with h | h
  · rw [Surface.FlatCover.halfMap, if_pos h, quarter_eq_polar q _ ⟨h, hw.1, hw.2.1, hw.2.2⟩]
    congr 1
    push_cast
    ring
  · have hI : log (w / I) = log w - π / 2 * I := by
      have him : (log w - π / 2 * I).im = arg w - π / 2 := by simp [log_im]
      have h0 := arg_nonneg_iff.2 hw.1
      rw [show w / I = exp (log w - π / 2 * I) by
        rw [exp_sub, exp_log hw.2.1, exp_pi_div_two_mul_I], log_exp]
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos, arg_le_pi w]
    rw [D.halfMap_of_re_nonpos hw h, quarter_eq_polar q _ ⟨by simpa [div_I] using hw.1,
      by simpa [div_I] using h, div_ne_zero hw.2.1 I_ne_zero, by simpa using hw.2.2⟩, hI]
    congr 1
    push_cast
    ring

/-- Exchanging the two foliations shifts the angle by a quarter turn. -/
theorem polar_rotate (q : D.Special) (ζ : ℂ) :
    polar D.rotate q (ζ + π / 2 * I) = polar D q ζ := by
  have hf : ⌊(ζ + π / 2 * I).im / (π / 2)⌋ = ⌊ζ.im / (π / 2)⌋ + 1 := by
    rw [← Int.floor_add_one]
    congr 1
    have : (ζ + π / 2 * I).im = ζ.im + π / 2 := by simp
    rw [this]
    field_simp
  show D.quarter q (⌊(ζ + π / 2 * I).im / (π / 2)⌋ - 1) _ = _
  rw [hf, add_sub_cancel_right, polar]
  congr 2
  push_cast
  ring

/-- Off the horizontal directions these are polar coordinates. -/
theorem exists_chart_polar (D : Surface.FlatCover G X) (q : D.Special) {ζ : ℂ}
    (hζ : ζ.re < Real.log D.radius) {j : ℤ} (hj : ζ.im ∈ Ioo (j * π) ((j + 1) * π)) :
    ∃ e ∈ D.charts, ∃ (σ : ℤˣ) (b : ℂ), ∀ᶠ ζ' in 𝓝 ζ,
      polar D q ζ' ∈ e.source ∧ e (polar D q ζ') = ((σ : ℤ) : ℂ) * exp ζ' + b := by
  obtain ⟨ε, hε⟩ := Surface.FlatCover.exists_sign_zpow_two_mul j
  have hexp : ∀ ζ : ℂ, exp (ζ - j * π * I) = ((ε : ℤ) : ℂ) * exp ζ := fun ζ => by
    rw [exp_sub, show (j * π * I : ℂ) = ((2 * j : ℤ) : ℂ) * (π / 2 * I) by push_cast; ring,
      exp_int_mul, exp_pi_div_two_mul_I, hε]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [div_neg]
  have hnear : ∀ᶠ ζ' in 𝓝 ζ, exp (ζ' - j * π * I) ∈ Surface.halfDisc D.radius ∧
      D.halfMap q j (exp (ζ' - j * π * I)) = polar D q ζ' := by
    filter_upwards [(isOpen_Iio.preimage continuous_re).mem_nhds hζ,
      (isOpen_Ioo.preimage continuous_im).mem_nhds hj] with ζ' h1 h2
    have him : (ζ' - j * π * I).im = ζ'.im - j * π := by simp
    have h3 : exp (ζ' - j * π * I) ∈ Surface.halfDisc D.radius := by
      refine ⟨?_, exp_ne_zero _, ?_⟩
      · rw [exp_im, him]
        exact mul_nonneg (Real.exp_pos _).le
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [h2.1]) (by linarith [h2.2]))
      · rw [norm_exp]
        exact (Real.lt_log_iff_exp_lt D.radius_pos).1 (by simpa using h1)
    refine ⟨h3, ?_⟩
    rw [halfMap_eq_polar q j h3, log_exp (by linarith [h2.1, Real.pi_pos]) (by linarith [h2.2]),
      sub_add_cancel]
  obtain ⟨e, he, σ, b, -, hev⟩ := D.isNatural_halfMap q j _ hnear.self_of_nhds.1
  have hc : Continuous fun ζ' : ℂ => exp (ζ' - j * π * I) := by fun_prop
  refine ⟨e, he, σ * ε, b, ?_⟩
  filter_upwards [hnear, (tendsto_nhdsWithin_iff.2 ⟨hc.tendsto ζ,
    hnear.mono fun _ h => h.1⟩).eventually hev] with ζ' h1 h2
  rw [h1.2] at h2
  refine ⟨h2.1, ?_⟩
  rw [h2.2, hexp]
  push_cast
  ring

/-- **Polar coordinates.** These are polar coordinates for the natural charts. -/
theorem isPolar (D : Surface.FlatCover G X) (q : D.Special) :
    IsPolar D.charts (Real.log D.radius) (polar D q) := fun ζ hζ => by
  have hfloor : ∀ x : ℝ, ⌊x / π⌋ * π ≤ x ∧ x < (⌊x / π⌋ + 1) * π := fun x =>
    ⟨(le_div_iff₀ Real.pi_pos).1 (Int.floor_le _),
      (div_lt_iff₀ Real.pi_pos).1 (Int.lt_floor_add_one _)⟩
  rcases (hfloor ζ.im).1.lt_or_eq with h | h
  · exact exists_chart_polar D q hζ ⟨h, (hfloor ζ.im).2⟩
  -- a horizontal direction is vertical for the exchanged foliations
  obtain ⟨_, ⟨e, he, rfl⟩, σ, b, hev⟩ := exists_chart_polar D.rotate q (ζ := ζ + π / 2 * I)
    (show (ζ + π / 2 * I).re < Real.log D.radius by simpa using hζ) (j := ⌊ζ.im / π⌋) (by
      have : (ζ + π / 2 * I).im = ζ.im + π / 2 := by simp
      rw [this]
      constructor <;> linarith [Real.pi_pos])
  have hc : Continuous fun ζ' : ℂ => ζ' + π / 2 * I := by fun_prop
  refine ⟨e, he, σ, -I * b, ?_⟩
  filter_upwards [(hc.tendsto ζ).eventually hev] with ζ' h'
  rw [polar_rotate, Surface.FlatCover.turnChart_source, Surface.FlatCover.turnChart_apply,
    exp_add, exp_pi_div_two_mul_I] at h'
  refine ⟨h'.1, ?_⟩
  linear_combination (-I) * h'.2 + (e (polar D q ζ') - ((σ : ℤ) : ℂ) * exp ζ') * I_mul_I

end Published2.Links.FlatCover
