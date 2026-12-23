/-
A plane curve from a band to a strand beside it.
-/
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A curve from a band to a strand

A link that runs straight through a box is given by its section, a set of vertical segments of the
plane.  Here is a plane curve that begins in the segment over `a`, leaves it, and runs through the
segment over `b`.

## Main definitions

* `FurtherNotions.KirbySlide.IsReach J r d w γ`: the curve `γ` begins in the segment over `d`, leaves
  it, and stays in the rectangle `J × (-r, r)`.
* `FurtherNotions.KirbySlide.Reaches D ε b τ γ`: it meets the segment over `b`.

## Main results

* `FurtherNotions.KirbySlide.exists_reach`: the curve.
-/

open Set Function Real
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbySlide

/-- A bounded increasing function that takes the values `-ε` at `7 / 2` and `ε` at `9 / 2`, with its
inverse. -/
theorem exists_boundedRise {ε r : ℝ} (hε : 0 < ε) (hr : ε < r) :
    ∃ g τ : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ (∀ t, |g t| < r) ∧ g (7 / 2) = -ε ∧
      g (9 / 2) = ε ∧ ∀ y, |y| < r → ContinuousAt τ y ∧ g (τ y) = y := by
  have hr0 := hε.trans hr
  set θ := π * ε / (2 * r) with hθ
  have h0 : 0 < θ := by positivity
  have h1 : θ < π / 2 := by
    rw [hθ, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [pi_pos]
  have h2 := tan_pos_of_pos_of_lt_pi_div_two h0 h1
  have hd : ∀ t, HasDerivAt (fun t => 2 * r / π * arctan (2 * tan θ * (t - 4)))
      (2 * r / π * (1 / (1 + (2 * tan θ * (t - 4)) ^ 2) * (2 * tan θ * 1))) t := fun t =>
    ((((hasDerivAt_id t).sub_const 4).const_mul (2 * tan θ)).arctan).const_mul _
  refine ⟨fun t => 2 * r / π * arctan (2 * tan θ * (t - 4)),
    fun y => 4 + tan (π * y / (2 * r)) / (2 * tan θ), ?_, fun t => ?_, fun t => ?_, ?_, ?_,
    fun y hy => ?_⟩
  · exact contDiff_const.mul
      (contDiff_arctan.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  · rw [(hd t).deriv]
    positivity
  · rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_iff₀ pi_pos]
    have : |arctan (2 * tan θ * (t - 4))| < π / 2 :=
      abs_lt.2 ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩
    nlinarith
  · show 2 * r / π * arctan (2 * tan θ * (7 / 2 - 4)) = -ε
    rw [show 2 * tan θ * (7 / 2 - 4) = -tan θ by ring, arctan_neg,
      arctan_tan (by linarith [pi_pos]) h1, hθ]
    field_simp
  · show 2 * r / π * arctan (2 * tan θ * (9 / 2 - 4)) = ε
    rw [show 2 * tan θ * (9 / 2 - 4) = tan θ by ring, arctan_tan (by linarith [pi_pos]) h1, hθ]
    field_simp
  · have h3 : |π * y / (2 * r)| < π / 2 := by
      rw [abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos (show 0 < 2 * r by linarith),
        div_lt_div_iff₀ (by linarith) two_pos]
      nlinarith [pi_pos]
    obtain ⟨h4, h5⟩ := abs_lt.1 h3
    constructor
    · refine continuousAt_const.add (ContinuousAt.div_const ?_ _)
      exact (continuousAt_tan.2 (cos_pos_of_mem_Ioo ⟨h4, h5⟩).ne').comp
        (f := fun y => π * y / (2 * r)) ((continuousAt_const.mul continuousAt_id).div_const _)
    · show 2 * r / π * arctan (2 * tan θ * (4 + tan (π * y / (2 * r)) / (2 * tan θ) - 4)) = y
      rw [add_sub_cancel_left, mul_div_cancel₀ _ (by positivity), arctan_tan h4 h5]
      field_simp

/-- The regular plane curve `γ` runs straight up the line `x = d` until the parameter `2`, at first
within the middle half of the segment `|y| ≤ w`, then leaves this line, and stays in the rectangle
`J × (-r, r)`. -/
structure IsReach (J : Set ℝ) (r d w : ℝ) (γ : ℝ → ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ γ
  deriv_ne_zero : ∀ t, deriv γ t ≠ 0
  injective : Injective γ
  eq : ∀ t ≤ 2, γ t = (d, w / 4 * t)
  ne : ∀ t, 2 < t → (γ t).1 ≠ d
  mem : ∀ t, -2 < t → γ t ∈ J ×ˢ Ioo (-r) r

/-- The rectangle in which the curve stays may be made wider. -/
theorem IsReach.mono {J J' : Set ℝ} {r d w : ℝ} {γ : ℝ → ℝ × ℝ} (h : IsReach J r d w γ)
    (hJ : J ⊆ J') : IsReach J' r d w γ :=
  { h with mem := fun t ht => ⟨hJ (h.mem t ht).1, (h.mem t ht).2⟩ }

/-- Among the segments `|y| ≤ ε` over the places `D` the curve `γ` meets the one over `b` only,
between the parameters `7 / 2` and `9 / 2`, and `τ y` is the parameter of the point `(b, y)`. -/
structure Reaches (D : Finset ℝ) (ε b : ℝ) (τ : ℝ → ℝ) (γ : ℝ → ℝ × ℝ) : Prop where
  mem : b ∈ D
  eq_of_mem : ∀ t, -2 < t → (γ t).1 ∈ D → (γ t).1 = b
  mem_Icc_iff : ∀ t, (γ t).1 = b ∧ |(γ t).2| ≤ ε ↔ t ∈ Icc (7 / 2) (9 / 2)
  continuousAt : ∀ y, |y| ≤ ε → ContinuousAt τ y
  eq : ∀ y, |y| ≤ ε → γ (τ y) = (b, y)

/-- **A curve from a band to a strand**, if no other strand lies between them. -/
theorem exists_reach {D : Finset ℝ} {a b w ε r : ℝ} (hb : b ∈ D) (hab : a ≠ b)
    (hD : ∀ x ∈ D, x ∈ uIcc a b → x = b) (hw : 0 < w) (hwr : w < r) (hε : 0 < ε) (hr : ε < r) :
    ∃ (γ : ℝ → ℝ × ℝ) (τ : ℝ → ℝ), IsReach (uIcc a b) r a w γ ∧ Reaches D ε b τ γ := by
  obtain ⟨v, hv, hvr, rfl⟩ : ∃ v, 0 < v ∧ 4 * v < r ∧ 4 * v = w :=
    ⟨w / 4, by positivity, by linarith, by ring⟩
  obtain ⟨g, τ, hg, hg', hgr, h7, h9, hτ⟩ := exists_boundedRise hε hr
  have hmono : StrictMono g := strictMono_of_deriv_pos hg'
  have hba := sub_ne_zero.2 hab.symm
  have hsd : ∀ t, HasDerivAt smoothTransition (deriv smoothTransition t) t := fun t =>
    (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t |>.hasDerivAt
  let x : ℝ → ℝ := fun t => a + (b - a) * smoothTransition (t - 2)
  let y : ℝ → ℝ := fun t => v * t + smoothTransition (2 * t - 9 / 2) * (g t - v * t)
  have hx : ContDiff ℝ ∞ x := contDiff_const.add
    (contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hy : ContDiff ℝ ∞ y := (contDiff_const.mul contDiff_id).add
    ((smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (hg.sub (contDiff_const.mul contDiff_id)))
  have hxa : ∀ t, x t = a ↔ t ≤ 2 := fun t => by
    simp [x, hba]
  have hxb : ∀ t, x t = b ↔ 3 ≤ t := fun t => by
    rw [← sub_eq_zero, show x t - b = (b - a) * (smoothTransition (t - 2) - 1) by ring,
      mul_eq_zero_iff_left hba, sub_eq_zero, smoothTransition.eq_one_iff_one_le]
    constructor <;> intro h <;> linarith
  have hy1 : ∀ t ≤ 9 / 4, y t = v * t := fun t ht => by
    simp [y, smoothTransition.zero_of_nonpos (show 2 * t - 9 / 2 ≤ 0 by linarith)]
  have hy2 : ∀ t, 11 / 4 ≤ t → y t = g t := fun t ht => by
    simp [y, smoothTransition.one_of_one_le (show 1 ≤ 2 * t - 9 / 2 by linarith)]
  have hd : ∀ t, deriv (fun t => (x t, y t)) t = (deriv x t, deriv y t) := fun t =>
    ((hx.differentiable (by simp) t).hasDerivAt.prodMk
      (hy.differentiable (by simp) t).hasDerivAt).deriv
  suffices key : IsReach (uIcc a b) r a (4 * v) fun t => (x t, y t) by
    refine ⟨fun t => (x t, y t), τ, key, hb, fun t ht h => hD _ h (key.mem t ht).1, fun t => ?_,
      fun u hu => (hτ u (hu.trans_lt hr)).1, fun u hu => ?_⟩
    · simp only [hxb]
      constructor
      · rintro ⟨h1, h2⟩
        rw [hy2 t (by linarith), abs_le, ← h7, ← h9, hmono.le_iff_le, hmono.le_iff_le] at h2
        exact h2
      · rintro ⟨h1, h2⟩
        refine ⟨by linarith, ?_⟩
        rw [hy2 t (by linarith), abs_le, ← h7, ← h9, hmono.le_iff_le, hmono.le_iff_le]
        exact ⟨h1, h2⟩
    · have h1 := (hτ u (hu.trans_lt hr)).2
      have h2 : 7 / 2 ≤ τ u := hmono.le_iff_le.1 (by rw [h7, h1]; exact (abs_le.1 hu).1)
      exact Prod.ext ((hxb _).2 (by linarith)) ((hy2 _ (by linarith)).trans h1)
  refine ⟨hx.prodMk hy, fun t ht => ?_, fun t t' h => ?_, fun t ht => ?_,
    fun t ht h => ht.not_ge ((hxa t).1 h), fun t ht => ⟨?_, ?_⟩⟩
  · rw [hd, Prod.mk_eq_zero] at ht
    obtain h2 | h2 := lt_or_ge t (9 / 4)
    · have : deriv y t = v := by
        rw [(Filter.eventuallyEq_of_mem (Iio_mem_nhds h2) fun s hs => hy1 s (le_of_lt hs)).deriv_eq]
        simp
      exact hv.ne' (this.symm.trans ht.2)
    obtain h3 | h3 := lt_or_ge t 3
    · have : deriv x t = (b - a) * (deriv smoothTransition (t - 2) * 1) :=
        (((HasDerivAt.comp t (hsd (t - 2)) ((hasDerivAt_id t).sub_const 2)).const_mul
          (b - a)).const_add a).deriv
      rw [ht.1, mul_one] at this
      exact mul_ne_zero hba (deriv_smoothTransition_pos (by linarith) (by linarith)).ne' this.symm
    · have : deriv y t = deriv g t :=
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds (show (11 / 4 : ℝ) < t by linarith)) fun s hs =>
          hy2 s (le_of_lt hs)).deriv_eq
      exact (hg' t).ne' (this.symm.trans ht.2)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h3 : smoothTransition (t - 2) = smoothTransition (t' - 2) :=
      mul_left_cancel₀ hba (add_left_cancel h1)
    obtain h4 | h4 := le_or_gt t 2
    · have h5 : t' ≤ 2 := (hxa t').1 (h1 ▸ (hxa t).2 h4)
      rw [hy1 t (by linarith), hy1 t' (by linarith)] at h2
      exact mul_left_cancel₀ hv.ne' h2
    obtain h5 | h5 := le_or_gt 3 t
    · have h6 : 3 ≤ t' := (hxb t').1 (h1 ▸ (hxb t).2 h5)
      rw [hy2 t (by linarith), hy2 t' (by linarith)] at h2
      exact hmono.injective h2
    · have h6 : 2 < t' := not_le.1 fun h => h4.not_ge ((hxa t).1 (h1.trans ((hxa t').2 h)))
      have h7 : t' < 3 := not_le.1 fun h => h5.not_ge ((hxb t).1 (h1.trans ((hxb t').2 h)))
      obtain h8 | h8 | h8 := lt_trichotomy t t'
      · exact absurd h3 (smoothTransition_lt_of_lt (by linarith) (by linarith) (by linarith)).ne
      · exact h8
      · exact absurd h3 (smoothTransition_lt_of_lt (by linarith) (by linarith) (by linarith)).ne'
  · exact Prod.ext ((hxa t).2 ht) ((hy1 t (by linarith)).trans (by ring))
  · have h1 := smoothTransition.nonneg (t - 2)
    have h2 := smoothTransition.le_one (t - 2)
    rw [← segment_eq_uIcc]
    exact ⟨1 - smoothTransition (t - 2), smoothTransition (t - 2), by linarith, h1, by ring, by
      simp only [smul_eq_mul, x]
      ring⟩
  · show y t ∈ Ioo (-r) r
    obtain h1 | h1 := le_or_gt (11 / 4) t
    · exact hy2 t h1 ▸ abs_lt.1 (hgr t)
    · have h2 := smoothTransition.nonneg (2 * t - 9 / 2)
      have h3 := smoothTransition.le_one (2 * t - 9 / 2)
      have h4 : v * t ∈ Ioo (-r) r := ⟨by nlinarith, by nlinarith⟩
      have h5 := (convex_Ioo (-r) r) h4 (abs_lt.1 (hgr t)) (sub_nonneg.2 h3) h2 (by ring)
      convert h5 using 1
      simp only [smul_eq_mul, y]
      ring

end FurtherNotions.KirbySlide

end
