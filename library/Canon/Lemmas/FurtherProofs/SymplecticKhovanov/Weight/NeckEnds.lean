/-
Coordinates of the necks, and the ends of the segment.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckRange
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckedPoles

/-!
# Coordinates of the necks

The points of the strip near the points `0` and `1` of its edges have an angle and a depth on the
neck there.  A segment near the middle line may begin and end at given angles, deep inside the two
necks.

## Main definitions

* `SymplecticKhovanov.neckCoordinates b ρ β`: the angle and the depth.

## Main results

* `SymplecticKhovanov.neckPoint_neckCoordinates`: they are the coordinates of the neck.
* `SymplecticKhovanov.exists_neckEnds`: **the ends of the segment**.
-/

open Set Filter SeidelSmith
open scoped Topology

noncomputable section

namespace SymplecticKhovanov

/-- The coordinates of the point `β` of the strip on the neck at the point `0` or, for `b`, at the
point `1` of the edges, which begins at the radius `ρ`. -/
def neckCoordinates (b : Bool) (ρ : ℝ) (β : ℂ) : ℝ × ℝ :=
  (1 / 2 + (edgeCoordinate b β).arg / Real.pi, Real.log (ρ / ‖edgeCoordinate b β‖) / Real.pi)

variable {b : Bool} {ρ : ℝ} {β : ℂ}

/-- The point with these coordinates, seen from the point of the edges. -/
theorem smul_neckMap_neckCoordinates (hρ : 0 < ρ) (hβ : edgeCoordinate b β ≠ 0) :
    ρ • neckMap (neckCoordinates b ρ β) = Complex.equivRealProdCLM (edgeCoordinate b β) := by
  have h1 : ρ * Real.exp (-(Real.pi * (neckCoordinates b ρ β).2)) = ‖edgeCoordinate b β‖ := by
    rw [neckCoordinates, mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_neg,
      Real.exp_log (div_pos hρ (norm_pos_iff.2 hβ)), inv_div, mul_div_cancel₀ _ hρ.ne']
  have h2 : Real.pi * (neckCoordinates b ρ β).1 = (edgeCoordinate b β).arg + Real.pi / 2 := by
    rw [neckCoordinates, mul_add, mul_div_cancel₀ _ Real.pi_ne_zero]
    ring
  refine Prod.ext ?_ ?_
  · change ρ * (Real.exp _ * Real.sin _) = (edgeCoordinate b β).re
    rw [← mul_assoc, h1, h2, Real.sin_add_pi_div_two, Complex.norm_mul_cos_arg]
  · change ρ * -(Real.exp _ * Real.cos _) = (edgeCoordinate b β).im
    rw [← mul_neg, ← mul_assoc, h1, h2, Real.cos_add_pi_div_two, neg_neg,
      Complex.norm_mul_sin_arg]

/-- The point with these coordinates. -/
theorem neckPoint_neckCoordinates (hρ : 0 < ρ) (hβ : edgeCoordinate b β ≠ 0) :
    neckPoint b ρ (neckCoordinates b ρ β) = Complex.equivRealProdCLM β := by
  have h := smul_neckMap_neckCoordinates hρ hβ
  cases b
  · exact h
  · rw [neckPoint, if_pos rfl, h, edgeCoordinate, if_pos rfl, map_sub,
      show Complex.equivRealProdCLM 1 = (1, 0) from rfl, sub_sub_cancel]

/-- The coordinates are continuous off the edge. -/
theorem continuousAt_neckCoordinates (hρ : 0 < ρ) (hβ : 0 < (edgeCoordinate b β).re) :
    ContinuousAt (neckCoordinates b ρ) β := by
  have h1 := (contDiff_edgeCoordinate b).continuous.continuousAt (x := β)
  have h2 : ‖edgeCoordinate b β‖ ≠ 0 := (hβ.trans_le (Complex.re_le_norm _)).ne'
  exact (continuousAt_const.add (((Complex.continuousAt_arg (.inl hβ)).comp h1).div_const _)).prodMk
    (((continuousAt_const.div h1.norm h2).log (div_pos hρ (by positivity)).ne').div_const _)

/-- **The ends of the segment.**  Let one angle be a little larger than `1 / 2` and the other one a
little smaller.  At a small height the points with these angles are far inside the necks, and the
segment between them is near the middle line. -/
theorem exists_neckEnds {r T₀ : ℝ} {q : Bool → ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (h0 : q false ∈ Ioo (1 / 2 : ℝ) (14 / 25)) (h1 : q true ∈ Ioo (11 / 25 : ℝ) (1 / 2)) :
    ∃ (a τ : ℝ) (s : Bool → ℝ), 0 < a ∧ 0 < τ ∧ 0 < s false ∧ s false < 1 / 2 ∧ 1 / 2 < s true ∧
      s true < 1 ∧ (∀ x ∈ Icc (s false) (s true), (x + τ * Complex.I : ℂ) ∈ middleStrip) ∧
      ∀ b, (neckCoordinates b ρ (s b + τ * Complex.I)).1 = q b ∧
        ρ * Real.exp (-(Real.pi * ((neckCoordinates b ρ (s b + τ * Complex.I)).2 - T₀))) < r ∧
        a < ρ * Real.exp (-(Real.pi * ((neckCoordinates b ρ (s b + τ * Complex.I)).2 + T₀))) := by
  set α : Bool → ℝ := fun b => Real.pi * (q b - 1 / 2)
  have hα0 : 0 < α false := mul_pos Real.pi_pos (sub_pos.2 h0.1)
  have hα1 : α true < 0 := mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.2 h1.2)
  have hα : ∀ b, |α b| < 19 / 100 := by
    refine Bool.forall_bool.2 ⟨abs_lt.2 ⟨by linarith, ?_⟩, abs_lt.2 ⟨?_, by linarith⟩⟩
    · change Real.pi * (q false - 1 / 2) < _
      nlinarith [Real.pi_lt_d2, Real.pi_pos, h0.2]
    · change _ < Real.pi * (q true - 1 / 2)
      nlinarith [Real.pi_lt_d2, Real.pi_pos, h1.1]
  have hsin0 : 0 < Real.sin (α false) :=
    Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [(abs_lt.1 (hα false)).2, Real.pi_gt_three])
  have hsin1 : Real.sin (α true) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt hα1 (by linarith [(abs_lt.1 (hα true)).1, Real.pi_gt_three])
  have hsin : ∀ b, 0 < |Real.sin (α b)| :=
    Bool.forall_bool.2 ⟨abs_pos.2 hsin0.ne', abs_pos.2 hsin1.ne⟩
  have hcos : ∀ b, 5 * |Real.sin (α b)| < Real.cos (α b) := fun b => by
    have h2 := Real.one_sub_sq_div_two_le_cos (x := α b)
    have h3 := Real.abs_sin_le_abs (x := α b)
    nlinarith [hα b, abs_nonneg (α b), sq_abs (α b)]
  have hlim (c : ℝ) (k : ℝ) (hk : 0 < k) : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ * c < k :=
    ((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).mono_left nhdsWithin_le_nhds
      |>.eventually_lt_const hk
  obtain ⟨τ, h2, h3, hτ : 0 < τ⟩ := ((hlim 1 _ (by norm_num : (0 : ℝ) < 1 / 16)).and
    ((eventually_all.2 fun b : Bool => (hlim |Real.sin (α b)|⁻¹ _ one_half_pos).and
      (hlim (|Real.sin (α b)|⁻¹ * Real.exp (Real.pi * T₀)) r hr)).and self_mem_nhdsWithin)).exists
  simp only [mul_one] at h2
  set l : Bool → ℝ := fun b => τ * |Real.sin (α b)|⁻¹
  set s : Bool → ℝ := fun b => if b then 1 - l true * Real.cos (α true) else
    l false * Real.cos (α false)
  have hl : ∀ b, l b * |Real.sin (α b)| = τ := fun b => inv_mul_cancel_right₀ (hsin b).ne' τ
  have hl0 : ∀ b, 0 < l b := fun b => mul_pos hτ (inv_pos.2 (hsin b))
  have hlc : ∀ b, 5 * τ < l b * Real.cos (α b) := fun b => by
    rw [← hl b, mul_left_comm]
    exact mul_lt_mul_of_pos_left (hcos b) (hl0 b)
  have hlc' : ∀ b, l b * Real.cos (α b) < 1 / 2 := fun b =>
    (mul_le_of_le_one_right (hl0 b).le (Real.cos_le_one _)).trans_lt (h3 b).1
  have he : ∀ b, edgeCoordinate b (s b + τ * Complex.I) =
      l b * (Complex.cos (α b) + Complex.sin (α b) * Complex.I) := by
    refine Bool.forall_bool.2 ⟨?_, ?_⟩
    · have h4 : (l false * Real.sin (α false) : ℂ) = τ := by
        exact_mod_cast abs_of_pos hsin0 ▸ hl false
      simp only [edgeCoordinate, s, Bool.false_eq_true, if_false]
      push_cast at h4 ⊢
      linear_combination -Complex.I * h4
    · have h4 : (l true * -Real.sin (α true) : ℂ) = τ := by
        exact_mod_cast abs_of_neg hsin1 ▸ hl true
      simp only [edgeCoordinate, s, if_true]
      push_cast at h4 ⊢
      linear_combination Complex.I * h4
  have hc : ∀ b, neckCoordinates b ρ (s b + τ * Complex.I) =
      (q b, Real.log (ρ / l b) / Real.pi) := fun b => by
    rw [neckCoordinates, he, Complex.arg_mul_cos_add_sin_mul_I (hl0 b)
      ⟨by linarith [(abs_lt.1 (hα b)).1, Real.pi_gt_three],
        by linarith [(abs_lt.1 (hα b)).2, Real.pi_gt_three]⟩, norm_mul,
      Complex.norm_cos_add_sin_mul_I, mul_one, Complex.norm_of_nonneg (hl0 b).le,
      mul_div_cancel_left₀ _ Real.pi_ne_zero, add_sub_cancel]
  have hexp : ∀ b T, ρ * Real.exp (-(Real.pi * (Real.log (ρ / l b) / Real.pi + T))) =
      l b * Real.exp (-(Real.pi * T)) := fun b T => by
    rw [mul_add, mul_div_cancel₀ _ Real.pi_ne_zero, neg_add, Real.exp_add,
      Real.exp_neg (Real.log _), Real.exp_log (div_pos hρ (hl0 b)), inv_div, ← mul_assoc,
      mul_div_cancel₀ _ hρ.ne']
  have h4 : s false = l false * Real.cos (α false) := rfl
  have h5 : s true = 1 - l true * Real.cos (α true) := rfl
  refine ⟨τ * Real.exp (-(Real.pi * T₀)), τ, s, by positivity, hτ, by linarith [hlc false],
    by linarith [hlc' false], by linarith [hlc' true], by linarith [hlc true], fun x hx => ?_,
    fun b => ?_⟩
  · have h6 : |(x + τ * Complex.I : ℂ).im| = τ := by simp [abs_of_pos hτ]
    have h7 : ∀ b, l b * Real.cos (α b) ≤ (edgeCoordinate b (x + τ * Complex.I)).re := by
      refine Bool.forall_bool.2 ⟨?_, ?_⟩
      · simpa [edgeCoordinate] using h4 ▸ hx.1
      · simpa [edgeCoordinate] using le_sub_comm.1 (h5 ▸ hx.2)
    exact ⟨h6.trans_lt h2,
      fun b => h6.symm ▸ (hlc b).trans_le ((h7 b).trans (Complex.re_le_norm _))⟩
  · rw [hc b, sub_eq_add_neg, hexp, hexp]
    refine ⟨rfl, by simpa [l, mul_assoc] using (h3 b).2,
      mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)⟩
    linarith [hlc b, mul_le_of_le_one_right (hl0 b).le (Real.cos_le_one (α b))]

end SymplecticKhovanov
