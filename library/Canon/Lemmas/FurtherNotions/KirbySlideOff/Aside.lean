/-
The strips over the last standing 1-handle are moved aside.
-/
import Canon.Lemmas.FurtherNotions.KirbySlideOff.LastHandle
import Canon.Lemmas.FurtherNotions.KirbySlideOff.Squeeze

/-!
# Strips moved aside

After the slide of a foot the strips over the feet of the last standing 1-handle are spread evenly.
They are moved to the places that these strips had before the slide.

## Main definitions

* `FurtherNotions.KirbySlideOff.asidePlaces`: these places.

## Main results

* `FurtherNotions.KirbySlideOff.exists_aside`: the strips are moved.
-/

open Set Function Manifold Metric Skein TangleB
open scoped Manifold ContDiff
open FurtherNotions.RelativeHandlebody

noncomputable section

namespace FurtherNotions.KirbySlideOff

variable {s t M n m v : ℕ} {h ε : ℝ}

/-- The coordinates of a point over the feet are unique. -/
theorem eq_of_legPoint_eq {b b' : Bool} {x x' : ℝ × ℝ} {z z' : ℝ} (hx : |x.1| < 1 / 4)
    (hx' : |x'.1| < 1 / 4) (hz : 0 < z)
    (h : legPoint v (1 / 2) b x z = legPoint v (1 / 2) b' x' z') : b = b' ∧ x = x' ∧ z = z' := by
  have h2 := congrArg (fun p : Space => p 2) h
  have h1 := congrArg (fun p : Space => p 1) h
  have h0 := congrArg (fun p : Space => p 0) h
  simp only [legPoint_apply_two, legPoint_apply_one] at h2 h1
  obtain rfl : z = z' := by linarith
  have hs := (spread_pos hz).ne'
  obtain rfl : b' = b := eq_of_legPoint hx hz (abs_foot_mul_lt b' hx' hz)
    (h0.trans legPoint_apply_zero)
  simp only [legPoint_apply_zero, add_right_inj] at h0
  have h3 : (if b' then -1 else 1 : ℝ) ≠ 0 := by cases b' <;> simp
  exact ⟨rfl, Prod.ext (mul_right_cancel₀ hs (mul_left_cancel₀ h3 h0)) (mul_right_cancel₀ hs h1),
    rfl⟩

/-- A point above the foot `b` lies in the strips given by `Q` exactly when its second coordinate is
at most `ε` in absolute value and its place and height lie in `Q b`. -/
theorem legPoint_mem_strips_iff {Q : Bool → Set (ℝ × ℝ)} (hQ : ∀ b, ∀ y ∈ Q b, |y.1| < 1 / 4)
    {b : Bool} {x : ℝ × ℝ} {z : ℝ} (hx : |x.1| < 1 / 4) (hz : z ∈ Ioo (0 : ℝ) (13 / 2)) :
    legPoint v (1 / 2) b x z ∈ strips v ε Q ↔ |x.2| ≤ ε ∧ (x.1, z) ∈ Q b := by
  constructor
  · rintro ⟨b', x', z', hz', h1, h2, e⟩
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_legPoint_eq (x := x') (hQ b' (x'.1, z') h2) hx hz'.1 e
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨b, x, z, hz, h1, h2, rfl⟩

/-- The points over the feet of a standing 1-handle. -/
theorem legPoint_apply_zero_mem {b : Bool} {x : ℝ × ℝ} {z : ℝ} (hx : |x.1| < 1 / 4) (hz : 0 < z) :
    legPoint v (1 / 2) b x z 0 ∈ Ioo (2 * v + 1 / 4 : ℝ) (2 * v + 7 / 4) := by
  have h := abs_lt.1 (abs_foot_mul_lt b hx hz)
  rw [legPoint_apply_zero]
  cases b <;> simp at h ⊢ <;> constructor <;> linarith

/-- The places of the strips over the feet after the slide, moved aside. -/
def asidePlaces (n m : ℕ) : Set (ℝ × ℝ) :=
  {y | ∃ j < m, y.1 = offset (n + m) (n + j)}

/-- The places moved aside lie within `3 / 16` of the middle of the foot. -/
theorem abs_lt_of_mem_asidePlaces {y : ℝ × ℝ} (h : y ∈ asidePlaces n m) : |y.1| < 3 / 16 := by
  obtain ⟨j, hj, e⟩ := h
  rw [e]
  exact abs_offset_lt (by omega)

/-- The places after the slide lie within `3 / 16` of the middle of the foot. -/
theorem abs_lt_of_mem_crossedPlaces {y : ℝ × ℝ} (h : y ∈ crossedPlaces n m) : |y.1| < 3 / 16 := by
  obtain ⟨j, hj, e⟩ := h
  have h0 := Curve.smoothStep_nonneg (y.2 - 1 / 2)
  have h1 := Curve.smoothStep_le_one (y.2 - 1 / 2)
  have h2 := abs_lt.1 (abs_offset_lt hj)
  have h3 := abs_lt.1 (abs_offset_lt (show n + j < n + m by omega))
  have h4 := (convex_Ioo (-(3 / 16) : ℝ) (3 / 16)) h2 h3 (sub_nonneg.2 h1) h0 (by ring)
  rw [e, abs_lt]
  simp only [smul_eq_mul, mem_Ioo] at h4
  constructor <;> linarith [h4.1, h4.2]

/-- After the slide the strips over the feet of the last standing 1-handle are moved aside. -/
theorem exists_aside (hv : v = s + M + 1) (hh : 2 < h) (h8 : 8 ≤ h) {Z : Set Space}
    (hZ : ∀ q ∈ Z, q 0 < 2 * v - 1 ∨ 7 ≤ q 2)
    {L : FramedLink (𝓡 3) (standingBase s (M + 2) t hh).region.Front}
    (hL : ∀ q ∈ (standingBase s (M + 2) t hh).region.outside,
      q ∈ (standingBase s (M + 2) t hh).region.trace L ↔ q ∈ Z ∪ (footLegs v n ε ∪
        frontStrips v n m ε ∪ strips v ε fun _ => crossedPlaces n m)) :
    ∃ L' : FramedLink (𝓡 3) (standingBase s (M + 2) t hh).region.Front, L.IsotopicB L' ∧
      ∀ q ∈ (standingBase s (M + 2) t hh).region.outside,
        q ∈ (standingBase s (M + 2) t hh).region.trace L' ↔ q ∈ Z ∪ (footLegs v n ε ∪
          frontStrips v n m ε ∪ strips v ε fun _ => asidePlaces n m) := by
  have hoff : ∀ {n j : ℕ}, j < n → |offset n j| < 1 / 4 := fun hj =>
    (abs_offset_lt hj).trans (by norm_num)
  have hcr : ∀ (b : Bool), ∀ y ∈ (fun _ => crossedPlaces n m : Bool → Set (ℝ × ℝ)) b,
      |y.1| < 1 / 4 := fun b y hy => (abs_lt_of_mem_crossedPlaces hy).trans (by norm_num)
  have has : ∀ (b : Bool), ∀ y ∈ (fun _ => asidePlaces n m : Bool → Set (ℝ × ℝ)) b,
      |y.1| < 1 / 4 := fun b y hy => (abs_lt_of_mem_asidePlaces hy).trans (by norm_num)
  -- low over the feet there are only the strips
  have hlow : ∀ {b : Bool} {x : ℝ × ℝ} {z : ℝ}, |x.1| < 1 / 4 → z ∈ Ioo (0 : ℝ) 2 →
      legPoint v (1 / 2) b x z ∉ Z ∧ legPoint v (1 / 2) b x z ∉ footLegs v n ε ∧
        legPoint v (1 / 2) b x z ∉ frontStrips v n m ε := by
    intro b x z hx hz
    have h0 := legPoint_apply_zero_mem (v := v) (b := b) hx hz.1
    have h2 : legPoint v (1 / 2) b x z 2 = 1 / 2 + z := legPoint_apply_two
    refine ⟨fun h => ?_, ?_, ?_⟩
    · obtain h | h := hZ _ h
      · linarith [h0.1]
      · linarith [hz.2]
    · rintro ⟨h1, -, -, j, hj, h⟩
      have h3 := abs_lt.1 (abs_foot_mul_lt false (hoff hj)
        (show 0 < legPoint v (1 / 2) b x z 2 - 1 / 2 by linarith))
      simp only [Bool.false_eq_true, if_false, one_mul] at h3
      linarith [h0.1]
    · rintro ⟨h1, j, hj, h, -⟩
      have h3 := abs_lt.1 (hoff hj)
      rw [frontStrand, Curve.smoothStep_of_le (by linarith [hz.2]), zero_mul, add_zero] at h
      linarith [h0.1]
  obtain ⟨L', hLL', h1, h2⟩ := exists_respaced (standardFoot_mem_feet hv hh)
    (isFreeAbove_last hv hh h8) (a := fun j : Fin m => offset m j)
    (b := fun j : Fin m => offset (n + m) (n + j)) (σ := fun z => Curve.smoothStep (z - 1 / 2))
    (k := 7 / 6) (ε := ε) (fun i j hij => strictMono_offset m hij)
    (fun i j hij => strictMono_offset (n + m) (Nat.add_lt_add_left hij n))
    (fun j => hoff j.2) (fun j => hoff (Nat.add_lt_add_left j.2 n))
    (Curve.smoothStep_contDiff.comp (contDiff_id.sub contDiff_const))
    (fun z => ⟨Curve.smoothStep_nonneg _, Curve.smoothStep_le_one _⟩)
    (fun z hz => Curve.smoothStep_of_le (by linarith))
    (fun z hz => Curve.smoothStep_of_ge (by linarith)) (by norm_num) L
    fun c x hx z hz hq => by
      obtain ⟨h3, h4, h5⟩ := hlow (b := c) hx hz
      rw [hL _ hq, mem_union, or_iff_right h3, mem_union, mem_union, or_iff_right h4,
        or_iff_right h5, legPoint_mem_strips_iff hcr hx ⟨hz.1, by linarith [hz.2]⟩]
      refine and_congr_right' ⟨fun ⟨j, hj, e⟩ => ⟨⟨j, hj⟩, e⟩, fun ⟨j, e⟩ => ⟨j, j.2, e⟩⟩
  refine ⟨L', hLL', fun q hq => ?_⟩
  by_cases hoff' : ∃ c, ∃ x : ℝ × ℝ, |x.1| < 1 / 4 ∧ ∃ z ∈ Ioo (0 : ℝ) 2,
      legPoint v (1 / 2) c x z = q
  · obtain ⟨c, x, hx, z, hz, rfl⟩ := hoff'
    obtain ⟨h3, h4, h5⟩ := hlow (b := c) hx hz
    rw [h1 c x hx z hz hq, mem_union, or_iff_right h3, mem_union, mem_union, or_iff_right h4,
      or_iff_right h5, legPoint_mem_strips_iff has hx ⟨hz.1, by linarith [hz.2]⟩]
    exact and_congr_right' ⟨fun ⟨j, e⟩ => ⟨j, j.2, e⟩, fun ⟨j, hj, e⟩ => ⟨⟨j, hj⟩, e⟩⟩
  · push Not at hoff'
    rw [h2 q hoff', hL q hq]
    refine or_congr_right (or_congr_right ?_)
    have key : ∀ {x z : ℝ}, 2 ≤ z → ((x, z) ∈ crossedPlaces n m ↔ (x, z) ∈ asidePlaces n m) := by
      intro x z hz
      refine exists_congr fun j => and_congr_right fun _ => ?_
      simp only
      rw [Curve.smoothStep_of_ge (by linarith), one_mul, add_sub_cancel]
    constructor
    · rintro ⟨b, x, z, hz, h3, h4, rfl⟩
      have h5 := not_lt.1 fun h5 => hoff' b x (hcr b (x.1, z) h4) z ⟨hz.1, h5⟩ rfl
      exact ⟨b, x, z, hz, h3, (key h5).1 h4, rfl⟩
    · rintro ⟨b, x, z, hz, h3, h4, rfl⟩
      have h5 := not_lt.1 fun h5 => hoff' b x (has b (x.1, z) h4) z ⟨hz.1, h5⟩ rfl
      exact ⟨b, x, z, hz, h3, (key h5).2 h4, rfl⟩

end FurtherNotions.KirbySlideOff
