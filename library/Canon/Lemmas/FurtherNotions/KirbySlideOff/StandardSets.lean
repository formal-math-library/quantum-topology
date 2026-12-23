/-
The standard forms before and after the slide of a foot, written as strips.
-/
import Canon.Lemmas.FurtherNotions.KirbyErase.PageTrace
import Canon.Lemmas.FurtherNotions.KirbySlideOff.Strips
import Canon.Lemmas.FurtherNotions.KirbySlideOff.Tangles

/-!
# The standard forms before and after the slide

The framed links of the two relative 2-handlebodies are equal except for strips over the right foot
of the last 1-handle but one and over the feet of the last 1-handle.

## Main results

* `FurtherNotions.KirbySlideOff.exists_standardSets`: the two framed links.
-/

open Set
open FurtherNotions.RelativeHandlebody
open FurtherNotions.KirbyErase (upright mem_segments_upright)

noncomputable section

namespace FurtherNotions.KirbySlideOff

variable {ε : ℝ} {q : Space}

/-- The points of strips over the feet of a standing handle. -/
theorem mem_strips_iff {v : ℕ} {Q : Bool → Set (ℝ × ℝ)} : q ∈ strips v ε Q ↔
    q 2 - 1 / 2 ∈ Ioo (0 : ℝ) (13 / 2) ∧ |q 1| ≤ ε * spread (q 2 - 1 / 2) ∧
      ∃ (b : Bool) (y : ℝ), (y, q 2 - 1 / 2) ∈ Q b ∧ q 0 = (2 * v + b.toNat : ℕ) + 1 / 2 +
        (if b then -1 else 1) * (y * spread (q 2 - 1 / 2)) := by
  constructor
  · rintro ⟨b, x, z, hz, hx, hQ, rfl⟩
    have h2 : legPoint v (1 / 2) b x z 2 - 1 / 2 = z := by
      rw [legPoint_apply_two]
      ring
    rw [h2, legPoint_apply_one, abs_mul, abs_of_pos (spread_pos hz.1)]
    exact ⟨hz, mul_le_mul_of_nonneg_right hx (spread_pos hz.1).le, b, x.1, hQ, legPoint_apply_zero⟩
  · rintro ⟨hz, h1, b, y, hQ, h0⟩
    have hs := spread_pos hz.1
    refine ⟨b, (y, q 1 / spread (q 2 - 1 / 2)), q 2 - 1 / 2, hz, ?_, hQ, ?_⟩
    · rwa [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    · ext j
      fin_cases j
      · exact legPoint_apply_zero.trans h0.symm
      · exact legPoint_apply_one.trans (div_mul_cancel₀ _ hs.ne')
      · exact legPoint_apply_two.trans (by simp)

/-- The places in reverse order. -/
theorem exists_lt_rev {m : ℕ} {P : ℕ → Prop} : (∃ j < m, P (m - 1 - j)) ↔ ∃ j < m, P j := by
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨m - 1 - j, by omega, h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨m - 1 - j, by omega, by rwa [show m - 1 - (m - 1 - j) = j by omega]⟩

/-- The places on the right, seen from the feet. -/
theorem mem_rightPlaces_iff {v n m : ℕ} {x : ℝ} : x ∈ rightPlaces v n m ↔
    ∃ (b : Bool), ∃ j < n + m, (b = true ∨ n ≤ j) ∧
      x = (2 * v + b.toNat : ℕ) + 1 / 2 + (if b then -1 else 1) * offset (n + m) j := by
  have h1 : (∃ j < n + m, x = 2 * v + 3 / 2 + offset (n + m) j) ↔
      ∃ j < n + m, x = 2 * v + 3 / 2 - offset (n + m) j := by
    rw [← exists_lt_rev]
    refine exists_congr fun j => and_congr_right fun hj => ?_
    rw [offset_rev hj, sub_eq_add_neg]
  rw [Bool.exists_bool]
  simp only [rightPlaces, mem_ofPred_eq, and_or_left, exists_or, h1]
  refine or_congr ?_ ?_
  · simp
  · refine exists_congr fun j => and_congr_right fun _ => ?_
    simp only [Bool.toNat_true, if_true, true_or, true_and]
    push_cast
    constructor <;> intro h <;> linarith

/-- The strips over the feet of the handle `v` before the slide. -/
theorem mem_joined_iff {v n m : ℕ} :
    (q 2 ≤ 1 ∧ raise (-1 / 2) q ∈ legs v (n + m) ε) ∨
        (q 2 - 1 ∈ Icc (0 : ℝ) 6 ∧ q 0 ∈ rightPlaces v n m ∧ |q 1| ≤ ε) ↔
      (q 2 = 7 ∧ q 0 ∈ rightPlaces v n m ∧ |q 1| ≤ ε) ∨ q ∈ strips v ε (joinedPlaces n m) := by
  have e2 : raise (-1 / 2) q 2 = q 2 - 1 / 2 := by
    rw [raise_apply_two]
    ring
  rw [mem_strips_iff, mem_legs_iff, raise_apply_zero, raise_apply_one, e2]
  constructor
  · rintro (⟨h1, j, b, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inr ⟨⟨h2, by linarith⟩, h3, b, _, ⟨j, j.2, rfl, Or.inl (by simp only; linarith)⟩, h4⟩
    · obtain h4 | h4 := h1.2.lt_or_eq
      · obtain ⟨b, j, hj, h5, h6⟩ := mem_rightPlaces_iff.1 h2
        have hs := spread_of_ge (z := q 2 - 1 / 2) (by linarith [h1.1])
        exact Or.inr ⟨⟨by linarith [h1.1], by linarith⟩, by rwa [hs, mul_one], b, _,
          ⟨j, hj, rfl, Or.inr h5⟩, by rwa [hs, mul_one]⟩
      · exact Or.inl ⟨by linarith, h2, h3⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h3, b, _, ⟨j, hj, rfl, h5⟩, h6⟩)
    · exact Or.inr ⟨by rw [h1]; norm_num, h2, h3⟩
    · obtain h4 | h4 := le_or_gt (q 2 - 1 / 2) (1 / 2)
      · exact Or.inl ⟨by linarith, ⟨j, hj⟩, b, h1.1, h3, h6⟩
      · have hs := spread_of_ge (z := q 2 - 1 / 2) (by linarith)
        rw [hs, mul_one] at h3 h6
        exact Or.inr ⟨⟨by linarith, by linarith [h1.2]⟩,
          mem_rightPlaces_iff.2 ⟨b, j, hj, h5.resolve_left h4.not_ge, h6⟩, h3⟩

/-- The segments of a framing with the vectors `(0, -1, 0)`. -/
theorem mem_segments_front {F : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} {x y z : ℝ}
    (hF : ∀ u ∈ F, u.2 = (0, -1, 0)) :
    (x, y, z) ∈ segments ε F ↔ ∃ r, |r| ≤ ε ∧ ((x, y + r, z), (0, -1, 0)) ∈ F := by
  constructor
  · rintro ⟨⟨⟨x', y', z'⟩, u⟩, hc, r, hr, h⟩
    obtain rfl : u = (0, -1, 0) := hF _ hc
    simp only [Prod.smul_mk, smul_zero, smul_neg, Prod.mk_add_mk, add_zero, Prod.ext_iff] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨r, hr, by simpa using hc⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨_, h, r, hr, by simp⟩

/-- The strands on the handle `v`, seen from its feet, while they are respaced. -/
theorem exists_respaced_iff {v n m : ℕ} {x σ : ℝ} :
    (∃ j < m, x = 2 * v + 1 / 2 + offset m j + σ * (offset (n + m) (n + j) - offset m j) ∨
        x = 2 * v + 3 / 2 + offset m j + σ * (offset (n + m) j - offset m j)) ↔
      ∃ (b : Bool), ∃ j < m, x = (2 * v + b.toNat : ℕ) + 1 / 2 +
        (if b then -1 else 1) * (offset m j + σ * (offset (n + m) (n + j) - offset m j)) := by
  have h1 : (∃ j < m, x = 2 * v + 3 / 2 + offset m j + σ * (offset (n + m) j - offset m j)) ↔
      ∃ j < m, x = 2 * v + 3 / 2 -
        (offset m j + σ * (offset (n + m) (n + j) - offset m j)) := by
    rw [← exists_lt_rev]
    refine exists_congr fun j => and_congr_right fun hj => ?_
    rw [offset_rev hj, show m - 1 - j = n + m - 1 - (n + j) by omega, offset_rev (by omega)]
    constructor <;> intro h <;> linarith
  rw [Bool.exists_bool]
  simp only [and_or_left, exists_or, h1]
  refine or_congr ?_ ?_
  · simp only [Bool.toNat_false, add_zero, Bool.false_eq_true, if_false, one_mul]
    push_cast
    simp only [add_assoc]
  · refine exists_congr fun j => and_congr_right fun _ => ?_
    simp only [Bool.toNat_true, if_true]
    push_cast
    constructor <;> intro h <;> linarith

/-- The front strands have arrived at the top of the lower layer. -/
theorem frontStrand_six (x x' : ℝ) : frontStrand x x' 6 = (x', 0) := by
  rw [frontStrand, TangleB.Curve.smoothStep_of_ge (by norm_num),
    TangleB.Curve.smoothStep_of_ge (by norm_num), TangleB.Curve.smoothStep_of_ge (by norm_num)]
  exact Prod.ext (by simp) (by simp)

/-- The strips over the feet of the handle `v` after the slide, and in front of them. -/
theorem mem_crossed_iff {v n m : ℕ} :
    (q 2 ≤ 1 ∧ raise (-1 / 2) q ∈ legs v m ε) ∨ (q 2 - 1 ∈ Icc (0 : ℝ) 6 ∧
        ((∃ j < n, q 0 = (frontStrand (2 * v - 1 / 2 + offset n j)
            (2 * v + 3 / 2 + offset (n + m) (m + j)) (q 2 - 1)).1 ∧
          |q 1 - (frontStrand (2 * v - 1 / 2 + offset n j)
            (2 * v + 3 / 2 + offset (n + m) (m + j)) (q 2 - 1)).2| ≤ ε) ∨
          |q 1| ≤ ε ∧ ∃ j < m, q 0 = 2 * v + 1 / 2 + offset m j +
              TangleB.Curve.smoothStep (q 2 - 1) * (offset (n + m) (n + j) - offset m j) ∨
            q 0 = 2 * v + 3 / 2 + offset m j +
              TangleB.Curve.smoothStep (q 2 - 1) * (offset (n + m) j - offset m j))) ↔
      (q 2 = 7 ∧ q 0 ∈ rightPlaces v n m ∧ |q 1| ≤ ε) ∨ q ∈ frontStrips v n m ε ∨
        q ∈ strips v ε fun _ => crossedPlaces n m := by
  have e2 : raise (-1 / 2) q 2 = q 2 - 1 / 2 := by
    rw [raise_apply_two]
    ring
  have e3 : q 2 - 1 / 2 - 1 / 2 = q 2 - 1 := by ring
  rw [mem_strips_iff, mem_legs_iff, raise_apply_zero, raise_apply_one, e2]
  constructor
  · rintro (⟨h1, j, b, h2, h3, h4⟩ | ⟨h1, ⟨j, hj, h2, h3⟩ | ⟨h2, h3⟩⟩)
    · refine Or.inr (Or.inr ⟨⟨h2, by linarith⟩, h3, b, offset m j, ⟨j, j.2, ?_⟩, h4⟩)
      simp only [e3]
      rw [TangleB.Curve.smoothStep_of_le (by linarith), zero_mul, add_zero]
    · obtain h4 | h4 := h1.2.lt_or_eq
      · exact Or.inr (Or.inl ⟨⟨by linarith [h1.1], by linarith⟩, j, hj, h2, h3⟩)
      · rw [h4, frontStrand_six] at h2 h3
        exact Or.inl ⟨by linarith, ⟨m + j, by omega, Or.inr h2⟩, by simpa using h3⟩
    · obtain h4 | h4 := h1.2.lt_or_eq
      · obtain ⟨b, j, hj, h5⟩ := exists_respaced_iff.1 h3
        have hs := spread_of_ge (z := q 2 - 1 / 2) (by linarith [h1.1])
        exact Or.inr (Or.inr ⟨⟨by linarith [h1.1], by linarith⟩, by rwa [hs, mul_one], b,
          offset m j + TangleB.Curve.smoothStep (q 2 - 1) *
            (offset (n + m) (n + j) - offset m j), ⟨j, hj, by rw [e3]⟩, by rwa [hs, mul_one]⟩)
      · rw [h4, TangleB.Curve.smoothStep_of_ge (by norm_num)] at h3
        obtain ⟨j, hj, h5 | h5⟩ := h3
        · exact Or.inl ⟨by linarith, ⟨n + j, by omega, Or.inl ⟨by omega, by linarith⟩⟩, h2⟩
        · exact Or.inl ⟨by linarith, ⟨j, by omega, Or.inr (by linarith)⟩, h2⟩
  · rintro (⟨h1, ⟨j, hj, ⟨h2, h3⟩ | h3⟩, h4⟩ | ⟨h1, j, hj, h2, h3⟩ |
      ⟨h1, h2, b, y, ⟨j, hj, h⟩, h3⟩)
    · refine Or.inr ⟨by rw [h1]; norm_num, Or.inr ⟨h4, j - n, by omega, Or.inl ?_⟩⟩
      rw [h1, TangleB.Curve.smoothStep_of_ge (by norm_num), h3, Nat.add_sub_cancel' h2]
      ring
    · refine Or.inr ⟨by rw [h1]; norm_num, ?_⟩
      obtain h5 | h5 := lt_or_ge j m
      · refine Or.inr ⟨h4, j, h5, Or.inr ?_⟩
        rw [h1, TangleB.Curve.smoothStep_of_ge (by norm_num), h3]
        ring
      · refine Or.inl ⟨j - m, by omega, ?_⟩
        rw [h1, show (7 : ℝ) - 1 = 6 by norm_num, frontStrand_six, Nat.add_sub_cancel' h5]
        exact ⟨h3, by simpa using h4⟩
    · exact Or.inr ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, Or.inl ⟨j, hj, h2, h3⟩⟩
    · simp only [e3] at h
      obtain h4 | h4 := le_or_gt (q 2 - 1 / 2) (1 / 2)
      · rw [TangleB.Curve.smoothStep_of_le (by linarith), zero_mul, add_zero] at h
        exact Or.inl ⟨by linarith, ⟨j, hj⟩, b, h1.1, h2, by rw [h3, h]⟩
      · have hs := spread_of_ge (z := q 2 - 1 / 2) (by linarith)
        rw [hs, mul_one] at h2 h3
        rw [h] at h3
        exact Or.inr ⟨⟨by linarith, by linarith [h1.2]⟩, Or.inr ⟨h2,
          exists_respaced_iff.2 ⟨b, j, hj, h3⟩⟩⟩

/-- The standard form, with the legs on its last two standing handles apart. -/
theorem mem_standardSet_add_two {s M t v n a b : ℕ} {k : ℕ → ℕ} (hv : v = s + M + 1) (hk : k M = n)
    {S : FramedTangleB a b} : q ∈ standardSet s (M + 2) t k ε S ↔
      (q ∈ lowerLegs s M k ε ∨ q ∈ upperLegs t (S.height + 2) ε ∨
        (0 < q 2 - 1 / 2 ∧ q 2 ≤ 1 ∧ |q 1| ≤ ε * spread (q 2 - 1 / 2) ∧
          ∃ j < n, q 0 = 2 * v - 3 / 2 + offset n j * spread (q 2 - 1 / 2))) ∨ q ∈ footLegs v n ε ∨
      (q 2 ≤ 1 ∧ raise (-1 / 2) q ∈ legs v (k (M + 1)) ε) ∨
        (q 0, q 1, q 2 - 1) ∈ segments ε S.framing := by
  have e2 : raise (-1 / 2) q 2 = q 2 - 1 / 2 := by
    rw [raise_apply_two]
    ring
  have e3 : 2 * (v : ℝ) = 2 * (s + M : ℕ) + 2 := by
    rw [hv]
    push_cast
    ring
  have h1 : q 2 ≤ 1 ∧ raise (-1 / 2) q ∈ legs (s + M) n ε ↔
      (0 < q 2 - 1 / 2 ∧ q 2 ≤ 1 ∧ |q 1| ≤ ε * spread (q 2 - 1 / 2) ∧
        ∃ j < n, q 0 = 2 * v - 3 / 2 + offset n j * spread (q 2 - 1 / 2)) ∨ q ∈ footLegs v n ε := by
    rw [footLegs, mem_ofPred_eq, ← sub_pos (b := (1 / 2 : ℝ)), ← and_or_left, ← and_or_left,
      ← and_or_left, ← exists_or, legs, mem_ofPred_eq, raise_apply_zero, raise_apply_one, e2, e3,
      and_left_comm]
    simp only [← and_or_left]
    ring_nf
  rw [standardSet, mem_union, mem_union, mem_lowerLegs_add_one, mem_lowerLegs_add_one, hk, h1,
    mem_image_raise_ribbon, show s + (M + 1) = v by omega]
  simp only [or_assoc, or_comm, or_left_comm]

/-- The framed links of the two standard forms are equal except for strips over the right foot of
the handle `v - 1` and over the feet of the handle `v`. -/
theorem exists_standardSets {s t M n m v a b a' b' : ℕ} {k k' : ℕ → ℕ} (hv : v = s + M + 1)
    (hkn : k M = n) (hkm : k (M + 1) = n + m) (hk' : ∀ i ≤ M, k' i = k i) (hkm' : k' (M + 1) = m)
    {f : ℝ → ℝ} {S : FramedTangleB a b} {S' : FramedTangleB a' b'} {P : Set ℝ}
    {F : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} (hS' : S'.height = S.height) (hS : 7 ≤ S.height)
    (hF : ∀ p ∈ segments ε F, 6 ≤ p.2.2) (hP : ∀ x ∈ P, x < 2 * v - 1)
    (hSF : S.framing = F ∪ upright ((P ∪ rightPlaces v n m) ×ˢ Icc 0 6 ∪
      {u | ∃ j < n, ∃ t ∈ Icc (0 : ℝ) 1,
        u = TangleB.bendMap f (2 * v) (2 * v - 1 / 2 + offset n j, t)}))
    (hSF' : S'.framing = F ∪ crossedFrames v n m P) :
    ∃ Z : Set Space, (∀ q ∈ Z, q 0 < 2 * v - 1 ∨ 7 ≤ q 2) ∧
      standardSet s (M + 2) t k ε S =
        Z ∪ (footLegs v n ε ∪ bentStrips f v n ε ∪ strips v ε (joinedPlaces n m)) ∧
      standardSet s (M + 2) t k' ε S' =
        Z ∪ (footLegs v n ε ∪ frontStrips v n m ε ∪ strips v ε fun _ => crossedPlaces n m) := by
  have hv' : (2 * v : ℝ) - 1 = 2 * (s + M : ℕ) + 1 := by
    rw [hv]
    push_cast
    ring
  have key {A D X Y E B R T C C' : Prop} (h1 : Y ↔ E ∨ B ∨ R) (h2 : X ∨ R ↔ T ∨ C ∨ C') :
      A ∨ D ∨ X ∨ Y ↔ (A ∨ E ∨ B ∨ T) ∨ (D ∨ C) ∨ C' := by
    grind
  refine ⟨{q | (q ∈ lowerLegs s M k ε ∨ q ∈ upperLegs t (S.height + 2) ε ∨
      (0 < q 2 - 1 / 2 ∧ q 2 ≤ 1 ∧ |q 1| ≤ ε * spread (q 2 - 1 / 2) ∧
        ∃ j < n, q 0 = 2 * v - 3 / 2 + offset n j * spread (q 2 - 1 / 2))) ∨
      (q 0, q 1, q 2 - 1) ∈ segments ε F ∨ (q 2 - 1 ∈ Icc (0 : ℝ) 6 ∧ q 0 ∈ P ∧ |q 1| ≤ ε) ∨
        (q 2 = 7 ∧ q 0 ∈ rightPlaces v n m ∧ |q 1| ≤ ε)}, ?_, ?_, ?_⟩
  · rintro q ((h | h | ⟨h1, -, -, j, hj, h2⟩) | h | ⟨-, h, -⟩ | h)
    · exact Or.inl (by linarith [lt_of_mem_lowerLegs h])
    · exact Or.inr (by linarith [h.1])
    · have h3 := abs_lt.1 (abs_foot_mul_lt false (abs_offset_lt hj) h1)
      simp only [Bool.false_eq_true, if_false, one_mul] at h3
      exact Or.inl (by linarith)
    · exact Or.inr (by linarith [hF _ h])
    · exact Or.inl (hP _ h)
    · exact Or.inr h.1.ge
  · ext q
    refine (mem_standardSet_add_two hv hkn).trans (key (R := (q 2 - 1 ∈ Icc (0 : ℝ) 6 ∧
      q 0 ∈ rightPlaces v n m ∧ |q 1| ≤ ε) ∨ q ∈ bentStrips f v n ε) ?_ ?_)
    · rw [hSF, mem_segments_union, mem_segments_upright]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨h3, ⟨h1 | h1, h2⟩ | h1⟩
        · exact Or.inl ⟨h2, h1, h3⟩
        · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
        · exact Or.inr (Or.inr ⟨h3, h1⟩)
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
        · exact ⟨h3, Or.inl ⟨Or.inl h2, h1⟩⟩
        · exact ⟨h3, Or.inl ⟨Or.inr h2, h1⟩⟩
        · exact ⟨h1, Or.inr h2⟩
    · rw [hkm, ← or_assoc, mem_joined_iff, or_assoc, or_comm (b := q ∈ strips _ _ _)]
  · ext q
    rw [lowerLegs_congr (k' := k') fun i hi => (hk' i hi.le).symm]
    refine (mem_standardSet_add_two hv ((hk' M le_rfl).trans hkn)).trans ?_
    rw [hS', hkm']
    refine key ?_ mem_crossed_iff
    rw [hSF', mem_segments_union]
    refine or_congr_right (Iff.trans (mem_segments_front fun _ hu => hu.1) ⟨?_, ?_⟩)
    · rintro ⟨r, hr, -, h1, ⟨h2, h3⟩ | ⟨j, hj, h2⟩ | ⟨h2, h3⟩⟩
      · exact Or.inl ⟨h1, h2, by rwa [eq_neg_of_add_eq_zero_left h3, abs_neg]⟩
      · refine Or.inr ⟨h1, Or.inl ⟨j, hj, congr_arg Prod.fst h2, ?_⟩⟩
        rwa [← congr_arg Prod.snd h2, sub_add_cancel_left, abs_neg]
      · exact Or.inr ⟨h1, Or.inr ⟨by rwa [eq_neg_of_add_eq_zero_left h2, abs_neg], h3⟩⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, ⟨j, hj, h2, h3⟩ | ⟨h2, h3⟩⟩)
      · exact ⟨-q 1, by rwa [abs_neg], rfl, h1, Or.inl ⟨h2, add_neg_cancel _⟩⟩
      · refine ⟨_, by rwa [← abs_neg, neg_sub] at h3, rfl, h1, Or.inr (Or.inl ⟨j, hj, ?_⟩)⟩
        exact Prod.ext h2 (add_sub_cancel _ _)
      · exact ⟨-q 1, by rwa [abs_neg], rfl, h1, Or.inr (Or.inr ⟨add_neg_cancel _, h3⟩)⟩

end FurtherNotions.KirbySlideOff

end
