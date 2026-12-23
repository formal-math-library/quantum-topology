/-
A framed tangle over a foot of the last standing 1-handle is pushed through the handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.TurnedDraws
import Canon.Lemmas.FurtherNotions.KirbySteps.DrawnStack
import Canon.Lemmas.FurtherNotions.KirbySteps.Push
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardLink
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Thin

/-!
# A framed tangle is pushed through the last 1-handle

A framed tangle in place begins with a framed tangle `G` over one foot of the last standing
1-handle, between vertical lines.  The relative 2-handlebody built from it is isotopic to the one
built from the framed tangle which begins with `G` over the other foot, turned upside down.

## Main definitions

* `FurtherNotions.RelativeHandlebody.segments`: the segments along the vectors of framed points.
* `FurtherNotions.RelativeHandlebody.legSection`, `FurtherNotions.RelativeHandlebody.footPlaces`: the
  cross-section and the places of the legs on a foot.
* `FurtherNotions.RelativeHandlebody.standardSet`: the framed link of the standard form, drawn in space.
* `FurtherNotions.RelativeHandlebody.IsLayered`: framed tangles that begin with a framed tangle over a
  foot.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_isIsotopic_of_isLayered`: the two relative 2-handlebodies
  are isotopic.
-/

open Set FurtherNotions.KirbySteps

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The segments of half length `ε` along the framing vectors of a set of framed points. -/
def segments (ε : ℝ) (F : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ q ∈ F, ∃ r, |r| ≤ ε ∧ p = q.1 + r • q.2}

variable {ε : ℝ} {F F' : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} {p v : ℝ × ℝ × ℝ}

/-- The segments along the vectors of a union are those of the one set and those of the other. -/
theorem mem_segments_union : p ∈ segments ε (F ∪ F') ↔ p ∈ segments ε F ∨ p ∈ segments ε F' := by
  simp only [segments, mem_union, or_and_right, exists_or, mem_ofPred_eq]

/-- The segments along the vectors of a shifted set are the shifted segments. -/
theorem mem_segments_add :
    p ∈ segments ε ((fun q => (q.1 + v, q.2)) '' F) ↔ p - v ∈ segments ε F := by
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, r, hr, rfl⟩
    exact ⟨q, hq, r, hr, by simp only; abel⟩
  · rintro ⟨q, hq, r, hr, e⟩
    exact ⟨_, ⟨q, hq, rfl⟩, r, hr, by rw [← sub_add_cancel p v, e]; simp only; abel⟩

/-- The segments along the vectors of vertical strands form vertical strips. -/
theorem mem_segments_uprights {P : Set ℝ} {h : ℝ} :
    p ∈ segments ε (uprights P h) ↔ p.1 ∈ P ∧ |p.2.1| ≤ ε ∧ p.2.2 ∈ Icc 0 h := by
  constructor
  · rintro ⟨⟨⟨x, y, z⟩, u⟩, ⟨h1, rfl, h3, rfl⟩, r, hr, rfl⟩
    simpa using ⟨h1, hr, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨((p.1, 0, p.2.2), (0, -1, 0)), ⟨h1, rfl, h3, rfl⟩, -p.2.1, by rwa [abs_neg], by simp⟩

/-- The segments of a framed tangle that is turned upside down are the segments of the tangle,
turned. -/
theorem mem_segments_flip {a c : ℕ} {S : FramedTangleB a c} :
    p ∈ segments ε (S.flip true true).framing ↔
      (S.width - p.1, p.2.1, S.height - p.2.2) ∈ segments ε S.framing := by
  rw [KirbyHandles.framing_flip]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, r, hr, rfl⟩
    refine ⟨q, hq, r, hr, ?_⟩
    simp only [TangleB.flipPoint, TangleB.flipVec, TangleB.flipCoord, TangleB.negParam, if_true]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  · rintro ⟨q, hq, r, hr, e⟩
    refine ⟨_, ⟨q, hq, rfl⟩, r, hr, ?_⟩
    simp only [TangleB.flipPoint, TangleB.flipVec, TangleB.flipCoord, TangleB.negParam, if_true]
    simp only [Prod.ext_iff] at e
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp at e ⊢ <;> linarith

/-- The cross-section of `n` legs of half width `ε`, seen from a foot. -/
def legSection (n : ℕ) (ε : ℝ) : Set (ℝ × ℝ) :=
  {x | |x.2| ≤ ε ∧ ∃ j < n, x.1 = offset n j}

/-- The places of `n` legs on the foot with the number `N`. -/
def footPlaces (N n : ℕ) : Finset ℝ :=
  (Finset.range n).image fun j => N + 1 / 2 + offset n j

variable {i n : ℕ} {b c : Bool} {x : ℝ × ℝ} {z : ℝ} {q : Space}

/-- The places of the legs on a foot are its middle and the offsets of the legs, added. -/
theorem mem_footPlaces {N : ℕ} {y : ℝ} :
    y ∈ footPlaces N n ↔ ∃ j < n, y = N + 1 / 2 + offset n j := by
  simp [footPlaces, eq_comm]

/-- The places of the legs on a foot are symmetric with respect to its middle. -/
theorem exists_eq_neg_offset {y : ℝ} (h : ∃ j < n, y = offset n j) : ∃ j < n, -y = offset n j := by
  obtain ⟨j, hj, rfl⟩ := h
  exact ⟨n - 1 - j, by omega, (offset_rev hj).symm⟩

/-- The abscissa of a point over a foot. -/
theorem legPoint_apply_zero : legPoint i (1 / 2) b x z 0 =
    (2 * i + b.toNat : ℕ) + 1 / 2 + (if b then -1 else 1) * (x.1 * spread z) := by
  rw [legPoint, standardFoot_apply_zero]
  cases b
  · simp
  · simp
    ring

/-- The second coordinate of a point over a foot. -/
theorem legPoint_apply_one : legPoint i (1 / 2) b x z 1 = x.2 * spread z := by
  cases b <;> simp [legPoint, standardFoot]

/-- The height of a point over a foot of a handle at the height `1 / 2`. -/
theorem legPoint_apply_two : legPoint i (1 / 2) b x z 2 = 1 / 2 + z := by
  rw [legPoint, standardFoot_apply_two]
  simp

/-- The points over a foot. -/
theorem exists_legPoint_eq (hz : 0 < q 2 - 1 / 2)
    (h : |q 0 - ((2 * i + b.toNat : ℕ) + 1 / 2)| < 1 / 4 * spread (q 2 - 1 / 2)) :
    ∃ x : ℝ × ℝ, |x.1| < 1 / 4 ∧ legPoint i (1 / 2) b x (q 2 - 1 / 2) = q := by
  have h0 := spread_pos hz
  refine ⟨((if b then -1 else 1) * (q 0 - ((2 * i + b.toNat : ℕ) + 1 / 2)) / spread (q 2 - 1 / 2),
    q 1 / spread (q 2 - 1 / 2)), ?_, ?_⟩
  · rw [abs_div, abs_of_pos h0, div_lt_iff₀ h0, abs_mul]
    cases b <;> simpa using h
  · ext j
    fin_cases j
    · refine legPoint_apply_zero.trans ?_
      rw [div_mul_cancel₀ _ h0.ne']
      cases b <;> simp
    · exact legPoint_apply_one.trans (div_mul_cancel₀ _ h0.ne')
    · exact legPoint_apply_two.trans (by simp)

/-- The points over a foot stay as near to its middle as their place in the cross-section. -/
theorem abs_foot_mul_lt (b : Bool) {y d : ℝ} (hy : |y| < d) (hz : 0 < z) :
    |(if b then -1 else 1) * (y * spread z)| < d := by
  have h1 := mul_le_of_le_one_right (abs_nonneg y) (spread_le_one z)
  rw [abs_mul, abs_mul, abs_of_pos (spread_pos hz)]
  cases b <;> simp <;> linarith

/-- The points over different feet are different. -/
theorem eq_of_legPoint (hx : |x.1| < 1 / 4) (hz : 0 < z) {y : ℝ} (hy : |y| < 1 / 4)
    (h : legPoint i (1 / 2) b x z 0 = (2 * i + c.toNat : ℕ) + 1 / 2 + y) : c = b := by
  have h1 := abs_foot_mul_lt b hx hz
  rw [legPoint_apply_zero] at h
  refine (eq_of_abs_sub_lt (n := i) (n' := i) ?_).2
  rw [abs_lt] at h1 hy ⊢
  constructor <;> linarith

/-- The legs on the feet of a standing handle. -/
theorem legPoint_mem_legs_iff (hx : |x.1| < 1 / 4) (hz : 0 < z) :
    raise (-1 / 2) (legPoint i (1 / 2) b x z) ∈ legs i n ε ↔ x ∈ legSection n ε := by
  have h0 : raise (-1 / 2) (legPoint i (1 / 2) b x z) 0 = legPoint i (1 / 2) b x z 0 := by
    simp [raise]
  have h1 : raise (-1 / 2) (legPoint i (1 / 2) b x z) 1 = legPoint i (1 / 2) b x z 1 := by
    simp [raise]
  have h2 : raise (-1 / 2) (legPoint i (1 / 2) b x z) 2 = z := by
    rw [raise_apply_two, legPoint_apply_two]
    ring
  have hs := spread_pos hz
  rw [mem_legs_iff, h0, h1, h2, legPoint_apply_one, abs_mul, abs_of_pos hs,
    mul_le_mul_iff_left₀ hs]
  constructor
  · rintro ⟨j, c, -, h3, h4⟩
    have hj := abs_offset_lt j.2
    obtain rfl := eq_of_legPoint hx hz (abs_foot_mul_lt c (hj.trans (by norm_num)) hz) h4
    refine ⟨h3, j, j.2, ?_⟩
    rw [legPoint_apply_zero, add_right_inj] at h4
    have : (if c then -1 else 1 : ℝ) ≠ 0 := by cases c <;> simp
    exact mul_right_cancel₀ hs.ne' (mul_left_cancel₀ this h4)
  · rintro ⟨h3, j, hj, h4⟩
    exact ⟨⟨j, hj⟩, b, hz, h3, by rw [legPoint_apply_zero, h4]⟩

/-- Vertical lines over a foot. -/
theorem legPoint_mem_footPlaces_iff (hx : |x.1| < 1 / 4) (hz : 3 / 8 ≤ z) :
    legPoint i (1 / 2) b x z 0 ∈ footPlaces (2 * i + c.toNat) n ∧ |legPoint i (1 / 2) b x z 1| ≤ ε ↔
      c = b ∧ x ∈ legSection n ε := by
  have hs := spread_of_ge hz
  rw [mem_footPlaces, legPoint_apply_one, hs, mul_one]
  constructor
  · rintro ⟨⟨j, hj, h1⟩, h2⟩
    obtain rfl := eq_of_legPoint hx (by linarith) ((abs_offset_lt hj).trans (by norm_num)) h1
    refine ⟨rfl, h2, ?_⟩
    rw [legPoint_apply_zero, hs, mul_one, add_right_inj] at h1
    cases c
    · exact ⟨j, hj, by simpa using h1⟩
    · rw [← neg_neg x.1]
      exact exists_eq_neg_offset ⟨j, hj, by simpa using h1⟩
  · rintro ⟨rfl, h2, h3⟩
    refine ⟨?_, h2⟩
    rw [legPoint_apply_zero, hs, mul_one]
    simp only [add_right_inj]
    cases c
    · simpa using h3
    · simpa using exists_eq_neg_offset h3

variable {s m t n' : ℕ} {k : ℕ → ℕ} {P Q : Set ℝ} {a₁ c₁ a₂ c₂ a₃ c₃ : ℕ} {G : FramedTangleB a₁ c₁}
  {U : FramedTangleB a₂ c₂} {S : FramedTangleB a₃ c₃}

/-- The framed tangle `S` consists of three layers: the framed tangle `G` over the foot `b` of the
handle `i`, between vertical lines over the places in `P` and `n` vertical lines over the other
foot; vertical lines over the places in `Q`; and the framed tangle `U`. -/
structure IsLayered (i n : ℕ) (b : Bool) (P Q : Set ℝ) (G : FramedTangleB a₁ c₁)
    (U : FramedTangleB a₂ c₂) (S : FramedTangleB a₃ c₃) : Prop where
  height_eq : S.height = U.height + 5 / 4
  framing_eq : S.framing = uprights (P ∪ footPlaces (2 * i + (!b).toNat) n) (1 / 4) ∪
    (fun q => (q.1 + (((2 * i + b.toNat : ℕ) : ℝ) + 9 / 32, 0, 0), q.2)) '' G.framing ∪
      (fun q => (q.1 + (0, 0, 1 / 4), q.2)) ''
        (uprights Q 1 ∪ (fun q => (q.1 + (0, 0, 1), q.2)) '' U.framing)

/-- The ribbon of a framed tangle, lifted by `1`, consists of its segments. -/
theorem mem_image_raise_ribbon :
    q ∈ raise 1 '' ribbon ε S ↔ (q 0, q 1, q 2 - 1) ∈ segments ε S.framing := by
  constructor
  · rintro ⟨q, ⟨f, hf, r, hr, h⟩, rfl⟩
    refine ⟨f, hf, r, hr, ?_⟩
    rw [raise_apply_zero, raise_apply_one, raise_apply_two, add_sub_cancel_right, h]
  · rintro ⟨f, hf, r, hr, h⟩
    refine ⟨raise (-1) q, ⟨f, hf, r, hr, ?_⟩, by rw [raise_raise, neg_add_cancel, raise_zero, id]⟩
    rw [raise_apply_zero, raise_apply_one, raise_apply_two, ← h, sub_eq_add_neg]

/-- The segments of a framed tangle in layers: vertical strips over one foot, the tangle `G` over
the other one, vertical strips above, and the upper part `U`. -/
theorem IsLayered.mem_segments_iff (hS : IsLayered i n b P Q G U S) :
    p ∈ segments ε S.framing ↔
      ((p.1 ∈ P ∨ p.1 ∈ footPlaces (2 * i + (!b).toNat) n) ∧ |p.2.1| ≤ ε ∧ p.2.2 ∈ Icc 0 (1 / 4)) ∨
      (p.1 - ((2 * i + b.toNat : ℕ) + 9 / 32), p.2.1, p.2.2) ∈ segments ε G.framing ∨
      (p.1 ∈ Q ∧ |p.2.1| ≤ ε ∧ p.2.2 - 1 / 4 ∈ Icc 0 1) ∨
      (p.1, p.2.1, p.2.2 - 1 / 4 - 1) ∈ segments ε U.framing := by
  have e (x y z : ℝ) : p - (x, y, z) = (p.1 - x, p.2.1 - y, p.2.2 - z) := rfl
  rw [hS.framing_eq, mem_segments_union, mem_segments_union, mem_segments_add, mem_segments_add,
    mem_segments_union, mem_segments_add, mem_segments_uprights, mem_segments_uprights, or_assoc]
  simp only [e, mem_union, Finset.mem_coe, sub_zero, Prod.mk_sub_mk]

/-- The legs on the last standing handle. -/
theorem mem_lowerLegs_add_one : q ∈ lowerLegs s (m + 1) k ε ↔
    q ∈ lowerLegs s m k ε ∨ q 2 ≤ 1 ∧ raise (-1 / 2) q ∈ legs (s + m) (k m) ε := by
  simp only [lowerLegs, mem_ofPred_eq, Nat.exists_lt_succ_right, ← and_or_left, or_assoc]

/-- The legs stand over the feet. -/
theorem lt_of_mem_lowerLegs (h : q ∈ lowerLegs s m k ε) : q 0 < 2 * (s + m : ℕ) := by
  have key : ∀ {i n : ℕ} {q : Space}, q ∈ legs i n ε → i < s + m → q 0 < 2 * (s + m : ℕ) := by
    intro i n q hq hi
    obtain ⟨j, b, h1, -, h2⟩ := mem_legs_iff.1 hq
    have h3 := (abs_lt.1 (abs_foot_mul_lt b (abs_offset_lt j.2) h1)).2
    have h4 : ((2 * i + b.toNat : ℕ) : ℝ) + 1 ≤ 2 * (s + m : ℕ) := by
      have : 2 * i + b.toNat + 1 ≤ 2 * (s + m) := by cases b <;> simp <;> omega
      exact_mod_cast this
    linarith
  obtain ⟨-, ⟨i, hi, h⟩ | ⟨i, hi, h⟩⟩ := h
  · exact key h (by omega)
  · exact raise_apply_zero (-1 / 2) q ▸ key h (by omega)

/-- The legs and the ribbon of the standard form. -/
def standardSet (s m t : ℕ) (k : ℕ → ℕ) (ε : ℝ) (S : FramedTangleB a₃ c₃) : Set Space :=
  lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t (S.height + 2) ε

namespace IsLayered

variable (hS : IsLayered (s + m) n b P Q G U S)

include hS

/-- The standard form built from a framed tangle in layers: its legs, the segments of all layers,
and the legs under the ceiling. -/
theorem mem_standardSet_iff (hk : k m = n) : q ∈ standardSet s (m + 1) t k ε S ↔
    q ∈ lowerLegs s m k ε ∨ (q 2 ≤ 1 ∧ raise (-1 / 2) q ∈ legs (s + m) n ε) ∨
      ((q 0 ∈ P ∨ q 0 ∈ footPlaces (2 * (s + m) + (!b).toNat) n) ∧ |q 1| ≤ ε ∧
        q 2 - 1 ∈ Icc 0 (1 / 4)) ∨
      (q 0 - ((2 * (s + m) + b.toNat : ℕ) + 9 / 32), q 1, q 2 - 1) ∈ segments ε G.framing ∨
      (q 0 ∈ Q ∧ |q 1| ≤ ε ∧ q 2 - 1 - 1 / 4 ∈ Icc 0 1) ∨
      (q 0, q 1, q 2 - 1 - 1 / 4 - 1) ∈ segments ε U.framing ∨
        q ∈ upperLegs t (U.height + 13 / 4) ε := by
  rw [standardSet, mem_union, mem_union, mem_lowerLegs_add_one, mem_image_raise_ribbon,
    hS.mem_segments_iff, hk, show S.height + 2 = U.height + 13 / 4 by rw [hS.height_eq]; ring]
  simp only [or_assoc]

variable (hk : k m = n) (hP : ∀ y ∈ P, y < 2 * (s + m : ℕ))
  (hQ : ∀ y, y ∈ Q ↔ y ∈ P ∨ y ∈ footPlaces (2 * (s + m) + b.toNat) n' ∨
    y ∈ footPlaces (2 * (s + m) + (!b).toNat) n)
  (hG : ∀ p ∈ segments ε G.framing, |p.1 - 7 / 32| < 7 / 32 ∧ p.2.2 ∈ Icc 0 (1 / 4))
  (hU : ∀ p ∈ segments ε U.framing, 0 ≤ p.2.2)

include hk hP hQ hG hU

/-- The standard form over a foot of the last handle. -/
theorem legPoint_mem_iff (hx : |x.1| < 1 / 4) (hz : z ∈ Ioo 0 1) :
    legPoint (s + m) (1 / 2) c x z ∈ standardSet s (m + 1) t k ε S ↔
      (z ≤ 1 / 2 ∧ x ∈ legSection n ε) ∨ ((1 / 2 ≤ z ∧ z ≤ 3 / 4) ∧ (!b) = c ∧ x ∈ legSection n ε) ∨
      (b = c ∧ (7 / 32 + (if b then -1 else 1) * x.1, x.2, z - 1 / 2) ∈ segments ε G.framing) ∨
      (3 / 4 ≤ z ∧ (b = c ∧ x ∈ legSection n' ε ∨ (!b) = c ∧ x ∈ legSection n ε)) := by
  obtain ⟨hz0, hz1⟩ := hz
  have h0 := abs_lt.1 (abs_foot_mul_lt c hx hz0)
  have h2 : (2 * (s + m : ℕ) : ℝ) ≤ (2 * (s + m) + c.toNat : ℕ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) c.toNat]
  have h1 : 2 * (s + m : ℕ) ≤ legPoint (s + m) (1 / 2) c x z 0 := by
    rw [legPoint_apply_zero]
    linarith
  have e1 : legPoint (s + m) (1 / 2) c x z ∉ lowerLegs s m k ε := fun h =>
    (lt_of_mem_lowerLegs h).not_ge h1
  have e2 : legPoint (s + m) (1 / 2) c x z 0 ∉ P := fun h => (hP _ h).not_ge h1
  have e3 : (legPoint (s + m) (1 / 2) c x z 0, legPoint (s + m) (1 / 2) c x z 1,
      legPoint (s + m) (1 / 2) c x z 2 - 1 - 1 / 4 - 1) ∉ segments ε U.framing := fun h => by
    have := hU _ h
    simp only [legPoint_apply_two] at this
    linarith
  have e4 : legPoint (s + m) (1 / 2) c x z ∉ upperLegs t (U.height + 13 / 4) ε := fun h => by
    have := h.1
    rw [legPoint_apply_two] at this
    linarith [U.height_pos]
  rw [hS.mem_standardSet_iff hk, legPoint_mem_legs_iff hx hz0, or_iff_right e1, hQ, or_iff_right e2,
    or_iff_right e2, or_iff_left e4, or_iff_left e3, ← and_assoc, ← and_assoc, or_and_right]
  simp only [legPoint_apply_two]
  refine or_congr (and_congr_left' ?_) (or_congr ?_ (or_congr ?_ ?_))
  · constructor <;> intro <;> linarith
  · rw [and_comm]
    refine (and_congr_left' ?_).trans (and_congr_right fun h =>
      legPoint_mem_footPlaces_iff hx (by linarith [h.1]))
    rw [mem_Icc]
    constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
  · have key : 1 / 2 ≤ z → b = c → (legPoint (s + m) (1 / 2) c x z 0 -
        ((2 * (s + m) + b.toNat : ℕ) + 9 / 32), legPoint (s + m) (1 / 2) c x z 1, 1 / 2 + z - 1) =
          (7 / 32 + (if b then -1 else 1) * x.1, x.2, z - 1 / 2) := by
      rintro h3 rfl
      rw [legPoint_apply_zero, legPoint_apply_one, spread_of_ge (by linarith), mul_one, mul_one]
      refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp only <;> ring
    constructor
    · intro h
      obtain ⟨h3, h4, -⟩ := hG _ h
      have h5 : 1 / 2 ≤ z := by linarith
      have h6 : b = c := eq_of_legPoint hx hz0 (h3.trans (by norm_num)) (by ring)
      exact ⟨h6, key h5 h6 ▸ h⟩
    · rintro ⟨h6, h⟩
      have h5 : 1 / 2 ≤ z := by linarith [(hG _ h).2.1]
      exact key h5 h6 ▸ h
  · rw [and_comm]
    refine (and_congr_left' ?_).trans (and_congr_right fun h => or_congr
      (legPoint_mem_footPlaces_iff hx (by linarith)) (legPoint_mem_footPlaces_iff hx (by linarith)))
    rw [mem_Icc]
    constructor
    · rintro ⟨h3, h4⟩
      linarith
    · intro h3
      constructor <;> linarith

/-- The standard form over the foot below the framed tangle `G`. -/
theorem legPoint_mem_iff_self (hx : |x.1| < 1 / 4) (hz : z ∈ Ioo 0 1) :
    legPoint (s + m) (1 / 2) b x z ∈ standardSet s (m + 1) t k ε S ↔
      (z ≤ 1 / 2 ∧ x ∈ legSection n ε) ∨
      (7 / 32 + (if b then -1 else 1) * x.1, x.2, z - 1 / 2) ∈ segments ε G.framing ∨
      (3 / 4 ≤ z ∧ x ∈ legSection n' ε) := by
  rw [hS.legPoint_mem_iff hk hP hQ hG hU hx hz]
  simp

/-- The standard form over the other foot. -/
theorem legPoint_mem_iff_not (hx : |x.1| < 1 / 4) (hz : z ∈ Ioo 0 1) :
    legPoint (s + m) (1 / 2) (!b) x z ∈ standardSet s (m + 1) t k ε S ↔ x ∈ legSection n ε := by
  rw [hS.legPoint_mem_iff hk hP hQ hG hU hx hz]
  have h : z ≤ 1 / 2 ∨ (1 / 2 ≤ z ∧ z ≤ 3 / 4) ∨ 3 / 4 ≤ z := by
    rcases le_total z (1 / 2) with h | h
    · exact Or.inl h
    · exact Or.inr ((le_total z (3 / 4)).imp_left fun h' => ⟨h, h'⟩)
  simp only [Bool.eq_not_self, false_and, true_and, false_or, ← or_and_right, h]

omit hP hQ hU in
/-- The standard form off the columns over the feet of the last handle. -/
theorem mem_iff_of_forall_ne (h : ∀ (c : Bool) (x : ℝ × ℝ), |x.1| < 1 / 4 → ∀ z ∈ Ioo 0 1,
    legPoint (s + m) (1 / 2) c x z ≠ q) : q ∈ standardSet s (m + 1) t k ε S ↔
      q ∈ lowerLegs s m k ε ∨ (q 0 ∈ P ∧ |q 1| ≤ ε ∧ q 2 - 1 ∈ Icc 0 (1 / 4)) ∨
      (q 0 ∈ Q ∧ |q 1| ≤ ε ∧ q 2 - 1 - 1 / 4 ∈ Icc 0 1) ∨
      (q 0, q 1, q 2 - 1 - 1 / 4 - 1) ∈ segments ε U.framing ∨
        q ∈ upperLegs t (U.height + 13 / 4) ε := by
  have key (c : Bool) (h1 : 0 < q 2 - 1 / 2) (h2 : q 2 - 1 / 2 < 1) :
      ¬ |q 0 - ((2 * (s + m) + c.toNat : ℕ) + 1 / 2)| < 1 / 4 * spread (q 2 - 1 / 2) := fun h3 => by
    obtain ⟨x, hx, e⟩ := exists_legPoint_eq h1 h3
    exact h c x hx _ ⟨h1, h2⟩ e
  have key' (c : Bool) (h1 : q 2 - 1 ∈ Icc 0 (1 / 4)) :
      ¬ |q 0 - ((2 * (s + m) + c.toNat : ℕ) + 1 / 2)| < 1 / 4 := fun h3 => by
    refine key c (by linarith [h1.1]) (by linarith [h1.2]) ?_
    rwa [spread_of_ge (by linarith [h1.1]), mul_one]
  have e1 : ¬ (q 2 ≤ 1 ∧ raise (-1 / 2) q ∈ legs (s + m) n ε) := by
    rintro ⟨h1, h2⟩
    obtain ⟨j, c, h3, -, h4⟩ := mem_legs_iff.1 h2
    have e : raise (-1 / 2) q 2 = q 2 - 1 / 2 := by
      rw [raise_apply_two]
      ring
    rw [e] at h3 h4
    rw [raise_apply_zero] at h4
    refine key c h3 (by linarith) ?_
    have h5 := abs_offset_lt j.2
    have h6 := spread_pos h3
    rw [h4, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos h6]
    have h7 : |(if c then -1 else 1 : ℝ)| = 1 := by cases c <;> simp
    rw [h7, one_mul]
    exact mul_lt_mul_of_pos_right (by linarith) h6
  have e2 : ¬ (q 0 ∈ footPlaces (2 * (s + m) + (!b).toNat) n ∧ |q 1| ≤ ε ∧
      q 2 - 1 ∈ Icc 0 (1 / 4)) := by
    rintro ⟨h1, -, h2⟩
    obtain ⟨j, hj, h3⟩ := mem_footPlaces.1 h1
    refine key' (!b) h2 ?_
    rw [h3, add_sub_cancel_left]
    exact (abs_offset_lt hj).trans (by norm_num)
  have e3 : (q 0 - ((2 * (s + m) + b.toNat : ℕ) + 9 / 32), q 1, q 2 - 1) ∉
      segments ε G.framing := fun h1 => by
    obtain ⟨h2, h3⟩ := hG _ h1
    refine key' b h3 ((lt_of_eq_of_lt ?_ h2).trans (by norm_num))
    congr 1
    ring
  rw [hS.mem_standardSet_iff hk, or_iff_right e1, or_and_right, or_iff_left e2, or_iff_right e3]

end IsLayered

/-- Thin segments lie in the box of a framed tangle. -/
theorem IsThin.segments_mem_box (h : IsThin ε S) (hp : p ∈ segments ε S.framing) :
    0 < p.1 ∧ p.1 < S.width ∧ |p.2.1| < 1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ S.height :=
  h.mem_box !₂[p.1, p.2.1, p.2.2] hp

/-- The columns up to the height `1` over the feet of the last standing handle are free of other
feet. -/
theorem isFreeAbove_standing {h : ℝ} (hh : 2 < h) :
    (standingBase s (m + 1) t hh).region.IsFreeAbove (s + m) (1 / 2) 1 := fun b p h0 h1 h2 =>
  column_free hh (.inr (.inl (Fin.last m)) : Stand s (m + 1) t) b h0
    (by simpa [Stand.side, Stand.level] using h1)
    (by
      simp only [Stand.side, Stand.level]
      linarith)

/-- A pile that agrees with the strips below and above it. -/
theorem mem_pile_iff {a b : ℝ} {S T : Set (ℝ × ℝ)} {f : Set ((ℝ × ℝ) × ℝ)} {q : (ℝ × ℝ) × ℝ}
    (hab : a ≤ b) (h : q.2 < a → (q ∈ f ↔ q.1 ∈ S)) (h' : b < q.2 → (q ∈ f ↔ q.1 ∈ T)) :
    q ∈ pile a b S f T ↔ q ∈ f := by
  rcases lt_or_ge q.2 a with h1 | h1
  · simp [pile, h1, h1.not_ge, (h1.trans_le hab).not_gt, h h1]
  rcases le_or_gt q.2 b with h2 | h2
  · simp [pile, h1, h2, h1.not_gt, h2.not_gt]
  · simp [pile, h1, h2, h1.not_gt, h2.not_ge, h' h2]

/-- **A framed tangle is pushed through the last standing handle.** -/
theorem exists_isIsotopic_of_isLayered {k' : ℕ → ℕ} {a₄ c₄ : ℕ} {S' : FramedTangleB a₄ c₄}
    (hkk : ∀ i < m, k' i = k i) (hP : ∀ y ∈ P, y < 2 * (s + m : ℕ))
    (hQ : ∀ y, y ∈ Q ↔ y ∈ P ∨ y ∈ footPlaces (2 * (s + m)) (k' m) ∨
      y ∈ footPlaces (2 * (s + m) + 1) (k m))
    (hGw : G.width = 7 / 16) (hGh : G.height = 1 / 4) (hGb : G.HasBlackboardEnds)
    (hUb : U.HasBlackboardEnds) (hS : IsLayered (s + m) (k m) false P Q G U S)
    (hS' : IsLayered (s + m) (k' m) true P Q (G.flip true true) U S')
    (hpl : IsPlaced s t (m + 1) k S) (hpl' : IsPlaced s t (m + 1) k' S') :
    ∃ W W' : Handlebody s t, W.IsBuiltFrom (m + 1) k S ∧ W'.IsBuiltFrom (m + 1) k' S' ∧
      W.IsIsotopic W' := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_isThin hpl.hasBlackboardEnds
  obtain ⟨ε₂, hε₂, h2⟩ := exists_isThin hpl'.hasBlackboardEnds
  obtain ⟨ε₃, hε₃, h3⟩ := exists_isThin hGb
  obtain ⟨ε₄, hε₄, h4⟩ := exists_isThin hUb
  obtain ⟨ε, hε, he⟩ : ∃ ε > 0, (ε ≤ ε₁ ∧ ε ≤ ε₂) ∧ (ε ≤ ε₃ ∧ ε ≤ ε₄) ∧ ε ≤ 1 :=
    ⟨min (min ε₁ ε₂) (min (min ε₃ ε₄) 1), by positivity, by simp, by simp, by simp⟩
  have hthin := h1 ε hε he.1.1
  have hthin' := h2 ε hε he.1.2
  have hG := fun p (hp : p ∈ segments ε G.framing) => (h3 ε hε he.2.1.1).segments_mem_box hp
  have hU := fun p (hp : p ∈ segments ε U.framing) =>
    ((h4 ε hε he.2.1.2).segments_mem_box hp).2.2.2.1
  rw [hGw, hGh] at hG
  have hG1 : ∀ p ∈ segments ε G.framing, |p.1 - 7 / 32| < 7 / 32 ∧ p.2.2 ∈ Icc 0 (1 / 4) :=
    fun p hp => by
      obtain ⟨h5, h6, -, h7⟩ := hG p hp
      exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, h7⟩
  have hG2 : ∀ p ∈ segments ε (G.flip true true).framing,
      |p.1 - 7 / 32| < 7 / 32 ∧ p.2.2 ∈ Icc 0 (1 / 4) := fun p hp => by
    obtain ⟨h5, h6, -, h7, h8⟩ := hG _ (mem_segments_flip.1 hp)
    rw [hGw] at h5 h6
    rw [hGh] at h7 h8
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hh : 2 < S.height + 2 := by linarith [S.height_pos]
  obtain ⟨⟨V, L⟩, hW, htr⟩ := hpl.exists_isBuiltFrom hthin
  obtain rfl : V = standingBase s (m + 1) t hh := by
    obtain ⟨v, _, H, _, _⟩ := V
    obtain rfl : v = S.height + 2 := hW.height_eq
    obtain rfl : H = standingFeet s (m + 1) := hW.handles_eq
    rfl
  have hhS : S'.height = S.height := by rw [hS.height_eq, hS'.height_eq]
  have hQ' : ∀ y, y ∈ Q ↔ y ∈ P ∨ y ∈ footPlaces (2 * (s + m) + 1) (k m) ∨
      y ∈ footPlaces (2 * (s + m)) (k' m) := fun y => (hQ y).trans (or_congr_right or_comm)
  have htr1 : ∀ q ∈ (standingBase s (m + 1) t hh).region.outside,
      q ∈ (standingBase s (m + 1) t hh).region.trace L ↔ q ∈ standardSet s (m + 1) t k ε S :=
    fun q hq => (Set.ext_iff.1 htr q).trans (and_iff_right hq)
  have hsec (n : ℕ) : legSection n ε ⊆ Icc (-(7 / 32)) (7 / 32) ×ˢ Icc (-1) 1 := by
    rintro x ⟨h5, j, hj, h6⟩
    have h7 := abs_lt.1 (h6 ▸ abs_offset_lt hj)
    have h8 := abs_le.1 (h5.trans he.2.2)
    exact ⟨⟨by linarith, by linarith⟩, h8⟩
  obtain ⟨f, hf⟩ : ∃ f : Set ((ℝ × ℝ) × ℝ), ∀ q, q ∈ f ↔
      (q.2 ≤ 1 / 2 ∧ q.1 ∈ legSection (k m) ε) ∨
      (7 / 32 + q.1.1, q.1.2, q.2 - 1 / 2) ∈ segments ε G.framing ∨
      (3 / 4 ≤ q.2 ∧ q.1 ∈ legSection (k' m) ε) := ⟨{q | _}, fun _ => Iff.rfl⟩
  have hG3 : ∀ {x : ℝ × ℝ} {z : ℝ}, (7 / 32 + x.1, x.2, z) ∈ segments ε G.framing →
      0 ≤ z ∧ z ≤ 1 / 4 := fun h => (hG1 _ h).2
  have hfK : ∀ q ∈ f, q.1 ∈ Icc (-(7 / 32) : ℝ) (7 / 32) ×ˢ Icc (-1 : ℝ) 1 := by
    intro q hq
    obtain ⟨-, h⟩ | h | ⟨-, h⟩ := (hf q).1 hq
    · exact hsec _ h
    · obtain ⟨h5, h6, h7, -⟩ := hG _ h
      rw [abs_lt] at h7
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · exact hsec _ h
  have hf0 : ∀ x : ℝ × ℝ, ∀ z < 9 / 20, (x, z) ∈ f ↔ x ∈ legSection (k m) ε := fun x z hz => by
    rw [hf, or_iff_left, and_iff_right (by linarith)]
    rintro (h | h)
    · linarith [(hG3 h).1]
    · linarith [h.1]
  have hf1 : ∀ x : ℝ × ℝ, ∀ z > 4 / 5, (x, z) ∈ f ↔ x ∈ legSection (k' m) ε := fun x z hz => by
    rw [hf, ← or_assoc, or_iff_right, and_iff_right (by linarith)]
    rintro (h | h)
    · linarith [h.1]
    · linarith [(hG3 h).2]
  have hleft : (standingBase s (m + 1) t hh).region.IsDrawnOver (s + m) (1 / 2) 1 false L
      (pile (9 / 20) (4 / 5) (legSection (k m) ε) f (legSection (k' m) ε)) := by
    intro x hx z hz hq
    rw [htr1 _ hq, hS.legPoint_mem_iff_self rfl hP hQ hG1 hU hx hz,
      mem_pile_iff (by norm_num) (hf0 x z) (hf1 x z), hf]
    simp
  obtain ⟨L', hL, h5, h6, h7⟩ := exists_push (mem_feet_iff.2 ⟨.inr (.inl (Fin.last m)), rfl⟩)
    (isFreeAbove_standing hh) (isCompact_Icc.prod isCompact_Icc)
    (fun x hx => by
      rw [abs_lt]
      constructor <;> linarith [hx.1.1, hx.1.2]) le_rfl (by norm_num) (by norm_num)
    (hsec _) (hsec _) hfK L hleft fun x hx z hz hq =>
      (htr1 _ hq).trans (hS.legPoint_mem_iff_not rfl hP hQ hG1 hU hx hz)
  have key : ∀ q ∈ (standingBase s (m + 1) t hh).region.outside,
      q ∈ (standingBase s (m + 1) t hh).region.trace L' ↔ q ∈ standardSet s (m + 1) t k' ε S' := by
    intro q hq
    by_cases hoff : ∃ c, ∃ x : ℝ × ℝ, |x.1| < 1 / 4 ∧ ∃ z ∈ Ioo 0 1,
        legPoint (s + m) (1 / 2) c x z = q
    · obtain ⟨c, x, hx, z, hz, rfl⟩ := hoff
      cases c
      · exact (h5 x hx z hz hq).trans (hS'.legPoint_mem_iff_not rfl hP hQ' hG2 hU hx hz).symm
      · have e1 : 9 / 20 + 4 / 5 - z ≤ 1 / 2 ↔ 3 / 4 ≤ z := by constructor <;> intro <;> linarith
        have e2 : 3 / 4 ≤ 9 / 20 + 4 / 5 - z ↔ z ≤ 1 / 2 := by constructor <;> intro <;> linarith
        have e3 : (7 / 32 + x.1, x.2, 9 / 20 + 4 / 5 - z - 1 / 2) =
            (G.width - (7 / 32 + -1 * x.1), x.2, G.height - (z - 1 / 2)) := by
          rw [hGw, hGh]
          refine Prod.ext ?_ (Prod.ext rfl ?_) <;> simp only <;> ring
        rw [h6 x hx z hz hq, hS'.legPoint_mem_iff_self rfl hP hQ' hG2 hU hx hz,
          mem_pile_iff (f := {q | (q.1, 9 / 20 + 4 / 5 - q.2) ∈ f}) (by norm_num)
            (fun h => hf1 x _ (by simp only at h; linarith))
            (fun h => hf0 x _ (by simp only at h; linarith)), mem_ofPred_eq, hf, mem_segments_flip]
        simp only [e1, e2, e3, if_true]
        tauto
    · push Not at hoff
      rw [h7 q hoff, htr1 q hq, hS.mem_iff_of_forall_ne rfl hG1 hoff,
        hS'.mem_iff_of_forall_ne rfl hG2 hoff, lowerLegs_congr hkk]
  exact ⟨⟨standingBase s (m + 1) t hh, L⟩, ⟨standingBase s (m + 1) t hh, L'⟩, hW,
    ⟨hpl', by rw [hhS]; rfl, rfl, ε, hthin', Set.ext fun q => ⟨fun hq => ⟨hq.1, by
      have := (key q hq.1).1 hq
      rwa [standardSet, hhS] at this⟩, fun hq => (key q hq.1).2 (by
        rw [standardSet, hhS]
        exact hq.2)⟩⟩, Or.inr ⟨L', hL, rfl⟩⟩

end FurtherNotions.RelativeHandlebody

end
