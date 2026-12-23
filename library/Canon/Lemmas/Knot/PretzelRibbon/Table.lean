/-
The table of the passages of the symmetric position of `P(p, r, -p)` through its crossings.
-/
import Canon.Lemmas.Knot.PretzelRibbon.Code

/-!
# The passages through the crossings

The code of `pretzel [p, r, -p]` has `2 k + n` crossings, `k = |p|` in each outer band and
`n = |r|` in the middle one.  The turned curve passes through them first along the half where the
first coordinate before the turn is positive, in the order of the parameter `t` of the plane
curve, and then back along the other half.  For odd `n` each crossing of a column joins the two
halves, and for even `n` a column belongs to one half.

## Main definitions

* `Knot.PretzelRibbon.passage`: the half and the number on it of each passage.
* `Knot.PretzelRibbon.ringEdge`: the arcs of the code, written out.

## Main results

* `Knot.PretzelRibbon.ringEdge_spec`: an arc leads from each passage to the next one.
* `Knot.PretzelRibbon.closeEdge_eq_ringEdge`: these are the arcs of the code.
-/

namespace Knot.PretzelRibbon

open Diagram.PretzelRow

variable {k n c : ℕ}

/-- The number of a crossing within its band. -/
def inBand (k n c : ℕ) : ℕ := if c < k then c else if c < k + n then c - k else c - (k + n)

/-- Whether a dart lies on the strand through the darts `1` and `3`. -/
def isOddDart (i : ZMod 4) : Bool := decide (i = 1 ∨ i = 3)

/-- Whether the curve leaves at a dart: the two strands of a band run opposite ways, except in the
columns when `n` is even. -/
def outAt (k n : ℕ) (d : ℕ × ZMod 4) : Bool :=
  if n % 2 = 1 ∨ (k ≤ d.1 ∧ d.1 < k + n) then
    decide ((d.2 = 0 ∨ d.2 = 1) ↔ inBand k n d.1 % 2 = 0)
  else if d.1 < k then decide (d.2 = 0 ∨ d.2 = 3) else decide (d.2 = 1 ∨ d.2 = 2)

/-- The half, and the number on it, of the passage of the strand through a crossing. -/
def passage (k n c : ℕ) (odd : Bool) : Bool × ℕ :=
  if c < k then
    if (odd = true ↔ c % 2 = 0) then (decide (n % 2 = 1), k + n + (k - 1 - c))
    else (false, k - 1 - c)
  else if c < k + n then
    if (odd = true ↔ (c - k) % 2 = 0) then (false, c) else (true, c)
  else
    if (odd = true ↔ (c - (k + n)) % 2 = 0) then (true, k - 1 - (c - (k + n)))
    else (decide (n % 2 = 0), k + n + (k - 1 - (c - (k + n))))

/-- The place of a passage in the order of the knot. -/
def slotAt (k n : ℕ) (x : Bool × ℕ) : ℕ := if x.1 then x.2 else 2 * (2 * k + n) - 1 - x.2

/-- The arcs of the code of `pretzel [p, r, -p]`. -/
def ringEdge (k n : ℕ) : ℕ × ZMod 4 → ℕ × ZMod 4
  | (c, i) =>
    if c < k then
      if i = 0 then (if c + 1 < k then (c + 1, 1) else (2 * k + n - 1, 3))
      else if i = 1 then (if c = 0 then (k + n, 2) else (c - 1, 0))
      else if i = 2 then (if c = 0 then (k, 1) else (c - 1, 3))
      else (if c + 1 < k then (c + 1, 2) else (k + n - 1, 0))
    else if c < k + n then
      if i = 0 then (if c + 1 < k + n then (c + 1, 1) else (k - 1, 3))
      else if i = 1 then (if c = k then (0, 2) else (c - 1, 0))
      else if i = 2 then (if c = k then (k + n, 1) else (c - 1, 3))
      else (if c + 1 < k + n then (c + 1, 2) else (2 * k + n - 1, 0))
    else
      if i = 0 then (if c + 1 < 2 * k + n then (c + 1, 1) else (k + n - 1, 3))
      else if i = 1 then (if c = k + n then (k, 2) else (c - 1, 0))
      else if i = 2 then (if c = k + n then (0, 1) else (c - 1, 3))
      else (if c + 1 < 2 * k + n then (c + 1, 2) else (k - 1, 0))

theorem passage_lt (hc : c < 2 * k + n) (odd : Bool) : (passage k n c odd).2 < 2 * k + n := by
  unfold passage
  split_ifs <;> simp <;> omega

theorem slotAt_passage_lt (hc : c < 2 * k + n) (odd : Bool) :
    slotAt k n (passage k n c odd) < 2 * (2 * k + n) := by
  have := passage_lt (k := k) (n := n) hc odd
  unfold slotAt
  split_ifs <;> omega

/-- The place of a passage, written out. -/
theorem slotAt_passage (odd : Bool) : slotAt k n (passage k n c odd) =
    if c < k then
      (if (odd = true ↔ c % 2 = 0) then
          (if n % 2 = 1 then k + n + (k - 1 - c) else 2 * (2 * k + n) - 1 - (k + n + (k - 1 - c)))
        else 2 * (2 * k + n) - 1 - (k - 1 - c))
    else if c < k + n then
      (if (odd = true ↔ (c - k) % 2 = 0) then 2 * (2 * k + n) - 1 - c else c)
    else if (odd = true ↔ (c - (k + n)) % 2 = 0) then k - 1 - (c - (k + n))
      else if n % 2 = 0 then k + n + (k - 1 - (c - (k + n)))
      else 2 * (2 * k + n) - 1 - (k + n + (k - 1 - (c - (k + n)))) := by
  unfold passage
  split_ifs <;> simp_all [slotAt]

set_option maxHeartbeats 800000 in
-- the pairs of bands and parities, each closed by `omega`
/-- Different passages have different places. -/
theorem slotAt_passage_inj {c' : ℕ} (hc : c < 2 * k + n) (hc' : c' < 2 * k + n) {odd odd' : Bool}
    (h : slotAt k n (passage k n c odd) = slotAt k n (passage k n c' odd')) :
    c = c' ∧ odd = odd' := by
  have hinj : ∀ {x y : Bool × ℕ}, x.2 < 2 * k + n → y.2 < 2 * k + n →
      slotAt k n x = slotAt k n y → x = y := by
    rintro ⟨b, i⟩ ⟨b', i'⟩ hi hi' he
    simp only [slotAt] at hi hi' he
    cases b <;> cases b' <;> simp at he ⊢ <;> omega
  replace h := hinj (passage_lt hc odd) (passage_lt hc' odd') h
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
    cases odd <;> cases odd' <;> simp [passage, hn] at h ⊢ <;>
    split_ifs at h <;> simp at h <;> omega

/-- The place of a passage in the left band. -/
theorem slotAt_passage_left (h : c < k) (odd : Bool) : slotAt k n (passage k n c odd) =
    if (odd = true ↔ c % 2 = 0) then
      (if n % 2 = 1 then k + n + (k - 1 - c) else 2 * (2 * k + n) - 1 - (k + n + (k - 1 - c)))
      else 2 * (2 * k + n) - 1 - (k - 1 - c) := by
  rw [slotAt_passage, if_pos h]

/-- The place of a passage in the middle band. -/
theorem slotAt_passage_middle (h : k ≤ c) (h' : c < k + n) (odd : Bool) :
    slotAt k n (passage k n c odd) =
      if (odd = true ↔ (c - k) % 2 = 0) then 2 * (2 * k + n) - 1 - c else c := by
  rw [slotAt_passage, if_neg h.not_gt, if_pos h']

/-- The place of a passage in the right band. -/
theorem slotAt_passage_right (h : k + n ≤ c) (odd : Bool) : slotAt k n (passage k n c odd) =
    if (odd = true ↔ (c - (k + n)) % 2 = 0) then k - 1 - (c - (k + n))
      else if n % 2 = 0 then k + n + (k - 1 - (c - (k + n)))
      else 2 * (2 * k + n) - 1 - (k + n + (k - 1 - (c - (k + n)))) := by
  rw [slotAt_passage, if_neg (by omega), if_neg h.not_gt]

set_option maxHeartbeats 1600000 in
-- thirty-two cases, each closed by `omega`
/-- An arc of the left band joins a dart at which the curve leaves to one at which it arrives. -/
theorem outAt_ringEdge_left (hk : k % 2 = 1) (hn : 0 < n)
    (hA : c < k) (i : ZMod 4) :
    (ringEdge k n (c, i)).1 < 2 * k + n ∧ outAt k n (ringEdge k n (c, i)) = !outAt k n (c, i) := by
  rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2
  all_goals obtain rfl | rfl | rfl | rfl := rowDart_cases i
  all_goals by_cases h : c + 1 < k <;> by_cases h0 : c = 0
  all_goals simp +decide (disch := omega) [ringEdge, outAt, inBand,
    if_pos, if_neg, hn2, h, h0, hA]
  all_goals (try simp only [← decide_not, decide_eq_decide])
  all_goals omega

set_option maxHeartbeats 1600000 in
-- thirty-two cases, each closed by `omega`
/-- An arc of the left band leads from a passage to the next one. -/
theorem slotAt_ringEdge_left (hk : k % 2 = 1) (hn : 0 < n)
    (hA : c < k) {i : ZMod 4}
    (ho : outAt k n (c, i) = true) :
    slotAt k n (passage k n (ringEdge k n (c, i)).1 (isOddDart (ringEdge k n (c, i)).2)) =
        slotAt k n (passage k n c (isOddDart i)) + 1 ∨
      (slotAt k n (passage k n c (isOddDart i)) + 1 = 2 * (2 * k + n) ∧
        slotAt k n
          (passage k n (ringEdge k n (c, i)).1 (isOddDart (ringEdge k n (c, i)).2)) = 0) := by
  rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2
  all_goals obtain rfl | rfl | rfl | rfl := rowDart_cases i
  all_goals by_cases h : c + 1 < k <;> by_cases h0 : c = 0
  all_goals simp +decide (disch := omega) [ringEdge, outAt, inBand, slotAt_passage_left,
    slotAt_passage_middle, slotAt_passage_right, isOddDart, if_pos, if_neg, hn2, h, h0, hA] at ho ⊢
  all_goals (try split_ifs) <;> omega

set_option maxHeartbeats 1600000 in
-- thirty-two cases, each closed by `omega`
/-- An arc of the middle band joins a dart at which the curve leaves to one at which it arrives. -/
theorem outAt_ringEdge_middle (hk : k % 2 = 1) (hn : 0 < n)
    (hA : k ≤ c) (hB : c < k + n) (i : ZMod 4) :
    (ringEdge k n (c, i)).1 < 2 * k + n ∧ outAt k n (ringEdge k n (c, i)) = !outAt k n (c, i) := by
  rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2
  all_goals obtain rfl | rfl | rfl | rfl := rowDart_cases i
  all_goals by_cases h : c + 1 < k + n <;> by_cases h0 : c = k
  all_goals simp +decide (disch := omega) [ringEdge, outAt, inBand,
    if_pos, if_neg, hn2, h, h0, hA.not_gt, hB]
  all_goals (try simp only [← decide_not, decide_eq_decide])
  all_goals omega

set_option maxHeartbeats 1600000 in
-- thirty-two cases, each closed by `omega`
/-- An arc of the middle band leads from a passage to the next one. -/
theorem slotAt_ringEdge_middle (hk : k % 2 = 1) (hn : 0 < n)
    (hA : k ≤ c) (hB : c < k + n) {i : ZMod 4}
    (ho : outAt k n (c, i) = true) :
    slotAt k n (passage k n (ringEdge k n (c, i)).1 (isOddDart (ringEdge k n (c, i)).2)) =
        slotAt k n (passage k n c (isOddDart i)) + 1 ∨
      (slotAt k n (passage k n c (isOddDart i)) + 1 = 2 * (2 * k + n) ∧
        slotAt k n
          (passage k n (ringEdge k n (c, i)).1 (isOddDart (ringEdge k n (c, i)).2)) = 0) := by
  rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2
  all_goals obtain rfl | rfl | rfl | rfl := rowDart_cases i
  all_goals by_cases h : c + 1 < k + n <;> by_cases h0 : c = k
  all_goals simp +decide (disch := omega) [ringEdge, outAt, inBand, slotAt_passage_left,
    slotAt_passage_middle, slotAt_passage_right, isOddDart, if_pos, if_neg, hn2, h, h0,
    hA.not_gt, hB] at ho ⊢
  all_goals (try split_ifs) <;> omega

set_option maxHeartbeats 1600000 in
-- thirty-two cases, each closed by `omega`
/-- An arc of the right band joins a dart at which the curve leaves to one at which it arrives. -/
theorem outAt_ringEdge_right (hk : k % 2 = 1) (hn : 0 < n)
    (hA : k + n ≤ c) (hc : c < 2 * k + n) (i : ZMod 4) :
    (ringEdge k n (c, i)).1 < 2 * k + n ∧ outAt k n (ringEdge k n (c, i)) = !outAt k n (c, i) := by
  rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2
  all_goals obtain rfl | rfl | rfl | rfl := rowDart_cases i
  all_goals by_cases h : c + 1 < 2 * k + n <;> by_cases h0 : c = k + n
  all_goals simp +decide (disch := omega) [ringEdge, outAt, inBand,
    if_pos, if_neg, hn2, h, h0, hA.not_gt, show ¬c < k by omega]
  all_goals (try simp only [← decide_not, decide_eq_decide])
  all_goals omega

set_option maxHeartbeats 1600000 in
-- thirty-two cases, each closed by `omega`
/-- An arc of the right band leads from a passage to the next one. -/
theorem slotAt_ringEdge_right (hk : k % 2 = 1) (hn : 0 < n)
    (hA : k + n ≤ c) (hc : c < 2 * k + n) {i : ZMod 4}
    (ho : outAt k n (c, i) = true) :
    slotAt k n (passage k n (ringEdge k n (c, i)).1 (isOddDart (ringEdge k n (c, i)).2)) =
        slotAt k n (passage k n c (isOddDart i)) + 1 ∨
      (slotAt k n (passage k n c (isOddDart i)) + 1 = 2 * (2 * k + n) ∧
        slotAt k n
          (passage k n (ringEdge k n (c, i)).1 (isOddDart (ringEdge k n (c, i)).2)) = 0) := by
  rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2
  all_goals obtain rfl | rfl | rfl | rfl := rowDart_cases i
  all_goals by_cases h : c + 1 < 2 * k + n <;> by_cases h0 : c = k + n
  all_goals simp +decide (disch := omega) [ringEdge, outAt, inBand, slotAt_passage_left,
    slotAt_passage_middle, slotAt_passage_right, isOddDart, if_pos, if_neg, hn2, h, h0, hA.not_gt,
    show ¬c < k by omega] at ho ⊢
  all_goals (try split_ifs) <;> omega

/-- An arc leads from a dart at which the curve leaves to the next passage, and back. -/
theorem ringEdge_spec (hk : k % 2 = 1) (hn : 0 < n) (hc : c < 2 * k + n) (i : ZMod 4) :
    (ringEdge k n (c, i)).1 < 2 * k + n ∧ outAt k n (ringEdge k n (c, i)) = !outAt k n (c, i) ∧
      (outAt k n (c, i) = true →
        (slotAt k n (passage k n (ringEdge k n (c, i)).1 (isOddDart (ringEdge k n (c, i)).2)) =
            slotAt k n (passage k n c (isOddDart i)) + 1) ∨
          (slotAt k n (passage k n c (isOddDart i)) + 1 = 2 * (2 * k + n) ∧
            slotAt k n (passage k n (ringEdge k n (c, i)).1
              (isOddDart (ringEdge k n (c, i)).2)) = 0)) := by
  by_cases hA : c < k
  · obtain ⟨h1, h2⟩ := outAt_ringEdge_left hk hn hA i
    exact ⟨h1, h2, slotAt_ringEdge_left hk hn hA⟩
  by_cases hB : c < k + n
  · obtain ⟨h1, h2⟩ := outAt_ringEdge_middle hk hn (not_lt.1 hA) hB i
    exact ⟨h1, h2, slotAt_ringEdge_middle hk hn (not_lt.1 hA) hB⟩
  obtain ⟨h1, h2⟩ := outAt_ringEdge_right hk hn (not_lt.1 hB) hc i
  exact ⟨h1, h2, slotAt_ringEdge_right hk hn (not_lt.1 hB) hc⟩

/-- The arcs written out are those of the closed row. -/
theorem closeEdge_eq_ringEdge (hk : 0 < k) (hn : 0 < n) (hc : c < 2 * k + n) (i : ZMod 4) :
    closeEdge (sumEdge k (bandEdge k) (sumEdge n (bandEdge n) (bandEdge k))) (c, i) =
      Sum.inl (ringEdge k n (c, i)) := by
  have h1 : k ≠ 0 := by omega
  have h2 : n ≠ 0 := by omega
  by_cases hA : c < k
  · by_cases h : c + 1 < k <;> by_cases h0 : c = 0 <;>
      obtain rfl | rfl | rfl | rfl := rowDart_cases i <;>
      simp +decide (disch := omega) [closeEdge, sumEdge, bandEdge, leftPlace, rightPlace,
        shiftPlace, ringEdge, if_pos, if_neg, hA, h, h0, h1, h2] <;> omega
  by_cases hB : c < k + n
  · by_cases h : c + 1 < k + n <;> by_cases h0 : c = k <;>
      obtain rfl | rfl | rfl | rfl := rowDart_cases i <;>
      simp +decide (disch := omega) [closeEdge, sumEdge, bandEdge, leftPlace, rightPlace,
        shiftPlace, ringEdge, if_pos, if_neg, hA, hB, h, h0, h1, h2] <;> omega
  by_cases h : c + 1 < 2 * k + n <;> by_cases h0 : c = k + n <;>
    obtain rfl | rfl | rfl | rfl := rowDart_cases i <;>
    simp +decide (disch := omega) [closeEdge, sumEdge, bandEdge, leftPlace, rightPlace,
      shiftPlace, ringEdge, if_pos, if_neg, hA, hB, h, h0, h1, h2] <;> omega

end Knot.PretzelRibbon
