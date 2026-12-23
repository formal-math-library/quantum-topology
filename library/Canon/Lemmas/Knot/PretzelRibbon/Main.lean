/-
The pretzel knots `P(p, q, r)` with two opposite parameters are ribbon.
-/
import Canon.Knot.Pretzel
import Canon.Knot.SliceKnot
import Canon.Lemmas.Diagram.SlotMarking
import Canon.Lemmas.Knot.DiagramUnique
import Canon.Lemmas.Knot.PretzelRibbon.DoublePoints
import Canon.Lemmas.Knot.PretzelRibbon.Table
import Canon.Lemmas.Knot.SliceRibbon.PretzelSymmetry

/-!
# Pretzel knots with two opposite odd parameters are ribbon

For odd `p` and `r ≠ 0` of either parity the turned curve of `k = |p|`, the sign of `p` and `r` has
the diagram `pretzel [p, r, -p]`, and it bounds a ribbon disc; rotating the parameters gives the
other cases.

## Main results

* `Knot.PretzelRibbon.exists_isDiagramOf_of_eq_turnedCurve`: the diagram of the turned curve.
* `Knot.isRibbonKnot_of_isPretzel_neg`: `P(p, r, -p)` is ribbon for odd `p` and `r ≠ 0`.
* `Knot.isRibbonKnot_of_isPretzel_of_add_eq_zero`: `P(p, q, r)` is ribbon when two of its odd
  parameters are opposite.
* `Knot.isSlice_of_ribbon`: ribbon knots are slice.
* `Knot.isSlice_of_isPretzel_three_neg_three_neg_eight`: `P(3, -3, -8)` is slice.
-/

open Real Set
open scoped Manifold ContDiff

noncomputable section

namespace Knot.PretzelRibbon

variable {k n : ℕ} {s : ℝ} {r p : ℤ}

/-- The parameter of the plane curve at the passage with a given number on its half. -/
def passAngle (k n i : ℕ) : ℝ :=
  if i < k then crossAngle k i
  else if i < k + n then midAngle k n (i - k) else crossAngle k (i - (k + n) : ℕ) + 2 * π

/-- The parameter of the knot at a passage. -/
def passPoint (k n : ℕ) (x : Bool × ℕ) : ℝ := circlePoint k x.1 (passAngle k n x.2)

/-- The passage with a given place in the order of the knot. -/
def unslot (k n i : ℕ) : Bool × ℕ :=
  if i < 2 * k + n then (true, i) else (false, 2 * (2 * k + n) - 1 - i)

theorem unslot_slotAt {x : Bool × ℕ} (hx : x.2 < 2 * k + n) : unslot k n (slotAt k n x) = x := by
  obtain ⟨h, i⟩ := x
  simp only at hx
  cases h
  · simp (disch := omega) [slotAt, unslot, if_neg]
    omega
  · simp [slotAt, unslot, hx]

theorem passAngle_left {j : ℕ} (hj : j < k) : passAngle k n j = crossAngle k j := if_pos hj

theorem passAngle_middle {i : ℕ} (hi : i < n) : passAngle k n (k + i) = midAngle k n i := by
  rw [passAngle, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem passAngle_right (j : ℕ) : passAngle k n (k + n + j) = crossAngle k j + 2 * π := by
  rw [passAngle, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

theorem passAngle_mem (hk : 0 < k) {i : ℕ} (hi : i < 2 * k + n) :
    passAngle k n i ∈ Ioo (eps k) (4 * π - eps k) := by
  rcases lt_or_ge i k with h | h
  · rw [passAngle_left h]
    exact (crossAngle_mem hk h).1
  rcases lt_or_ge i (k + n) with h' | h'
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [passAngle_middle (by omega)]
    exact midAngle_mem hk (by omega)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h'
    rw [passAngle_right]
    exact (crossAngle_mem hk (by omega)).2.1

/-- The passages of a half come in the order of their numbers. -/
theorem passAngle_lt (hk : 0 < k) {i i' : ℕ} (hi : i' < 2 * k + n) (h : i < i') :
    passAngle k n i < passAngle k n i' := by
  have hpi := pi_pos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hcross : ∀ {a b : ℕ}, a < b → crossAngle k a < crossAngle k b := fun {a b} hab => by
    have : (a : ℝ) < b := by exact_mod_cast hab
    simp only [crossAngle, Int.cast_natCast]
    gcongr
  have hbd : ∀ {a}, a < k →
      crossAngle k a < 2 * π - eta k ∧ 2 * π + eta k < crossAngle k a + 2 * π :=
    fun {a} ha => by
      obtain ⟨h1, h2⟩ := crossAngle_bounds hk ha
      have := two_mul_eta_lt_pi_div hk
      have := eta_pos (k := k)
      exact ⟨by linarith, by linarith⟩
  have hmid : ∀ {a}, a < n → 2 * π - eta k < midAngle k n a ∧ midAngle k n a < 2 * π + eta k :=
    fun {a} ha => by
      have := abs_lt.1 (abs_midAngle_sub_lt hk ha)
      exact ⟨by linarith, by linarith⟩
  have hp := eta_pos (k := k)
  rcases lt_or_ge i' k with h1 | h1
  · rw [passAngle_left (h.trans h1), passAngle_left h1]
    exact hcross h
  rcases lt_or_ge i' (k + n) with h2 | h2
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [passAngle_middle (by omega)]
    rcases lt_or_ge i k with h3 | h3
    · rw [passAngle_left h3]
      linarith [(hbd h3).1, (hmid (show b < n by omega)).1]
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h3
      rw [passAngle_middle (by omega)]
      exact midAngle_lt hk (by omega) (by omega)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [passAngle_right]
  have hb := (hbd (show b < k by omega)).2
  rcases lt_or_ge i k with h3 | h3
  · rw [passAngle_left h3]
    linarith [(hbd h3).1]
  rcases lt_or_ge i (k + n) with h4 | h4
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h3
    rw [passAngle_middle (by omega)]
    linarith [(hmid (show a < n by omega)).2]
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h4
    rw [passAngle_right]
    linarith [hcross (show a < b by omega)]

theorem circlePoint_bounds (hk : 0 < k) {t : ℝ} (ht : t ∈ Ioo (eps k) (4 * π - eps k)) :
    circlePoint k true t ∈ Ioo 0 π ∧ circlePoint k false t ∈ Ioo π (2 * π) := by
  obtain ⟨h1, h2⟩ := arccos_ratio_mem hk ht
  simp only [circlePoint, if_true, Bool.false_eq_true, if_false]
  exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩

/-- The places are passed in their order. -/
theorem strictMono_passPoint (hk : 0 < k) :
    StrictMono fun i : Fin (2 * (2 * k + n)) => passPoint k n (unslot k n i) := by
  intro i i' hii
  have hlt : (i : ℕ) < i' := hii
  have hi := i'.isLt
  have hmono : ∀ {a b : ℕ}, b < 2 * k + n → a < b →
      arccos (cos (passAngle k n a / 4) / cutRoot k) <
        arccos (cos (passAngle k n b / 4) / cutRoot k) := fun {a b} hb hab => by
    have ha := passAngle_mem (n := n) hk (hab.trans hb)
    have hb' := passAngle_mem (n := n) hk hb
    refine strictAntiOn_arccos (Ioo_subset_Icc_self (abs_ratio_lt hk hb'))
      (Ioo_subset_Icc_self (abs_ratio_lt hk ha)) ?_
    exact div_lt_div_of_pos_right (cos_lt_cos_of_nonneg_of_le_pi
      (by linarith [ha.1, eps_pos (k := k)]) (by linarith [hb'.2, eps_pos (k := k)])
      (by linarith [passAngle_lt (n := n) hk hb hab])) (cutRoot_pos hk)
  show passPoint k n (unslot k n i) < passPoint k n (unslot k n i')
  unfold unslot
  by_cases h1 : (i : ℕ) < 2 * k + n <;> by_cases h2 : (i' : ℕ) < 2 * k + n
  · rw [if_pos h1, if_pos h2]
    simp only [passPoint, circlePoint, if_true]
    exact hmono h2 hlt
  · rw [if_pos h1, if_neg h2]
    exact (circlePoint_bounds hk (passAngle_mem hk h1)).1.2.trans
      (circlePoint_bounds hk
        (passAngle_mem hk (show 2 * (2 * k + n) - 1 - (i' : ℕ) < _ by omega))).2.1
  · omega
  · rw [if_neg h1, if_neg h2]
    simp only [passPoint, circlePoint, Bool.false_eq_true, if_false]
    linarith [hmono (show 2 * (2 * k + n) - 1 - (i : ℕ) < 2 * k + n by omega)
      (show 2 * (2 * k + n) - 1 - (i' : ℕ) < 2 * (2 * k + n) - 1 - (i : ℕ) by omega)]

/-- The overcrossing bit of a crossing of `pretzel [p, r, -p]`. -/
def overBit (p r : ℤ) (c : ℕ) : Bool :=
  if c < p.natAbs then decide (0 < p)
  else if c < p.natAbs + r.natAbs then decide (0 < r) else decide (0 < -p)

/-- The sign of `p`. -/
def bandSign (p : ℤ) : ℝ := if 0 < p then 1 else -1

/-- The sign of the depth of the turned curve with the diagram of `P(p, r, -p)`. -/
def twistSign (p r : ℤ) : ℝ := -((-1 : ℝ) ^ r * bandSign p)

theorem twistSign_ne_zero (p r : ℤ) : twistSign p r ≠ 0 :=
  neg_ne_zero.2 (mul_ne_zero (zpow_ne_zero r (by norm_num)) (by
    unfold bandSign
    split_ifs <;> norm_num))

theorem planarDet_swap (u v : ℝ) : planarDet k s r v u = -planarDet k s r u v := by
  unfold planarDet
  ring

theorem neg_one_pow_of_mod {j c : ℕ} (h : j % 2 = c % 2) : (-1 : ℝ) ^ j = (-1) ^ c := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

set_option maxHeartbeats 1600000 in
-- twenty-four cases of parities and signs, each a simplification
/-- What the two passages through a crossing of the code do. -/
theorem crossing_spec (hp : Odd p) {c : ℕ} (hc : c < 2 * p.natAbs + r.natAbs) :
    across p.natAbs (twistSign p r) r
          (passPoint p.natAbs r.natAbs (passage p.natAbs r.natAbs c false)) =
        across p.natAbs (twistSign p r) r
          (passPoint p.natAbs r.natAbs (passage p.natAbs r.natAbs c true)) ∧
      upward p.natAbs (passPoint p.natAbs r.natAbs (passage p.natAbs r.natAbs c false)) =
        upward p.natAbs (passPoint p.natAbs r.natAbs (passage p.natAbs r.natAbs c true)) ∧
      height p.natAbs (twistSign p r) r
          (passPoint p.natAbs r.natAbs (passage p.natAbs r.natAbs c (!overBit p r c))) <
        height p.natAbs (twistSign p r) r
          (passPoint p.natAbs r.natAbs (passage p.natAbs r.natAbs c (overBit p r c))) ∧
      0 < (if outAt p.natAbs r.natAbs (c, 0) = outAt p.natAbs r.natAbs (c, 1) then (1 : ℝ)
          else -1) *
        planarDet p.natAbs (twistSign p r) r
          (passPoint p.natAbs r.natAbs (passage p.natAbs r.natAbs c false))
          (passPoint p.natAbs r.natAbs (passage p.natAbs r.natAbs c true)) := by
  have hk : Odd p.natAbs := Int.natAbs_odd.2 hp
  set k := p.natAbs with hkdef
  set n := r.natAbs with hndef
  have hk2 := Nat.odd_iff.1 hk
  have hε : ((-1 : ℝ) ^ r = 1 ∧ n % 2 = 0) ∨ ((-1 : ℝ) ^ r = -1 ∧ n % 2 = 1) := by
    rcases Int.even_or_odd r with hr | hr
    · exact Or.inl ⟨hr.neg_one_zpow, Nat.even_iff.1 (Int.natAbs_even.2 hr)⟩
    · exact Or.inr ⟨hr.neg_one_zpow, Nat.odd_iff.1 (Int.natAbs_odd.2 hr)⟩
  rcases lt_or_ge c k with hA | hA
  · -- the left column
    have hj : k - 1 - c < k := by omega
    have hpar : (-1 : ℝ) ^ (k - 1 - c) = (-1) ^ c := neg_one_pow_of_mod (by omega)
    obtain ⟨hW, hZ, hH, hD⟩ :=
      column_crossing (s := twistSign p r) (n := n) hk rfl hj (decide (n % 2 = 1))
    rw [hpar] at hH hD
    rw [← passAngle_right (k := k) (n := n) (k - 1 - c),
      ← passAngle_left (n := n) hj] at hW hZ hH hD
    rcases Nat.mod_two_eq_zero_or_one c with hc2 | hc2 <;>
      [rw [(Nat.even_iff.2 hc2).neg_one_pow] at hH hD;
       rw [(Nat.odd_iff.2 hc2).neg_one_pow] at hH hD] <;>
      rcases hε with ⟨hεr, hn2⟩ | ⟨hεr, hn2⟩ <;>
      by_cases hps : 0 < p <;>
      simp +decide [passage, passPoint, overBit, twistSign, bandSign, outAt, inBand, partnerHalf,
        halfSign,
        hA, hA.not_ge, hc2, hps, hn2, hεr, ← hkdef] at hW hZ hH hD ⊢ <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first | exact hW | exact hW.symm | exact hZ | exact hZ.symm | linarith |
        (rw [planarDet_swap]; linarith)
  rcases lt_or_ge c (k + n) with hB | hB
  · -- the stretch
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hA
    have hi : i < n := by omega
    obtain ⟨hW, hZ, hH, hD⟩ := middle_crossing (s := twistSign p r) (r := r) hk hi rfl
    rw [← passAngle_middle (k := k) hi] at hW hZ hH hD
    have hrpos : 0 < r → ∀ {a : ℝ}, (r : ℝ) * a < 0 → a < 0 := fun h {a} ha => by
      by_contra h'
      have : (0 : ℝ) ≤ r * a := mul_nonneg (by exact_mod_cast h.le) (not_lt.1 h')
      linarith
    have hrneg : ¬0 < r → ∀ {a : ℝ}, (r : ℝ) * a < 0 → 0 < a := fun h {a} ha => by
      by_contra h'
      have : (0 : ℝ) ≤ r * a :=
        mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast not_lt.1 h) (not_lt.1 h')
      linarith
    rw [mul_assoc] at hH
    rcases Nat.mod_two_eq_zero_or_one i with hc2 | hc2 <;>
      [rw [(Nat.even_iff.2 hc2).neg_one_pow] at hH hD;
       rw [(Nat.odd_iff.2 hc2).neg_one_pow] at hH hD] <;>
      by_cases hrs : 0 < r <;>
      (first | have hH' := hrpos hrs hH | have hH' := hrneg hrs hH) <;>
      simp +decide [passage, passPoint, overBit, outAt, inBand, hB, hA.not_gt, hc2, hrs, ← hkdef,
        ← hndef] at hD ⊢ <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first | exact hW | exact hW.symm | exact hZ | exact hZ.symm | linarith |
        (rw [planarDet_swap]; linarith)
  -- the right column
  have hj : k - 1 - (c - (k + n)) < k := by omega
  have hpar : (-1 : ℝ) ^ (k - 1 - (c - (k + n))) = (-1) ^ (c - (k + n)) :=
    neg_one_pow_of_mod (by omega)
  obtain ⟨hW, hZ, hH, hD⟩ :=
    column_crossing (s := twistSign p r) (n := n) hk rfl hj (decide (n % 2 = 0))
  rw [hpar] at hH hD
  rw [← passAngle_right (k := k) (n := n) (k - 1 - (c - (k + n))),
    ← passAngle_left (n := n) hj] at hW hZ hH hD
  have hB' : ¬c < k := by omega
  have hneg : p < 0 ↔ ¬0 < p := by omega
  rcases Nat.mod_two_eq_zero_or_one (c - (k + n)) with hc2 | hc2 <;>
    [rw [(Nat.even_iff.2 hc2).neg_one_pow] at hH hD;
     rw [(Nat.odd_iff.2 hc2).neg_one_pow] at hH hD] <;>
    rcases hε with ⟨hεr, hn2⟩ | ⟨hεr, hn2⟩ <;>
    by_cases hps : 0 < p <;>
    simp +decide [passage, passPoint, overBit, twistSign, bandSign, outAt, inBand, partnerHalf,
      halfSign, hA,
      hB', hB.not_gt, hc2, hps, hneg, hn2, hεr, ← hkdef, ← hndef] at hW hZ hH hD ⊢ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first | exact hW | exact hW.symm | exact hZ | exact hZ.symm | linarith |
      (rw [planarDet_swap]; linarith)

/-- The passages through one double point are those of one crossing of the code. -/
theorem exists_passage (hk : k % 2 = 1) {h h' : Bool} {t t' : ℝ}
    (ht : (∃ i, i < n ∧ t = midAngle k n i ∧ t' = midAngle k n i ∧ h' = !h) ∨
      (∃ j : ℕ, j < k ∧ h' = partnerHalf n h ∧
        ((t = crossAngle k j ∧ t' = crossAngle k j + 2 * π) ∨
          (t = crossAngle k j + 2 * π ∧ t' = crossAngle k j)))) :
    ∃ c b, c < 2 * k + n ∧ passPoint k n (passage k n c b) = circlePoint k h t ∧
      passPoint k n (passage k n c (!b)) = circlePoint k h' t' := by
  -- the crossing with the passage of `crossAngle k j` on the side `h`
  have key : ∀ {j : ℕ} (h : Bool), j < k → ∃ c b, c < 2 * k + n ∧
      passPoint k n (passage k n c b) = circlePoint k h (crossAngle k j) ∧
      passPoint k n (passage k n c (!b)) =
        circlePoint k (partnerHalf n h) (crossAngle k j + 2 * π) := by
    intro j h hj
    have e : k - 1 - (k - 1 - j) = j := by omega
    have e' : k - 1 - j < k := by omega
    have e'' : ¬k + n + (k - 1 - j) < k := by omega
    cases h
    · refine ⟨k - 1 - j, !decide ((k - 1 - j) % 2 = 0), by omega, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one (k - 1 - j) with h2 | h2 <;>
        rcases Nat.mod_two_eq_zero_or_one n with h3 | h3 <;>
        simp [passage, passPoint, partnerHalf, e', h2, h3, e, passAngle_left hj, passAngle_right]
    · refine ⟨k + n + (k - 1 - j), decide ((k - 1 - j) % 2 = 0), by omega, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one (k - 1 - j) with h2 | h2 <;>
        rcases Nat.mod_two_eq_zero_or_one n with h3 | h3 <;>
        simp [passage, passPoint, partnerHalf, e'', h2, h3, e, passAngle_left hj, passAngle_right]
  rcases ht with ⟨i, hi, rfl, rfl, rfl⟩ | ⟨j, hj, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · refine ⟨k + i, if h then !decide (i % 2 = 0) else decide (i % 2 = 0), by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one i with h2 | h2 <;> cases h <;>
      simp (disch := omega) [passage, passPoint, hi, h2, passAngle_middle]
  · exact key h hj
  · obtain ⟨c, b, hc, h1, h2⟩ := key (partnerHalf n h) hj
    rw [partnerHalf_partnerHalf] at h2
    exact ⟨c, !b, hc, h2, by rw [Bool.not_not]; exact h1⟩

theorem isOddDart_add_two : ∀ i : ZMod 4, isOddDart (i + 2) = isOddDart i := by decide

theorem outAt_add_two (k n c : ℕ) (i : ZMod 4) :
    outAt k n (c, i + 2) = !outAt k n (c, i) := by
  obtain rfl | rfl | rfl | rfl := Diagram.PretzelRow.rowDart_cases i <;>
    rcases Nat.mod_two_eq_zero_or_one (inBand k n c) with h | h <;>
    simp +decide [outAt, h]

open Diagram Diagram.PretzelRow in
/-- **The diagram of the turned curve.** -/
theorem exists_isDiagramOf_of_eq_turnedCurve (hp : Odd p) (hr0 : r ≠ 0)
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : ∀ u, K 0 u = turnedCurve p.natAbs (twistSign p r) r u) :
    ∃ o : (Diagram.pretzel [p, r, -p]).Orientation,
      (Diagram.pretzel [p, r, -p]).IsDiagramOf o K := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hk := Int.natAbs_odd.2 hp
  have hk2 := Nat.odd_iff.1 hk
  obtain ⟨hcount, hloops, hedge, hover⟩ := pretzel_three_code hp0 hr0 (neg_ne_zero.2 hp0)
  rw [Int.natAbs_neg] at hcount hedge
  set P := Diagram.pretzel [p, r, -p]
  set k := p.natAbs with hkdef
  set n := r.natAbs with hndef
  have hk0 : 0 < k := hk.pos
  have hn0 : 0 < n := Int.natAbs_pos.2 hr0
  have hN : P.numCrossings = 2 * k + n := by omega
  have hlt : ∀ c : P.Crossing, (c : ℕ) < 2 * k + n := fun c => by have := c.isLt; omega
  -- the arcs
  have hE : ∀ d : P.Dart, ((P.edge d).1.val, (P.edge d).2) = ringEdge k n (d.1.val, d.2) :=
    fun d => Sum.inl_injective
      ((hedge d).trans (closeEdge_eq_ringEdge hk0 hn0 (hlt d.1) d.2))
  let o : P.Orientation :=
    { out := fun d => outAt k n (d.1.val, d.2)
      out_edge := fun d => by
        show outAt k n ((P.edge d).1.val, (P.edge d).2) = _
        rw [hE]
        exact (ringEdge_spec hk2 hn0 (hlt d.1) d.2).2.1
      out_opp := fun d => outAt_add_two k n _ _
      loopDir := fun _ => true }
  -- the places
  let e₀ : P.Crossing × Bool → Fin (2 * (2 * k + n)) := fun x =>
    ⟨slotAt k n (passage k n x.1 x.2), slotAt_passage_lt (hlt x.1) x.2⟩
  have he₀ : Function.Bijective e₀ := by
    refine (Fintype.bijective_iff_injective_and_card e₀).2 ⟨fun x y h => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := slotAt_passage_inj (hlt x.1) (hlt y.1) (congrArg Fin.val h)
      exact Prod.ext (Fin.ext h1) h2
    · simp [hN, mul_comm]
  let e := Equiv.ofBijective e₀ he₀
  have he : ∀ x, e x = e₀ x := fun x => rfl
  let pt : Fin (2 * (2 * k + n)) → ℝ := fun i => passPoint k n (unslot k n i)
  have hpt : ∀ x : P.Crossing × Bool, pt (e x) = passPoint k n (passage k n x.1 x.2) := fun x => by
    show passPoint k n (unslot k n (slotAt k n (passage k n x.1 x.2))) = _
    rw [unslot_slotAt (passage_lt (hlt x.1) x.2)]
  let ovb : P.Crossing → Bool := fun c => overBit p r c
  let τ : Fin (2 * (2 * k + n)) → Fin (2 * (2 * k + n)) := fun i =>
    e ((e.symm i).1, !(e.symm i).2)
  let ov : Fin (2 * (2 * k + n)) → Bool := fun i => (e.symm i).2 == ovb (e.symm i).1
  let sgn : Fin (2 * (2 * k + n)) → Bool := fun i =>
    (outAt k n ((e.symm i).1.val, 0) == outAt k n ((e.symm i).1.val, 1)) != ovb (e.symm i).1
  refine ⟨o, PD.isDiagramOf_of_slots K
    (x := across k (twistSign p r) r) (y := upward k) (z := height k (twistSign p r) r)
    (fun u => (hK u).trans (turnedCurve_eq u))
    (fun u => (differentiable_across hk u).hasDerivAt)
    (fun u => (differentiable_upward hk0 u).hasDerivAt)
    (fun u => ?_) (p := pt) (strictMono_passPoint hk0) (fun i j => ?_) (τ := τ)
    (fun i => by simp [τ])
    (fun u v hx hy hne => ?_) (ov := ov) (sgn := sgn) (fun i => ?_) (fun i => by simp [τ, sgn])
    (fun i _ => ?_) (fun i hi => ?_) (fun i hi => ?_)
    (slot := fun d => e (d.1, isOddDart d.2)) (fun d => ?_) (fun c => ?_) (fun c => ?_)
    (fun c => ?_) (fun c c' h => ?_) (fun i => ?_) (fun d hd => ?_) hloops (by omega)⟩
  · exact turnedCurve_immersion hk u
  · have hb : ∀ i : Fin (2 * (2 * k + n)), pt i ∈ Ioo 0 (2 * π) := fun i => by
      obtain ⟨⟨c, b⟩, rfl⟩ := e.surjective i
      rw [hpt, passPoint]
      obtain ⟨h1, h2⟩ := circlePoint_bounds hk0
        (passAngle_mem (n := n) hk0 (passage_lt (hlt c) b))
      cases (passage k n c b).1
      · exact ⟨by linarith [h2.1, pi_pos], h2.2⟩
      · exact ⟨h1.1, by linarith [h1.2, pi_pos]⟩
    linarith [(hb i).2, (hb j).1]
  · obtain ⟨h, h', t, t', hcase, hu, hv⟩ := doublePoint_cases hk hr0 hndef.symm hx hy hne
    obtain ⟨c, b, hc, e1, e2⟩ := exists_passage hk2 hcase
    refine ⟨e (⟨c, by omega⟩, b), ?_, ?_⟩
    · rw [hpt, e1]
      exact hu
    · simp only [τ, Equiv.symm_apply_apply]
      rw [hpt, e2]
      exact hv
  · simp only [τ, ov, Equiv.symm_apply_apply]
    cases (e.symm i).2 <;> cases ovb (e.symm i).1 <;> rfl
  · obtain ⟨⟨c, b⟩, rfl⟩ := e.surjective i
    simp only [τ, Equiv.symm_apply_apply]
    rw [hpt, hpt]
    obtain ⟨h1, h2, -⟩ := crossing_spec hp (hlt c)
    cases b
    · exact ⟨h1, h2⟩
    · exact ⟨h1.symm, h2.symm⟩
  · obtain ⟨⟨c, b⟩, rfl⟩ := e.surjective i
    obtain rfl : b = ovb c := by simpa [ov] using hi
    simp only [τ, Equiv.symm_apply_apply]
    rw [hpt, hpt]
    exact (crossing_spec hp (hlt c)).2.2.1
  · obtain ⟨⟨c, b⟩, rfl⟩ := e.surjective i
    obtain rfl : b = ovb c := by simpa [ov] using hi
    simp only [τ, sgn, Equiv.symm_apply_apply]
    rw [hpt, hpt]
    have hd := (crossing_spec hp (hlt c)).2.2.2
    rw [← hkdef, ← hndef] at hd
    have hsw := planarDet_swap (k := k) (s := twistSign p r) (r := r)
      (passPoint k n (passage k n c false)) (passPoint k n (passage k n c true))
    cases hb : ovb c <;> by_cases ho : outAt k n ((c : ℕ), 0) = outAt k n ((c : ℕ), 1) <;>
      simp [planarDet, ho] at hd hsw ⊢ <;> linarith
  · exact congrArg (fun b => e (d.1, b)) (isOddDart_add_two d.2)
  · simp only [τ, Equiv.symm_apply_apply]
    rfl
  · simp only [ov, ovb, Equiv.symm_apply_apply, overBit, hover c, ← hkdef, ← hndef]
    simp [isOddDart]
  · simp +decide [o, ov, sgn, isOddDart]
    cases outAt k n ((c : ℕ), 0) <;> cases outAt k n ((c : ℕ), 1) <;> cases ovb c <;> decide
  · rcases h with h | h
    · exact Fin.ext (congrArg Fin.val (Prod.ext_iff.1 (e.injective h)).1)
    · exact absurd (Prod.ext_iff.1 (e.injective h)).2 (by simp +decide [isOddDart])
  · obtain ⟨⟨c, b⟩, rfl⟩ := e.surjective i
    cases b
    · exact ⟨c, Or.inl rfl⟩
    · exact ⟨c, Or.inr rfl⟩
  · show slotAt k n (passage k n (P.edge d).1.val (isOddDart (P.edge d).2)) = _ ∨ _
    have h := (ringEdge_spec hk2 hn0 (hlt d.1) d.2).2.2 hd
    rw [← hE] at h
    exact h

end Knot.PretzelRibbon

namespace Knot

open PretzelRibbon

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- `P(p, r, -p)` with odd `p` and nonzero `r` is ribbon. -/
theorem isRibbonKnot_of_isPretzel_neg {p r : ℤ} (hp : Odd p) (hr : r ≠ 0)
    (hK : IsPretzel [p, r, -p] K) : IsRibbonKnot K := by
  obtain ⟨K₀, hK₀, hrib⟩ :=
    exists_isRibbonKnot_turnedCurve (Int.natAbs_odd.2 hp) (twistSign_ne_zero p r) r
  obtain ⟨o, ho⟩ := exists_isDiagramOf_of_eq_turnedCurve hp hr hK₀
  obtain ⟨o', ho'⟩ := hK
  rcases ho.toSphere.isotopicB_or_reverse ho' with h | h
  · exact hrib.of_isotopicB h
  · exact isRibbonKnot_reverse.1 (hrib.of_isotopicB h)

/-- **Pretzel knots with two opposite odd parameters are ribbon.** -/
theorem isRibbonKnot_of_isPretzel_of_add_eq_zero {p q r : ℤ} (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (h : p + q = 0 ∨ q + r = 0 ∨ r + p = 0) (hK : IsPretzel [p, q, r] K) : IsRibbonKnot K := by
  rcases h with h | h | h
  · obtain rfl : q = -p := by omega
    refine isRibbonKnot_of_isPretzel_neg (p := -p) (r := r) hp.neg (fun h0 => by simp [h0] at hr) ?_
    rw [neg_neg]
    exact hK.of_isRotated ⟨1, rfl⟩
  · obtain rfl : q = -r := by omega
    exact isRibbonKnot_of_isPretzel_neg hr (fun h0 => by simp [h0] at hp) (hK.of_isRotated ⟨2, rfl⟩)
  · obtain rfl : r = -p := by omega
    exact isRibbonKnot_of_isPretzel_neg hp (fun h0 => by simp [h0] at hq) hK

/-- A ribbon knot is slice: a ribbon disc is a slice surface of genus zero. -/
theorem isSlice_of_ribbon (h : IsRibbonKnot K) : IsSlice K :=
  let ⟨S, hS⟩ := h
  Nat.sInf_eq_zero.2 (Or.inl ⟨S, hS.1⟩)

/-- **`P(3, -3, -8)` is slice**: it is `P(-3, -8, 3)`, which is ribbon. -/
theorem isSlice_of_isPretzel_three_neg_three_neg_eight (hK : IsPretzel [3, -3, -8] K) :
    IsSlice K := by
  have hp : Odd (-3 : ℤ) := ⟨-2, by norm_num⟩
  refine isSlice_of_ribbon (isRibbonKnot_of_isPretzel_neg (r := -8) hp (by norm_num) ?_)
  rw [neg_neg]
  exact hK.of_isRotated ⟨1, rfl⟩

end Knot

end
