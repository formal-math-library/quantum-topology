/-
The words of the one bridge braids of Berge's type V.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Arith.Basic
import Canon.Lemmas.Greene.BergeList
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FinCases

/-!
# Braid data of Berge's type V

For `k - 1 = d e` or `k + 1 = d e` with `d = 2 g + 1` the passes of the segment repeat the block
`v = y ^ (e - 1) x`, and the word of the knot is `x v ^ g y ^ (± 1) v ^ (g + 1) x⁻¹`, with the
slope `± (k ∓ 1) d` modulo `k ^ 2`.

## Main results

* `FloerLinks.Greene.SolidTorusBraid.exists_isBraidData_of_isBergeV`: every pair of type V has
  braid data with its slope, up to sign.
-/

open FreeGroup Subgroup

namespace FloerLinks.Greene.SolidTorusBraid

namespace TypeV

/-- The inner pass. -/
abbrev xPass : FreeGroup (Fin 2) := of 0

/-- The outer pass. -/
abbrev yPass : FreeGroup (Fin 2) := of 1

variable {w n : ℕ} {a : ℤ}

/-- The residues repeat with the period. -/
theorem residue_period (hn : 0 < n) (i : ℕ) : residue a n (n + i) = residue a n i := by
  obtain ⟨h₂, h₃⟩ := residue_mem hn a i
  refine residue_eq h₂ h₃ ?_
  have := dvd_add (dvd_sub_residue hn a i) (dvd_mul_right (n : ℤ) a)
  rwa [show ((n + i : ℕ) : ℤ) * a - residue a n i = (i * a - residue a n i) + n * a by
    push_cast; ring]

/-- An outer pass. -/
theorem letter_eq_outer {i : ℕ} (h : residue a n i < residue a n w) : letter w a n i = yPass :=
  if_pos h

/-- An inner pass. -/
theorem letter_eq_inner {i : ℕ} (h : residue a n w ≤ residue a n i) : letter w a n i = xPass :=
  if_neg h.not_gt

/-- The passes repeat with the period. -/
theorem letters_add_period (hn : 0 < n) :
    ∀ j, letters w a n (n + j) = letters w a n n * letters w a n j
  | 0 => by simp [letters]
  | j + 1 => by
    rw [← add_assoc, letters_succ', letters_add_period hn j, letters_succ' w a n j, mul_assoc,
      show letter w a n (n + j + 1) = letter w a n (j + 1) by
        simp only [letter, add_assoc, residue_period hn]]

/-- The pass at the end of the segment counts as inner. -/
theorem letters_pred (hw : 0 < w) :
    letters w a n (w - 1) = letters w a n w * xPass⁻¹ := by
  conv_rhs => rw [← Nat.sub_add_cancel hw, letters_succ', Nat.sub_add_cancel hw]
  rw [letter_eq_inner le_rfl, mul_inv_cancel_right]

/-- Blocks of outer passes closed by an inner one. -/
theorem letters_blocks {g e : ℕ} (he : 0 < e)
    (hy : ∀ m r, m < g → 0 < r → r < e → letter w a n (m * e + r) = yPass)
    (hx : ∀ m, 0 < m → m ≤ g → letter w a n (m * e) = xPass) :
    ∀ m ≤ g, letters w a n (m * e) = (yPass ^ (e - 1) * xPass) ^ m
  | 0, _ => by simp [letters]
  | m + 1, hm => by
    rw [show (m + 1) * e = m * e + (e - 1) + 1 by rw [Nat.succ_mul]; omega, letters_succ',
      letters_add_outer _ _ fun i h₁ h₂ => by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h₁.le
        exact hy m r (by omega) (by omega) (by omega),
      letters_blocks he hy hx m (by omega), pow_succ _ m,
      show m * e + (e - 1) + 1 = (m + 1) * e by rw [Nat.succ_mul]; omega,
      hx (m + 1) (by omega) hm, mul_assoc]

/-- The common word of the knots of type V is primitive. -/
theorem exists_closure_pair_eq_top (g e : ℕ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ v, closure {xPass * ((yPass ^ e * xPass) ^ g * yPass ^ s * (yPass ^ e * xPass) ^ (g + 1)) *
      xPass⁻¹, v} = ⊤ := by
  set v := yPass ^ e * xPass with hv
  refine ⟨xPass * v * xPass⁻¹, ?_⟩
  set H := closure {xPass * (v ^ g * yPass ^ s * v ^ (g + 1)) * xPass⁻¹, xPass * v * xPass⁻¹}
  have hW : xPass * (v ^ g * yPass ^ s * v ^ (g + 1)) * xPass⁻¹ ∈ H := subset_closure (by simp)
  have hP : xPass * v * xPass⁻¹ ∈ H := subset_closure (by simp)
  have hPj : ∀ j : ℕ, xPass * v ^ j * xPass⁻¹ ∈ H := fun j => by
    rw [← conj_pow]; exact pow_mem hP j
  have hQs : xPass * yPass ^ s * xPass⁻¹ ∈ H := by
    have := mul_mem (mul_mem (inv_mem (hPj g)) hW) (inv_mem (hPj (g + 1)))
    convert this using 1
    group
  have hQ : xPass * yPass * xPass⁻¹ ∈ H := by
    rcases hs with rfl | rfl
    · simpa using hQs
    · have := inv_mem hQs
      convert this using 1
      group
  have hx : xPass ∈ H := by
    have := mul_mem (inv_mem (pow_mem hQ e)) hP
    rw [conj_pow, hv] at this
    convert this using 1
    group
  refine eq_top_of_of_mem hx ?_
  have := mul_mem (mul_mem (inv_mem hx) hQ) hx
  convert this using 1
  group

/-- An inner pass does not count. -/
theorem outerExponent_x : outerExponent xPass = 1 := by simp [outerExponent]

/-- An outer pass counts once. -/
theorem outerExponent_y : outerExponent yPass = Multiplicative.ofAdd 1 := by simp [outerExponent]

/-- The slope from one multiple of the period and the word. -/
theorem surfaceSlope_eq (hn : 0 < n) {b : ℤ}
    (hb : (w : ℤ) * a - residue a n w = n * b) :
    surfaceSlope w a n =
      b * w + Multiplicative.toAdd (outerExponent (letters w a n (w - 1))) := by
  rw [surfaceSlope, outerCrossings_eq, longitudeTurns, hb,
    Int.mul_ediv_cancel_left _ (by omega)]

/-- Data with one slope modulo `w ^ 2` give data with each slope in the two classes. -/
theorem exists_twist {p : ℤ} (h : IsBraidData w a n)
    (hp : (w : ℤ) ^ 2 ∣ p - surfaceSlope w a n ∨ (w : ℤ) ^ 2 ∣ p + surfaceSlope w a n) :
    ∃ a' : ℤ, IsBraidData w a' n ∧
      (surfaceSlope w a' n = p ∨ surfaceSlope w a' n = -p) := by
  rcases hp with ⟨m, hm⟩ | ⟨m, hm⟩
  · refine ⟨a + m * n, h.add_mul m, .inl ?_⟩
    rw [surfaceSlope_add_mul h.period_pos]
    linear_combination -hm
  · refine ⟨a + -m * n, h.add_mul (-m), .inr ?_⟩
    rw [surfaceSlope_add_mul h.period_pos]
    linear_combination hm

/-- The loop behind the start, or between the feet, has the same word. -/
theorem behind_mem {g e : ℕ} (he : 0 < e) (hw : w = n + g * e)
    (hy : ∀ m r, m < g → 0 < r → r < e → letter w a n (m * e + r) = yPass)
    (hx : ∀ m, 0 < m → m ≤ g → letter w a n (m * e) = xPass) :
    xPass * (yPass ^ (e - 1) * xPass) ^ g * yPass⁻¹ ∈ loopWords w a n := by
  cases g with
  | zero => exact Or.inr (Or.inl ⟨by simp [loopFeet], by omega⟩)
  | succ g =>
    have hpos : 0 < (g + 1) * e := Nat.mul_pos (by omega) he
    refine Or.inl ⟨?_, by omega⟩
    rw [loopBehind, ← letters_blocks he hy hx (g + 1) le_rfl, show w - 1 - n = (g + 1) * e - 1 by
      omega, mul_assoc xPass _ xPass]
    conv_lhs => rw [show (g + 1) * e = (g + 1) * e - 1 + 1 by omega, letters_succ',
      show (g + 1) * e - 1 + 1 = (g + 1) * e by omega, hx (g + 1) (by omega) le_rfl]

/-- The word of a knot of type V. -/
theorem knotWord_eq {g e : ℕ} (he : 0 < e) (hn : 0 < n) (hw : w = n + g * e) {u : FreeGroup (Fin 2)}
    (hu : letters w a n n = u)
    (hy : ∀ m r, m < g → 0 < r → r < e → letter w a n (m * e + r) = yPass)
    (hx : ∀ m, 0 < m → m ≤ g → letter w a n (m * e) = xPass) :
    letters w a n (w - 1) = u * (yPass ^ (e - 1) * xPass) ^ g * xPass⁻¹ := by
  rw [letters_pred (by omega)]
  conv_lhs => rw [hw, letters_add_period hn]
  rw [← hw, hu, letters_blocks he hy hx g le_rfl]

/-- The data with `k - 1 = (2 g + 1) e`. -/
theorem isBraidData_lower (g e : ℕ) (he : 0 < e) :
    IsBraidData ((2 * g + 1) * e + 1) (g + 1 : ℕ) ((g + 1) * e + 1) ∧
      surfaceSlope ((2 * g + 1) * e + 1) (g + 1 : ℕ) ((g + 1) * e + 1) =
        (2 * g + 1) * ((2 * g + 1) * e : ℤ) := by
  set n := (g + 1) * e + 1 with hn
  set w := (2 * g + 1) * e + 1 with hw'
  set a : ℤ := ((g + 1 : ℕ) : ℤ) with ha
  have hw : w = n + g * e := by rw [hw', hn]; ring
  have hn0 : 0 < n := Nat.succ_pos _
  have hn' : n = g * e + e + 1 := by rw [hn]; ring
  have hgn : g < n := by nlinarith
  have hR : residue a n w = n - g :=
    residue_eq (by omega) (by omega) ⟨2 * g, by
      rw [Nat.cast_sub hgn.le, ha, hw', hn]; push_cast; ring⟩
  have outer : ∀ m r, m ≤ g → 0 < r → r ≤ e → (r < e ∨ m = g) →
      letter w a n (m * e + r) = yPass := by
    intro m r hm hr hre hlast
    have h1 : m < r * (g + 1) := by nlinarith
    have h2 : r * (g + 1) + g < n + m := by rcases hlast with h | rfl <;> nlinarith
    refine letter_eq_outer ?_
    rw [hR, residue_eq (r := r * (g + 1) - m) (by omega) (by omega)
      ⟨m, by rw [Nat.cast_sub h1.le, ha, hn]; push_cast; ring⟩]
    omega
  have hy : ∀ m r, m < g → 0 < r → r < e → letter w a n (m * e + r) = yPass := fun m r hm hr hre =>
    outer m r hm.le hr hre.le (Or.inl hre)
  have hx : ∀ m, 0 < m → m ≤ g → letter w a n (m * e) = xPass := fun m hm hmg => by
    refine letter_eq_inner ?_
    rw [hR, residue_eq (r := n - m) (by omega) (by omega)
      ⟨(m : ℤ) - 1, by rw [Nat.cast_sub (by omega), ha, hn]; push_cast; ring⟩]
    omega
  have hu : letters w a n n =
      (yPass ^ (e - 1) * xPass) ^ g * yPass ^ (1 : ℤ) * (yPass ^ (e - 1) * xPass) := by
    conv_lhs => rw [show n = g * e + e + 1 by rw [hn]; ring]
    rw [letters_succ', show g * e + e + 1 = n by rw [hn]; ring,
      letters_add_outer _ _ fun i h₁ h₂ => by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h₁.le
        exact outer g r le_rfl (by omega) (by omega) (Or.inr rfl),
      letters_blocks he hy hx g le_rfl,
      letter_eq_inner (w := w) (i := n) (by
        rw [hR, residue_eq (r := n) hn0 le_rfl ⟨a - 1, by ring⟩]; omega),
      zpow_one, mul_assoc, mul_assoc _ yPass, ← mul_assoc yPass (yPass ^ (e - 1)), ← pow_succ',
      Nat.sub_add_cancel he]
  have hk := knotWord_eq he hn0 hw hu hy hx
  refine ⟨⟨by omega, hn0, by omega, ⟨-(e : ℤ), 1, by rw [ha, hn]; push_cast; ring⟩, ?_, ?_⟩,
    ?_⟩
  · obtain ⟨v, hv⟩ := exists_closure_pair_eq_top g (e - 1) (Or.inl rfl : (1 : ℤ) = 1 ∨ _)
    refine ⟨v, Eq.trans ?_ hv⟩
    rw [knotWord, hk]
    simp only [pow_succ', mul_assoc]
  · set H := closure (insert (knotWord w a n) (loopWords w a n))
    have hW : knotWord w a n ∈ H := subset_closure (Set.mem_insert _ _)
    have hL : xPass * (yPass ^ (e - 1) * xPass) ^ g * yPass⁻¹ ∈ H :=
      subset_closure (Set.mem_insert_of_mem _ (behind_mem he hw hy hx))
    have hA : loopAhead w a n (g * e + 1) ∈ H :=
      subset_closure (Set.mem_insert_of_mem _ (Or.inr (Or.inr ⟨_, rfl, by omega, by omega,
        by omega, ⟨g, by rw [ha, hn]; push_cast; ring⟩⟩)))
    rw [loopAhead, show w - 1 - (g * e + 1) = g * e + (e - 1) by
        rw [hw, show n = g * e + e + 1 by rw [hn]; ring]; omega,
      letters_add_outer _ _ fun i h₁ h₂ => by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h₁.le
        exact outer g r le_rfl (by omega) (by omega) (Or.inl (by omega)),
      letters_blocks he hy hx g le_rfl] at hA
    rw [knotWord, hk] at hW
    set v := yPass ^ (e - 1) * xPass with hv
    have hy' : yPass ∈ H := by
      have := mul_mem (mul_mem (inv_mem hL) hW) (inv_mem hA)
      convert this using 1
      simp only [xPass, yPass] at hv ⊢
      rw [show of (0 : Fin 2) = (of (1 : Fin 2) ^ (e - 1))⁻¹ * v by rw [hv, inv_mul_cancel_left]]
      group
    have hvg : v ^ g ∈ H := by
      have := mul_mem (mul_mem (inv_mem hy') hA) (inv_mem (pow_mem hy' (e - 1)))
      convert this using 1
      group
    refine eq_top_of_of_mem ?_ hy'
    have := mul_mem (mul_mem hL hy') (inv_mem hvg)
    convert this using 1
    group
  · rw [surfaceSlope_eq hn0 (b := 2 * g)
      (by rw [hR, Nat.cast_sub hgn.le, ha, hw', hn]; push_cast; ring), hk]
    simp only [_root_.map_mul, _root_.map_inv, map_pow, map_zpow, outerExponent_x, outerExponent_y,
      toAdd_mul,
      toAdd_inv, toAdd_pow, toAdd_zpow, toAdd_one, toAdd_ofAdd]
    rw [hw', Nat.cast_add, Nat.cast_mul]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ e from he)]
    push_cast
    ring

/-- The data with `k + 1 = (2 g + 1) e`, `e ≥ 2` and `k ≥ 2`. -/
theorem isBraidData_upper (g e : ℕ) (he : 2 ≤ e) (hk2 : 3 ≤ (2 * g + 1) * e) :
    IsBraidData ((2 * g + 1) * e - 1) ((g + 1) * ((e : ℤ) - 1) - 1) ((g + 1) * e - 1) ∧
      surfaceSlope ((2 * g + 1) * e - 1) ((g + 1) * ((e : ℤ) - 1) - 1) ((g + 1) * e - 1) =
        ((2 * g + 1) * (e : ℤ) - 1) ^ 2 - (2 * g + 1) * ((2 * g + 1) * (e : ℤ)) := by
  set n := (g + 1) * e - 1 with hn'
  set w := (2 * g + 1) * e - 1 with hw'
  set a : ℤ := (g + 1) * ((e : ℤ) - 1) - 1 with ha
  have h2g : 2 * (g + 1) ≤ (g + 1) * e := by nlinarith
  have hn : n + 1 = (g + 1) * e := by omega
  have hsum : (2 * g + 1) * e = (g + 1) * e + g * e := by ring
  have hw : w = n + g * e := by omega
  have hn0 : 0 < n := by omega
  have hgn : g < n := by omega
  have hnz : (n : ℤ) = (g + 1) * e - 1 := by
    have := congrArg (Nat.cast : ℕ → ℤ) hn
    push_cast at this
    linarith
  have hwz : (w : ℤ) = (2 * g + 1) * e - 1 := by rw [hw]; push_cast [hnz]; ring
  have hR : residue a n w = n - g :=
    residue_eq (by omega) (by omega) ⟨(w : ℤ) - 1 - (2 * g + 1), by
      rw [Nat.cast_sub hgn.le, hwz, ha, hnz]; ring⟩
  have outer : ∀ m r, m ≤ g → 0 < r → m + r * (g + 1) < n →
      letter w a n (m * e + r) = yPass := by
    intro m r hm hr hlt
    have h1 : g < m + r * (g + 1) := by nlinarith
    refine letter_eq_outer ?_
    rw [hR, residue_eq (r := n - (m + r * (g + 1))) (by omega) (by omega)
      ⟨(m * e + r : ℤ) - 1 - m, by rw [Nat.cast_sub hlt.le, ha, hnz]; push_cast; ring⟩]
    omega
  have hy : ∀ m r, m < g → 0 < r → r < e → letter w a n (m * e + r) = yPass := fun m r hm hr hre =>
    outer m r hm.le hr (by nlinarith)
  have hx : ∀ m, 0 < m → m ≤ g → letter w a n (m * e) = xPass := fun m hm hmg => by
    refine letter_eq_inner ?_
    rw [hR, residue_eq (r := n - m) (by omega) (by omega)
      ⟨(m : ℤ) * e - 1 - m, by rw [Nat.cast_sub (by omega), ha, hnz]; push_cast; ring⟩]
    omega
  have hne : g * e + (e - 2) + 1 = n := by rw [Nat.succ_mul] at hn; omega
  have hu : letters w a n n =
      (yPass ^ (e - 1) * xPass) ^ g * yPass ^ (-1 : ℤ) * (yPass ^ (e - 1) * xPass) := by
    conv_lhs => rw [← hne]
    rw [letters_succ', hne,
      letters_add_outer _ _ fun i h₁ h₂ => by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h₁.le
        exact outer g r le_rfl (by omega) (by nlinarith),
      letters_blocks (by omega) hy hx g le_rfl,
      letter_eq_inner (w := w) (i := n) (by
        rw [hR, residue_eq (r := n) hn0 le_rfl ⟨a - 1, by ring⟩]; omega),
      show e - 1 = e - 2 + 1 by omega, pow_succ' yPass (e - 2)]
    group
  have hk := knotWord_eq (by omega) hn0 hw hu hy hx
  refine ⟨⟨by omega, hn0, by omega, ⟨-(e : ℤ), (e : ℤ) - 1, by rw [ha, hnz]; ring⟩, ?_, ?_⟩, ?_⟩
  · obtain ⟨v, hv⟩ := exists_closure_pair_eq_top g (e - 1) (Or.inr rfl : (-1 : ℤ) = 1 ∨ _)
    refine ⟨v, Eq.trans ?_ hv⟩
    rw [knotWord, hk]
    simp only [pow_succ', mul_assoc]
  · set H := closure (insert (knotWord w a n) (loopWords w a n))
    have hW : knotWord w a n ∈ H := subset_closure (Set.mem_insert _ _)
    have hL : xPass * (yPass ^ (e - 1) * xPass) ^ g * yPass⁻¹ ∈ H :=
      subset_closure (Set.mem_insert_of_mem _ (behind_mem (by omega) hw hy hx))
    have hA : loopAhead w a n (w - 1) ∈ H :=
      subset_closure (Set.mem_insert_of_mem _ (Or.inr (Or.inr ⟨_, rfl, by omega, by omega,
        by omega, ⟨(w : ℤ) - 1 - (2 * g + 1), by
          rw [Nat.cast_sub (by omega), hwz, ha, hnz]; push_cast; ring⟩⟩)))
    have hy' : yPass ∈ H := by simpa [loopAhead, letters] using hA
    rw [knotWord, hk] at hW
    set v := yPass ^ (e - 1) * xPass with hv
    have hvg : v ^ g ∈ H := by
      have := mul_mem (mul_mem (inv_mem hL) hW) (inv_mem (pow_mem hy' (e - 1)))
      convert this using 1
      simp only [xPass, yPass] at hv ⊢
      rw [show of (0 : Fin 2) = (of (1 : Fin 2) ^ (e - 1))⁻¹ * v by rw [hv, inv_mul_cancel_left]]
      group
    refine eq_top_of_of_mem ?_ hy'
    have := mul_mem (mul_mem hL hy') (inv_mem hvg)
    convert this using 1
    group
  · rw [surfaceSlope_eq hn0 (b := (w : ℤ) - 1 - (2 * g + 1))
      (by rw [hR, Nat.cast_sub hgn.le, hwz, ha, hnz]; ring), hk]
    simp only [_root_.map_mul, _root_.map_inv, map_pow, map_zpow, outerExponent_x, outerExponent_y,
      toAdd_mul,
      toAdd_inv, toAdd_pow, toAdd_zpow, toAdd_one, toAdd_ofAdd]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ e by omega), hwz]
    push_cast
    ring

/-- The data with `k + 1` odd and its own divisor, `k = 2 j + 4`. -/
theorem isBraidData_double (j : ℕ) :
    IsBraidData (2 * j + 4) 2 (2 * j + 3) ∧
      surfaceSlope (2 * j + 4) 2 (2 * j + 3) = 4 * (j : ℤ) + 9 := by
  set w := 2 * j + 4 with hw
  set n := 2 * j + 3 with hn
  have hR : residue (2 : ℤ) n w = 2 :=
    residue_eq (by omega) (by omega) ⟨2, by rw [hw, hn]; push_cast; ring⟩
  have hy : letter w 2 n (j + 2) = yPass := by
    refine letter_eq_outer ?_
    rw [hR, residue_eq (r := 1) (by omega) (by omega)
      ⟨1, by rw [hn]; push_cast; ring⟩]
    omega
  have hlow : ∀ i, 0 < i → i ≤ j + 1 → letter w 2 n i = xPass := fun i hi hij => by
    refine letter_eq_inner ?_
    rw [hR, residue_eq (r := 2 * i) (by omega) (by omega) ⟨0, by push_cast; ring⟩]
    omega
  have hhigh : ∀ i, j + 3 ≤ i → i ≤ n → letter w 2 n i = xPass := fun i hi hin => by
    refine letter_eq_inner ?_
    rw [hR, residue_eq (r := 2 * i - n) (by omega) (by omega)
      ⟨1, by rw [Nat.cast_sub (by omega)]; push_cast; ring⟩]
    omega
  have h1 : ∀ i ≤ j + 1, letters w 2 n i = xPass ^ i := by
    intro i
    induction i with
    | zero => simp [letters]
    | succ i ih =>
      intro hi
      rw [letters_succ', ih (by omega), hlow _ (by omega) hi, pow_succ]
  have h2 : ∀ i ≤ j + 1, letters w 2 n (j + 2 + i) = xPass ^ (j + 1) * yPass * xPass ^ i := by
    intro i
    induction i with
    | zero => intro _; rw [add_zero, letters_succ', h1 _ le_rfl, hy, pow_zero, mul_one]
    | succ i ih =>
      intro hi
      rw [← add_assoc, letters_succ', ih (by omega), hhigh _ (by omega) (by omega),
        pow_succ xPass i,
        mul_assoc _ (xPass ^ i)]
  have hk : letters w 2 n (w - 1) = xPass ^ (j + 1) * yPass * xPass ^ (j + 1) := by
    rw [← h2 (j + 1) le_rfl]
    congr 1
    omega
  refine ⟨⟨by omega, by omega, by omega, ⟨-(j : ℤ) - 1, 1, by rw [hn]; push_cast; ring⟩, ?_, ?_⟩,
    ?_⟩
  · refine ⟨xPass, ?_⟩
    set H := closure {knotWord w 2 n, xPass}
    have hx : xPass ∈ H := subset_closure (by simp)
    refine eq_top_of_of_mem hx ?_
    have := mul_mem (mul_mem (inv_mem (pow_mem hx (j + 2)))
      (subset_closure (by simp) : knotWord w 2 n ∈ H)) (inv_mem (pow_mem hx (j + 1)))
    convert this using 1
    rw [knotWord, hk, pow_succ' xPass (j + 1)]
    group
  · set H := closure (insert (knotWord w 2 n) (loopWords w 2 n))
    have hW : knotWord w 2 n ∈ H := subset_closure (Set.mem_insert _ _)
    have hL : loopBehind w 2 n ∈ H :=
      subset_closure (Set.mem_insert_of_mem _ (Or.inl ⟨rfl, by omega⟩))
    have hA : loopAhead w 2 n (j + 2) ∈ H :=
      subset_closure (Set.mem_insert_of_mem _ (Or.inr (Or.inr ⟨_, rfl, by omega, by omega,
        by omega, ⟨1, by rw [hn]; push_cast; ring⟩⟩)))
    rw [loopBehind, show w - 1 - n = 0 by omega, h1 0 (by omega), pow_zero, mul_one] at hL
    rw [loopAhead, show w - 1 - (j + 2) = j + 1 by omega, h1 _ le_rfl] at hA
    rw [knotWord, hk] at hW
    have hx2 : xPass ^ (j + 2) ∈ H := by
      have := mul_mem hW (inv_mem hA)
      convert this using 1
      rw [pow_succ' xPass (j + 1)]
      group
    have hx3 : xPass ^ (j + 3) ∈ H := by
      have := mul_mem hL hA
      convert this using 1
      rw [pow_succ' xPass (j + 2), pow_succ' xPass (j + 1)]
      group
    have hx : xPass ∈ H := by
      have := mul_mem hx3 (inv_mem hx2)
      convert this using 1
      rw [pow_succ' xPass (j + 2), mul_inv_cancel_right]
    refine eq_top_of_of_mem hx ?_
    simpa using mul_mem hA (inv_mem (pow_mem hx (j + 1)))
  · rw [surfaceSlope_eq (by omega) (b := 2)
      (by rw [hR, hw, hn]; push_cast; ring), hk]
    simp only [_root_.map_mul, map_pow, outerExponent_x, outerExponent_y, toAdd_mul, toAdd_pow,
      toAdd_one, toAdd_ofAdd, hw]
    simp
    ring

end TypeV

open TypeV in
/-- **Berge's type V is given by one bridge braids**: a pair of type V is the winding and, up to
sign, the slope of braid data. -/
theorem exists_isBraidData_of_isBergeV {p k : ℤ} (h : _root_.Greene.IsBergeV p k) :
    ∃ (w : ℕ) (a : ℤ) (n : ℕ), (w : ℤ) = k ∧ IsBraidData w a n ∧
      (surfaceSlope w a n = p ∨ surfaceSlope w a n = -p) := by
  obtain ⟨d, e, hk, hd, ⟨c, hc⟩, hp⟩ := h
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, c = g := ⟨c.toNat, by omega⟩
  subst hc
  suffices k = 1 ∨ ∃ (w : ℕ) (a : ℤ) (n : ℕ), (w : ℤ) = k ∧ IsBraidData w a n ∧
      (k ^ 2 ∣ p - surfaceSlope w a n ∨ k ^ 2 ∣ p + surfaceSlope w a n) by
    rcases this with rfl | ⟨w, a, n, hw, hdata, hs⟩
    · obtain ⟨h1, h2⟩ := SolidTorusBraid.isBraidData_self (a := p + 1) one_pos isCoprime_one_right
      exact ⟨1, p + 1, 1, rfl, h1, .inl (by rw [h2]; ring)⟩
    · obtain ⟨a', h'⟩ := exists_twist hdata (by rw [hw]; exact hs)
      exact ⟨w, a', n, hw, h'⟩
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
  · exact .inl rfl
  rcases hp with ⟨hke, hp⟩ | ⟨hke, hp⟩
  · have he : 0 < e := pos_of_mul_pos_right (by omega) (by omega : (0 : ℤ) ≤ 2 * g + 1)
    lift e to ℕ using he.le
    obtain rfl | he2 : e = 1 ∨ 2 ≤ e := by omega
    · have hg : k = 2 * g := by push_cast at hke; omega
      obtain rfl | ⟨j, rfl⟩ : g = 1 ∨ ∃ j, g = j + 2 := by
        rcases Nat.lt_or_ge g 2 with h | h
        · left; omega
        · exact .inr ⟨g - 2, by omega⟩
      · obtain ⟨h1, h2⟩ := isBraidData_lower 0 1 one_pos
        refine .inr ⟨_, _, _, ?_, h1, ?_⟩
        · push_cast; omega
        · have hk2 : k = 2 := by omega
          rw [h2, hk2]
          rw [hk2] at hp
          rcases hp with hp | hp
          · left; norm_num at hp ⊢; omega
          · right; norm_num at hp ⊢; omega
      · obtain ⟨h1, h2⟩ := isBraidData_double j
        refine .inr ⟨_, _, _, ?_, h1, ?_⟩
        · push_cast at hg ⊢; omega
        · rw [h2]
          push_cast at hg hp
          rcases hp with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact .inl ⟨t + 1, by subst hg; linear_combination ht⟩
          · exact .inr ⟨t - 1, by subst hg; linear_combination ht⟩
    · obtain ⟨h1, h2⟩ := isBraidData_upper g e he2 (by zify; linarith)
      have hw : (((2 * g + 1) * e - 1 : ℕ) : ℤ) = k := by
        rw [Nat.cast_sub (by nlinarith)]
        push_cast
        linarith
      refine .inr ⟨_, _, _, hw, h1, ?_⟩
      obtain rfl : k = (2 * g + 1) * (e : ℤ) - 1 := by linarith
      rw [h2]
      rcases hp with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact .inr ⟨t + 1, by linear_combination ht⟩
      · exact .inl ⟨t - 1, by linear_combination ht⟩
  · have he : 0 < e := pos_of_mul_pos_right (by omega) (by omega : (0 : ℤ) ≤ 2 * g + 1)
    lift e to ℕ using he.le
    obtain ⟨h1, h2⟩ := isBraidData_lower g e (by omega)
    refine .inr ⟨_, _, _, ?_, h1, ?_⟩
    · push_cast; linarith
    · obtain rfl : k = (2 * g + 1) * (e : ℤ) + 1 := by linarith
      rw [h2]
      rcases hp with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact .inl ⟨t, by linear_combination ht⟩
      · exact .inr ⟨t, by linear_combination ht⟩

end FloerLinks.Greene.SolidTorusBraid
