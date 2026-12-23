/-
The pretzel diagram of the branch set of a pretzel cover.
-/
import Canon.Knot.Pretzel
import Canon.Lemmas.Diagram.PretzelEdges
import Canon.Lemmas.Diagram.SlotMarking
import Canon.Lemmas.Knot.PretzelCover.KnotProjection
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Algebra.BigOperators.Fin

/-!
# The branch set is a pretzel knot

For odd `q₀, q₁, q₂` and small `σ > 0` the branch set of `![-q₀, -q₂, -q₁]` is the carrier of a
knot whose diagram, seen from the pole, is the pretzel diagram of `q₀, q₁, q₂`: the bands are met
clockwise, which is from left to right.

## Main results

* `Knot.PretzelCover.exists_isPretzel_branchSet`
-/

open Real Set Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace Knot.PretzelCover

/-- The band of the pretzel diagram passed by the `n`-th segment. -/
def passBand : Fin 6 → Fin 3 := ![0, 1, 2, 0, 1, 2]

/-- Whether the `n`-th segment runs upwards. -/
def passUp : Fin 6 → Bool := ![true, false, true, false, true, false]

/-- The segment that passes a band in a given direction. -/
def passSeg (i : Fin 3) (up : Bool) : Fin 6 := if up then ![0, 4, 2] i else ![3, 1, 5] i

theorem passBand_passSeg : ∀ i up, passBand (passSeg i up) = i ∧ passUp (passSeg i up) = up := by
  decide

theorem passSeg_not : ∀ n, passSeg (passBand n) (!passUp n) = n + 3 := by decide

theorem passSeg_unique : ∀ n, passSeg (passBand n) (passUp n) = n := by decide

theorem segBand_pass : ∀ n : Fin 6, segBand (n : ℕ) = -passBand n := by decide

theorem segDir_pass (n : Fin 6) :
    segDir ((n : ℕ) : ℤ) = if passUp n then 1 else -1 := by
  fin_cases n <;> norm_num [segDir, passUp, Int.even_iff]

/-- The band parameters of the branch set for the pretzel parameters `q`. -/
def mirrored (q : Fin 3 → ℤ) (i : Fin 3) : ℤ := -q (-i)

section Crossings

variable {q : Fin 3 → ℤ} (m : Fin 3 → ℕ)

/-- The parameter `a` of the `c`-th crossing from below of a band with `m i + 1` crossings. -/
theorem exists_twistShare_eq (i : Fin 3) (c : Fin (m i + 1)) :
    ∃ a : ℝ, |a| < 1 / 2 ∧ twistShare a = 1 - (2 * (c : ℕ) + 1) / (2 * (m i + 1)) := by
  have hc : ((c : ℕ) : ℝ) ≤ m i := by exact_mod_cast Nat.le_of_lt_succ c.isLt
  have hN : (0 : ℝ) < 2 * (m i + 1) := by positivity
  have h₀ : 0 < (2 * (c : ℕ) + 1 : ℝ) / (2 * (m i + 1)) := by positivity
  have h₁ : (2 * (c : ℕ) + 1 : ℝ) / (2 * (m i + 1)) < 1 := by
    rw [div_lt_one hN]
    linarith
  obtain ⟨a, ha, he⟩ := intermediate_value_Ioo' (show -(1 / 2 : ℝ) ≤ 1 / 2 by norm_num)
    contDiff_twistShare.continuous.continuousOn
    (show 1 - (2 * (c : ℕ) + 1) / (2 * (m i + 1) : ℝ) ∈ _ by
      rw [twistShare_of_ge le_rfl, twistShare_of_le le_rfl]
      constructor <;> linarith)
  exact ⟨a, abs_lt.2 ha, he⟩

/-- The parameter `a` of a crossing. -/
def crossingParam (i : Fin 3) (c : Fin (m i + 1)) : ℝ := (exists_twistShare_eq m i c).choose

theorem abs_crossingParam_lt (i : Fin 3) (c : Fin (m i + 1)) : |crossingParam m i c| < 1 / 2 :=
  (exists_twistShare_eq m i c).choose_spec.1

theorem twistShare_crossingParam (i : Fin 3) (c : Fin (m i + 1)) :
    twistShare (crossingParam m i c) = 1 - (2 * (c : ℕ) + 1) / (2 * (m i + 1)) :=
  (exists_twistShare_eq m i c).choose_spec.2

theorem crossingParam_lt {i : Fin 3} {c c' : Fin (m i + 1)} (h : c < c') :
    crossingParam m i c < crossingParam m i c' := by
  refine (strictAntiOn_twistShare.lt_iff_gt (abs_le.1 (abs_crossingParam_lt m i c').le)
    (abs_le.1 (abs_crossingParam_lt m i c).le)).1 ?_
  rw [twistShare_crossingParam, twistShare_crossingParam]
  have : (2 * (c : ℕ) + 1 : ℝ) < 2 * (c' : ℕ) + 1 := by
    have : ((c : ℕ) : ℝ) < (c' : ℕ) := by exact_mod_cast h
    linarith
  gcongr

/-- A passage of the curve through a crossing: the crossing and whether it runs upwards. -/
abbrev Pass : Type := (Σ i, Fin (m i + 1)) × Bool

/-- The offset of a passage in its segment. -/
def passOffset (L : Pass m) : ℝ :=
  (if L.2 then (1 : ℝ) else -1) * (2 / 3 * crossingParam m L.1.1 L.1.2)

/-- The time of a passage in the period `4π`. -/
def passTime (L : Pass m) : ℝ := (passSeg L.1.1 L.2 : ℕ) * (2 * π / 3) + passOffset m L

theorem abs_passOffset_lt (L : Pass m) : |passOffset m L| < 1 / 3 := by
  have := abs_crossingParam_lt m L.1.1 L.1.2
  rw [passOffset, abs_mul, abs_mul]
  rcases Bool.dichotomy L.2 with h | h <;> simp [h] <;> linarith

theorem passTime_spec (L : Pass m) :
    segIndex (passTime m L) = (passSeg L.1.1 L.2 : ℕ) ∧
      segOffset (passTime m L) = passOffset m L ∧
      curveParam (passTime m L) = crossingParam m L.1.1 L.1.2 ∧
      segBand (segIndex (passTime m L)) = -L.1.1 ∧
      segDir (segIndex (passTime m L)) = if L.2 then 1 else -1 := by
  have hu := abs_lt.1 (abs_passOffset_lt m L)
  have hi : segIndex (passTime m L) = (passSeg L.1.1 L.2 : ℕ) :=
    segIndex_eq (by rw [passTime]; push_cast; linarith [pi_gt_three])
      (by rw [passTime]; push_cast; linarith [pi_gt_three])
  have ho : segOffset (passTime m L) = passOffset m L := by
    rw [segOffset, hi, passTime]
    push_cast
    ring
  have hb : segBand (segIndex (passTime m L)) = -L.1.1 := by
    rw [hi, segBand_pass, (passBand_passSeg _ _).1]
  have hd : segDir (segIndex (passTime m L)) = if L.2 then 1 else -1 := by
    rw [hi, segDir_pass, (passBand_passSeg _ _).2]
  refine ⟨hi, ho, ?_, hb, hd⟩
  rw [curveParam, ho, segParam, hd, strandParam_of_abs_le (by linarith [abs_lt.2 hu]), passOffset]
  rcases Bool.dichotomy L.2 with h | h <;> simp [h] <;> ring

/-- The number of crossings on the `n`-th segment. -/
abbrev passCount (n : Fin 6) : ℕ := m (passBand n) + 1

/-- The passage at the `k`-th crossing met in the `n`-th segment. -/
def passAt (x : Σ n, Fin (passCount m n)) : Pass m :=
  (⟨passBand x.1, if passUp x.1 then x.2 else x.2.rev⟩, passUp x.1)

theorem passAt_bijective : Function.Bijective (passAt m) := by
  constructor
  · rintro ⟨n, k⟩ ⟨n', k'⟩ h
    simp only [passAt, Prod.mk.injEq, Sigma.mk.injEq] at h
    obtain ⟨⟨hb, hk⟩, hu⟩ := h
    obtain rfl : n = n' := by rw [← passSeg_unique n, hb, hu, passSeg_unique]
    have hk' := eq_of_heq hk
    refine congrArg (Sigma.mk n) ?_
    cases hn : passUp n <;> simpa [hn] using hk'
  · rintro ⟨⟨i, c⟩, up⟩
    obtain ⟨hb, hu⟩ := passBand_passSeg i up
    generalize passSeg i up = n at hb hu
    subst hb hu
    refine ⟨⟨n, if passUp n then c else c.rev⟩, ?_⟩
    cases h : passUp n <;> simp [passAt, h]

/-- The passages in their order along the curve. -/
def passOrder : Pass m ≃ Fin (∑ n, passCount m n) :=
  (Equiv.ofBijective _ (passAt_bijective m)).symm.trans finSigmaFinEquiv

theorem passOrder_passAt (n : Fin 6) (k : Fin (passCount m n)) :
    passOrder m (passAt m ⟨n, k⟩) = finSigmaFinEquiv ⟨n, k⟩ := by
  simp [passOrder, Equiv.ofBijective_symm_apply_apply]

/-- The index of the first passage of the `n`-th segment. -/
def passStart (n : Fin 6) : ℕ :=
  ![0, m 0 + 1, m 0 + m 1 + 2, m 0 + m 1 + m 2 + 3, 2 * m 0 + m 1 + m 2 + 4,
    2 * m 0 + 2 * m 1 + m 2 + 5] n

theorem sum_passCount : ∑ n, passCount m n = 2 * (m 0 + m 1 + m 2 + 3) := by
  simp [Fin.sum_univ_succ, passCount, passBand]
  ring

theorem val_finSigma (n : Fin 6) (k : Fin (passCount m n)) :
    (finSigmaFinEquiv ⟨n, k⟩ : ℕ) = passStart m n + k := by
  rw [finSigmaFinEquiv_apply]
  fin_cases n <;> simp [Fin.sum_univ_succ, passCount, passBand, passStart] <;> ring

theorem val_passOrder (L : Pass m) : (passOrder m L : ℕ) =
    passStart m (passSeg L.1.1 L.2) + if L.2 then (L.1.2 : ℕ) else m L.1.1 - L.1.2 := by
  obtain ⟨⟨n, k⟩, rfl⟩ := (passAt_bijective m).2 L
  rw [passOrder_passAt, val_finSigma]
  have hs : passSeg (passAt m ⟨n, k⟩).1.1 (passAt m ⟨n, k⟩).2 = n := passSeg_unique n
  have hk : (k : ℕ) < m (passBand n) + 1 := k.isLt
  rw [hs]
  cases hn : passUp n
  · simp [passAt, hn]
    omega
  · simp [passAt, hn]

theorem passTime_strictMono :
    StrictMono fun j => passTime m ((passOrder m).symm j) / 2 := by
  intro j j' hjj
  obtain ⟨⟨n, k⟩, rfl⟩ := finSigmaFinEquiv.surjective j
  obtain ⟨⟨n', k'⟩, rfl⟩ := finSigmaFinEquiv.surjective j'
  rw [← passOrder_passAt, ← passOrder_passAt] at hjj ⊢
  simp only [Equiv.symm_apply_apply]
  refine div_lt_div_of_pos_right ?_ two_pos
  have hs : ∀ (n : Fin 6) (k : Fin (passCount m n)),
      passSeg (passAt m ⟨n, k⟩).1.1 (passAt m ⟨n, k⟩).2 = n := fun n k => passSeg_unique n
  have hπ := pi_gt_three
  have hu := abs_lt.1 (abs_passOffset_lt m (passAt m ⟨n, k⟩))
  have hu' := abs_lt.1 (abs_passOffset_lt m (passAt m ⟨n', k'⟩))
  rw [Fin.lt_def, passOrder_passAt, passOrder_passAt, val_finSigma, val_finSigma] at hjj
  rcases lt_trichotomy n n' with h | rfl | h
  · have : ((n : ℕ) : ℝ) + 1 ≤ (n' : ℕ) := by exact_mod_cast h
    simp only [passTime, hs]
    nlinarith
  · have hkk : k < k' := Fin.lt_def.2 (by omega)
    simp only [passTime, add_lt_add_iff_left, passOffset, passAt]
    cases hn : passUp n
    · have := crossingParam_lt m (Fin.rev_lt_rev.2 hkk)
      simp only [Bool.false_eq_true, if_false, neg_one_mul]
      linarith
    · have := crossingParam_lt m hkk
      simp only [if_true, one_mul]
      linarith
  · exfalso
    have hk : (k' : ℕ) < m (passBand n') + 1 := k'.isLt
    fin_cases n <;> fin_cases n' <;> simp_all [passStart, passBand] <;> omega

theorem passTime_window (L L' : Pass m) : passTime m L / 2 - passTime m L' / 2 < 2 * π := by
  have hu := abs_lt.1 (abs_passOffset_lt m L)
  have hu' := abs_lt.1 (abs_passOffset_lt m L')
  have h₁ : ((passSeg L.1.1 L.2 : ℕ) : ℝ) ≤ 5 := by
    exact_mod_cast Nat.le_of_lt_succ (passSeg L.1.1 L.2).isLt
  have h₂ : (0 : ℝ) ≤ ((passSeg L'.1.1 L'.2 : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [passTime]
  nlinarith [pi_gt_three]

variable (hq : ∀ i, (q i).natAbs = m i + 1) (hodd : ∀ i, Odd (q i))
include hq

theorem cast_q_sq (i : Fin 3) : (q i : ℝ) = m i + 1 ∨ (q i : ℝ) = -(m i + 1) := by
  rcases Int.natAbs_eq (q i) with e | e <;> rw [e, hq] <;> [left; right] <;> push_cast <;> rfl

include hodd

theorem even_m (i : Fin 3) : Even (m i) := by
  have := Int.natAbs_odd.2 (hodd i)
  rw [hq, Nat.odd_add_one, Nat.not_odd_iff_even] at this
  exact this

omit hq in
theorem odd_mirrored (i : Fin 3) : Odd (mirrored q i) := (hodd _).neg

/-- The twisting at a crossing. -/
theorem sin_mul_crossing (i : Fin 3) (c : Fin (m i + 1)) :
    ((-q i : ℤ) : ℝ) * sin ((-q i : ℤ) * π * twistShare (crossingParam m i c)) =
        (m i + 1) * (-1) ^ (c : ℕ) ∧
      cos ((-q i : ℤ) * π * twistShare (crossingParam m i c)) = 0 := by
  obtain ⟨k, hk⟩ := (even_m m hq hodd i).two_dvd
  have hN : (m i + 1 : ℝ) ≠ 0 := by positivity
  have hang : (m i + 1 : ℝ) * π * twistShare (crossingParam m i c) =
      -((c : ℕ) * π + π / 2) + π + (k : ℤ) * (2 * π) := by
    have hkr : (m i : ℝ) = 2 * k := by exact_mod_cast hk
    rw [twistShare_crossingParam, hkr]
    push_cast
    have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  have hsin : sin ((m i + 1 : ℝ) * π * twistShare (crossingParam m i c)) = (-1) ^ (c : ℕ) := by
    rw [hang, sin_add_int_mul_two_pi, sin_add_pi, sin_neg, neg_neg, sin_add, cos_nat_mul_pi,
      sin_nat_mul_pi, sin_pi_div_two, cos_pi_div_two]
    ring
  have hcos : cos ((m i + 1 : ℝ) * π * twistShare (crossingParam m i c)) = 0 := by
    rw [hang, cos_add_int_mul_two_pi, cos_add_pi, cos_neg, cos_add, cos_nat_mul_pi,
      sin_nat_mul_pi, sin_pi_div_two, cos_pi_div_two]
    ring
  push_cast
  rcases cast_q_sq m hq i with e | e <;> rw [e]
  · simp only [neg_mul, sin_neg, cos_neg, hsin, hcos, mul_neg, neg_neg, and_self]
  · simp only [neg_neg, hsin, hcos, and_self]

/-- The middle line of a band is met only at the crossings. -/
theorem exists_crossing {i : Fin 3} {a : ℝ}
    (h : cos ((-q i : ℤ) * π * twistShare a) = 0) : ∃ c, a = crossingParam m i c := by
  have hN : (0 : ℝ) < m i + 1 := by positivity
  have h' : cos ((m i + 1 : ℝ) * π * twistShare a) = 0 := by
    push_cast at h
    rcases cast_q_sq m hq i with e | e <;> rw [e] at h
    · rwa [neg_mul, neg_mul, cos_neg] at h
    · rwa [neg_neg] at h
  obtain ⟨k, hk⟩ := cos_eq_zero_iff.1 h'
  obtain ⟨l, hl⟩ := (even_m m hq hodd i).two_dvd
  have hS : (m i + 1 : ℝ) * twistShare a = (2 * k + 1) / 2 := by
    have e : ((m i + 1 : ℝ) * twistShare a) * π = ((2 * k + 1) / 2) * π := by
      linear_combination hk
    exact mul_right_cancel₀ pi_ne_zero e
  have ha : |a| < 1 / 2 := by
    by_contra hc
    rw [not_lt] at hc
    have : twistShare a = 0 ∨ twistShare a = 1 := (le_abs.1 hc).imp twistShare_of_ge
      fun h => twistShare_of_le (by linarith)
    rcases this with e | e <;> rw [e] at hS
    · have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast (show (2 * k + 1 : ℝ) = 0 by linarith)
      omega
    · have : (2 * k + 1 : ℤ) = 2 * ((m i : ℤ) + 1) := by
        exact_mod_cast (show (2 * k + 1 : ℝ) = 2 * ((m i : ℝ) + 1) by linarith)
      omega
  have h0 : (0 : ℝ) < 2 * k + 1 := by
    have : 0 < twistShare a := by
      rw [← twistShare_of_ge (le_refl (1 / 2 : ℝ))]
      exact strictAntiOn_twistShare (abs_le.1 ha.le) (by norm_num) (abs_lt.1 ha).2
    have := mul_pos hN this
    linarith
  have h1 : (2 * k + 1 : ℝ) < 2 * (m i + 1) := by
    have : twistShare a < 1 := by
      rw [← twistShare_of_le (le_refl (-(1 / 2) : ℝ))]
      exact strictAntiOn_twistShare (by norm_num) (abs_le.1 ha.le) (abs_lt.1 ha).1
    have := mul_lt_mul_of_pos_left this hN
    linarith
  have h0' : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast h0
  have h1' : 2 * k + 1 < 2 * ((m i : ℤ) + 1) := by exact_mod_cast h1
  refine ⟨⟨((m i : ℤ) - k).toNat, by omega⟩, strictAntiOn_twistShare.injOn (abs_le.1 ha.le)
    (abs_le.1 (abs_crossingParam_lt m i _).le) ?_⟩
  rw [twistShare_crossingParam]
  have hcast : ((((m i : ℤ) - k).toNat : ℕ) : ℝ) = (m i : ℝ) - k := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ (m i : ℤ) - k by omega)
  rw [hcast]
  field_simp
  linear_combination 2 * hS

end Crossings

/-! ### The code -/

section Code

variable {q : Fin 3 → ℤ} {m : Fin 3 → ℕ} {P : Diagram.PD}
  (e : (Σ i, Fin (m i + 1)) ≃ P.Crossing)

/-- Whether the strand of a dart runs upwards. -/
def dartUp (d : P.Dart) : Bool :=
  decide (Even ((e.symm d.1).2 : ℕ) ↔ (d.2 = 1 ∨ d.2 = 3))

/-- Whether the curve leaves a crossing at a dart. -/
def dartOut (d : P.Dart) : Bool :=
  if Even ((e.symm d.1).2 : ℕ) then decide (d.2 = 2 ∨ d.2 = 3) else decide (d.2 = 0 ∨ d.2 = 1)

/-- The index of the passage of a dart. -/
def dartSlot (d : P.Dart) : Fin (∑ n, passCount m n) := passOrder m (e.symm d.1, dartUp e d)

theorem dartUp_eq (x : Σ i, Fin (m i + 1)) :
    dartUp e (e x, 0) = !decide (Even (x.2 : ℕ)) ∧
      dartUp e (e x, 1) = decide (Even (x.2 : ℕ)) ∧ dartUp e (e x, 2) = !decide (Even (x.2 : ℕ)) ∧
      dartUp e (e x, 3) = decide (Even (x.2 : ℕ)) := by
  unfold dartUp
  erw [e.symm_apply_apply]
  by_cases h : Even (x.2 : ℕ) <;> simp [h] <;> decide

theorem dartOut_eq (x : Σ i, Fin (m i + 1)) :
    dartOut e (e x, 0) = !decide (Even (x.2 : ℕ)) ∧
      dartOut e (e x, 1) = !decide (Even (x.2 : ℕ)) ∧ dartOut e (e x, 2) = decide (Even (x.2 : ℕ)) ∧
      dartOut e (e x, 3) = decide (Even (x.2 : ℕ)) := by
  unfold dartOut
  erw [e.symm_apply_apply]
  by_cases h : Even (x.2 : ℕ) <;> simp [h] <;> decide

theorem dartSlot_eq (x : Σ i, Fin (m i + 1)) (t : ZMod 4) :
    dartSlot e (e x, t) = passOrder m (x, dartUp e (e x, t)) := by
  unfold dartSlot
  erw [e.symm_apply_apply]

theorem dartOut_opp (d : P.Dart) : dartOut e (P.opp d) = !dartOut e d := by
  obtain ⟨C, t⟩ := d
  show dartOut e (C, t + 2) = !dartOut e (C, t)
  unfold dartOut
  dsimp only
  have h₁ : ∀ t : ZMod 4, decide (t + 2 = 2 ∨ t + 2 = 3) = !decide (t = 2 ∨ t = 3) := by decide
  have h₂ : ∀ t : ZMod 4, decide (t + 2 = 0 ∨ t + 2 = 1) = !decide (t = 0 ∨ t = 1) := by decide
  split_ifs
  exacts [h₁ t, h₂ t]

theorem dartSlot_opp (d : P.Dart) : dartSlot e (P.opp d) = dartSlot e d := by
  obtain ⟨C, t⟩ := d
  show dartSlot e (C, t + 2) = dartSlot e (C, t)
  have h : ∀ t : ZMod 4, (t + 2 = 1 ∨ t + 2 = 3) ↔ (t = 1 ∨ t = 3) := by decide
  simp [dartSlot, dartUp, h]

variable (hm : ∀ i, Even (m i))
  (hin : ∀ i, ∀ j : Fin (m i), P.edge (e ⟨i, j.castSucc⟩, 0) = (e ⟨i, j.succ⟩, 1) ∧
    P.edge (e ⟨i, j.castSucc⟩, 3) = (e ⟨i, j.succ⟩, 2))
  (hout : ∀ i, P.edge (e ⟨i, Fin.last _⟩, 3) = (e ⟨i + 1, Fin.last _⟩, 0) ∧
    P.edge (e ⟨i, 0⟩, 2) = (e ⟨i + 1, 0⟩, 1))
include hm hin hout

theorem dart_edge (d : P.Dart) : dartOut e (P.edge d) = !dartOut e d ∧
    (dartOut e d = true → (dartSlot e (P.edge d) : ℕ) = dartSlot e d + 1 ∨
      ((dartSlot e d : ℕ) + 1 = ∑ n, passCount m n ∧ (dartSlot e (P.edge d) : ℕ) = 0)) := by
  have hback : ∀ {u v : P.Dart}, P.edge u = v → P.edge v = u := fun h => by
    rw [← h, P.edge_edge]
  have hfirst : ∀ i, P.edge (e ⟨i, 0⟩, 1) = (e ⟨i - 1, 0⟩, 2) := fun i => hback (by
    have := (hout (i - 1)).2
    rwa [sub_add_cancel] at this)
  have hlast : ∀ i, P.edge (e ⟨i, Fin.last _⟩, 0) = (e ⟨i - 1, Fin.last _⟩, 3) := fun i =>
    hback (by
      have := (hout (i - 1)).1
      rwa [sub_add_cancel] at this)
  have hU := dartUp_eq e
  have hO := dartOut_eq e
  have hS : ∀ x t, (dartSlot e (e x, t) : ℕ) = passStart m (passSeg x.1 (dartUp e (e x, t))) +
      if dartUp e (e x, t) then (x.2 : ℕ) else m x.1 - x.2 := fun x t => by
    rw [dartSlot_eq]
    exact val_passOrder m _
  obtain ⟨C, t⟩ := d
  obtain ⟨⟨i, c⟩, rfl⟩ := e.surjective C
  have he := hm i
  have he₁ := hm (i + 1)
  have he₂ := hm (i - 1)
  simp only [sum_passCount]
  obtain rfl | rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by revert t; decide
  · refine Fin.lastCases ?_ (fun j => ?_) c
    · rw [hlast i]
      simp [hO, he, he₂]
    · have hj := j.isLt
      rw [(hin i j).1]
      by_cases h : Even (j : ℕ)
      · simp [hO, h, Nat.even_add_one]
      · simp [hO, hS, hU, h, Nat.even_add_one]
        omega
  · refine Fin.cases ?_ (fun j => ?_) c
    · rw [hfirst i]
      simp [hO]
    · have hj := j.isLt
      rw [hback (hin i j).1]
      by_cases h : Even (j : ℕ)
      · simp [hO, hS, hU, h, Nat.even_add_one]
        omega
      · simp [hO, h, Nat.even_add_one]
  · refine Fin.cases ?_ (fun j => ?_) c
    · rw [(hout i).2]
      simp [hO, hS, hU]
      fin_cases i <;> simp [passSeg, passStart] <;> omega
    · have hj := j.isLt
      rw [hback (hin i j).2]
      by_cases h : Even (j : ℕ)
      · simp [hO, h, Nat.even_add_one]
      · simp [hO, hS, hU, h, Nat.even_add_one]
        omega
  · refine Fin.lastCases ?_ (fun j => ?_) c
    · rw [(hout i).1]
      simp [hO, hS, hU, he, he₁]
      fin_cases i <;> simp [passSeg, passStart] <;> omega
    · have hj := j.isLt
      rw [(hin i j).2]
      by_cases h : Even (j : ℕ)
      · simp [hO, hS, hU, h, Nat.even_add_one]
        omega
      · simp [hO, h, Nat.even_add_one]

end Code

/-! ### The knot -/

section Knot

variable {σ : ℝ} {q : Fin 3 → ℤ} (m : Fin 3 → ℕ)
  (hq : ∀ i, (q i).natAbs = m i + 1) (hodd : ∀ i, Odd (q i))

/-- The higher branch at a crossing. -/
def passOver (q : Fin 3 → ℤ) (L : Pass m) : Bool :=
  decide ((L.2 = true ↔ Even (L.1.2 : ℕ)) ↔ 0 < q L.1.1)

include hq hodd

theorem pass_coords (L : Pass m) :
    curveRadius σ (mirrored q) (passTime m L) =
        radiusAlong σ (-q L.1.1) (crossingParam m L.1.1 L.1.2) ∧
      curveAngle (mirrored q) (passTime m L) =
        -((passSeg L.1.1 L.2 : ℕ) * (2 * π / 3)) ∧
      curveShift σ (mirrored q) (passTime m L) =
        σ * ((if L.2 then (1 : ℝ) else -1) * (strandRadius (crossingParam m L.1.1 L.1.2) / 2) *
          (m L.1.1 + 1) * (-1) ^ (L.1.2 : ℕ) / q L.1.1) := by
  obtain ⟨hi, ho, hα, hb, hd⟩ := passTime_spec m L
  obtain ⟨hs, hc⟩ := sin_mul_crossing m hq hodd L.1.1 L.1.2
  have hu := abs_passOffset_lt m L
  have hp : mirrored q (segBand (segIndex (passTime m L))) = -q L.1.1 := by
    rw [hb, mirrored, neg_neg]
  have hseg : segParam (segIndex (passTime m L)) (segOffset (passTime m L)) =
      crossingParam m L.1.1 L.1.2 := hα
  refine ⟨?_, ?_, ?_⟩
  · rw [radius_eq_radiusAlong, hp, hα]
  · rw [curveAngle, segAngle_of_lt (by rw [ho]; linarith), segCoord, strandCoord_re, hp, hseg, hc,
      mul_zero, zero_div, add_zero, hi]
    push_cast
    ring
  · have hq0 : (q L.1.1 : ℝ) ≠ 0 := by
      have h0 : q L.1.1 ≠ 0 := fun h => by simpa [h] using hodd L.1.1
      exact_mod_cast h0
    rw [curveShift, segCoord, strandCoord_im, hp, hseg, halfHeight, hd]
    congr 1
    push_cast at hs ⊢
    simp only [neg_mul] at hs ⊢
    field_simp
    linear_combination strandRadius (crossingParam m L.1.1 L.1.2) * hs

theorem pass_derivs (hσ : |σ| ≤ 1) (L : Pass m) :
    HasDerivAt (curveRadius σ (mirrored q))
        (deriv (radiusAlong σ (-q L.1.1)) (crossingParam m L.1.1 L.1.2) *
          ((if L.2 then (1 : ℝ) else -1) * (3 / 2))) (passTime m L) ∧
      HasDerivAt (curveAngle (mirrored q))
        (3 / 4 * π * strandRadius (crossingParam m L.1.1 L.1.2) *
          deriv twistShare (crossingParam m L.1.1 L.1.2) * ((m L.1.1 + 1) * (-1) ^ (L.1.2 : ℕ)))
        (passTime m L) := by
  obtain ⟨hi, ho, hα, hb, hd⟩ := passTime_spec m L
  obtain ⟨hs, hc⟩ := sin_mul_crossing m hq hodd L.1.1 L.1.2
  have hu := abs_passOffset_lt m L
  have hp : mirrored q (segBand (segIndex (passTime m L))) = -q L.1.1 := by
    rw [hb, mirrored, neg_neg]
  have hmo := odd_mirrored hodd
  set x := passTime m L
  set n := segIndex x with hn
  have hA : deriv strandParam (segOffset x) = 3 / 2 := by
    have he : strandParam =ᶠ[𝓝 (segOffset x)] fun u => 3 / 2 * u := by
      filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const
        (show |segOffset x| < 3 / 8 by rw [ho]; linarith)] with u hu
      exact strandParam_of_abs_le (le_of_lt hu)
    rw [he.deriv_eq, deriv_const_mul _ differentiableAt_fun_id, deriv_id'']
    norm_num
  refine ⟨?_, ?_⟩
  · have h := ((contDiff_curveRadius hmo hσ).differentiable (by simp) x).hasDerivAt
    rw [deriv_curveRadius hmo hσ x, hA, hp, hα, hd] at h
    exact h
  · set a := crossingParam m L.1.1 L.1.2 with ha
    set δ : ℝ := if L.2 then 1 else -1 with hδ
    have hx : x - n * (2 * π / 3) = segOffset x := rfl
    have hαd : HasDerivAt (fun y => segParam n (y - n * (2 * π / 3))) (δ * (3 / 2)) x := by
      have h := ((contDiff_strandParam.differentiable (by simp))
        (segOffset x)).hasDerivAt.comp_sub_const x (n * (2 * π / 3))
      rw [hA] at h
      exact (h.const_mul (segDir n)).congr_deriv (by rw [hd])
    have hrad : HasDerivAt strandRadius (deriv strandRadius a)
        (segParam n (x - n * (2 * π / 3))) := by
      rw [hx, show segParam n (segOffset x) = a from hα]
      exact ((contDiffAt_strandRadius ((abs_crossingParam_lt m _ _).trans (by norm_num))
        ).differentiableAt (by simp)).hasDerivAt
    have hsh : HasDerivAt twistShare (deriv twistShare a)
        (segParam n (x - n * (2 * π / 3))) := by
      rw [hx, show segParam n (segOffset x) = a from hα]
      exact (contDiff_twistShare.differentiable (by simp) a).hasDerivAt
    have hF := ((((hrad.comp x hαd).const_mul (-segDir n)).mul
      (((hsh.comp x hαd).const_mul ((-q L.1.1 : ℤ) * π : ℝ)).cos)).div_const 2).const_add
      (-(n * (2 * π / 3) : ℝ))
    have hev : curveAngle (mirrored q) =ᶠ[𝓝 x] fun y => -(n * (2 * π / 3)) + -segDir n *
        strandRadius (segParam n (y - n * (2 * π / 3))) *
        cos ((-q L.1.1 : ℤ) * π * twistShare (segParam n (y - n * (2 * π / 3)))) / 2 := by
      filter_upwards [segment_near x, (continuous_id'.sub continuous_const).abs.continuousAt
        |>.eventually_lt continuousAt_const (show |x - n * (2 * π / 3)| < 1 / 2 by
          rw [hx, ho]; linarith)] with y hy hy'
      replace hy' : |y - n * (2 * π / 3)| < 1 / 2 := hy'
      rw [(curve_eq_segment hmo hy).2.1, segAngle_of_lt hy', segCoord, strandCoord_re, hp]
    refine (hF.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [Function.comp_apply, hx, show segParam n (segOffset x) = a from hα, hc, mul_zero,
      zero_add, hd]
    have hδ2 : δ * δ = 1 := by rcases Bool.dichotomy L.2 with h | h <;> simp [hδ, h]
    linear_combination (3 / 4 * π * strandRadius a * deriv twistShare a) * hs +
      (3 / 4 * π * strandRadius a * deriv twistShare a * ((-q L.1.1 : ℤ) : ℝ) *
        sin ((-q L.1.1 : ℤ) * π * twistShare a)) * hδ2

theorem pass_over (hσ : 0 < σ) (hσ₁ : σ ≤ 1) {L : Pass m} (h : passOver m q L = true) :
    curveHeight σ (mirrored q) (passTime m (L.1, !L.2)) <
      curveHeight σ (mirrored q) (passTime m L) := by
  obtain ⟨-, -, hs⟩ := pass_coords (σ := σ) m hq hodd L
  obtain ⟨-, -, hs'⟩ := pass_coords (σ := σ) m hq hodd (L.1, !L.2)
  obtain ⟨-, -, hα, -, -⟩ := passTime_spec m L
  obtain ⟨-, -, hα', -, -⟩ := passTime_spec m (L.1, !L.2)
  have hneg : curveShift σ (mirrored q) (passTime m (L.1, !L.2)) =
      -curveShift σ (mirrored q) (passTime m L) := by
    rw [hs, hs']
    cases L.2 <;> simp <;> ring
  have hpos : 0 < curveShift σ (mirrored q) (passTime m L) := by
    rw [hs]
    refine mul_pos hσ ?_
    have hr : 0 < strandRadius (crossingParam m L.1.1 L.1.2) :=
      (by norm_num : (0 : ℝ) < 1 / 2).trans_le (half_le_strandRadius _)
    have hN : (0 : ℝ) < m L.1.1 + 1 := by positivity
    simp only [passOver, decide_eq_true_eq] at h
    have hq' : (0 < q L.1.1 → (0 : ℝ) < q L.1.1) ∧ (¬ 0 < q L.1.1 → (q L.1.1 : ℝ) < 0) :=
      ⟨fun h => by exact_mod_cast h, fun h => by
        have h0 : q L.1.1 ≠ 0 := fun h => by simpa [h] using hodd L.1.1
        exact_mod_cast lt_of_le_of_ne (not_lt.1 h) h0⟩
    rcases Bool.dichotomy L.2 with hu | hu <;> rcases Nat.even_or_odd (L.1.2 : ℕ) with hc | hc <;>
      simp [hu, Nat.not_even_iff_odd.2, hc, hc.neg_one_pow] at h ⊢
    all_goals first
      | exact div_pos (by positivity) (hq'.1 h)
      | exact div_pos_of_neg_of_neg (by nlinarith) (hq'.2 h.not_gt)
  rw [curveHeight, curveHeight, hneg, hα, hα', stereoHeight, stereoHeight, neg_sq]
  have hσ' : |σ| ≤ 1 := abs_le.2 ⟨by linarith, hσ₁⟩
  have ha : |crossingParam m L.1.1 L.1.2| < 1 :=
    (abs_crossingParam_lt m _ _).trans (by norm_num)
  have hden := stereoDenom_pos (sq_curveShift_lt (p := mirrored q) hσ' (passTime m L)) ha.le
  have hsq : 0 < √(1 - crossingParam m L.1.1 L.1.2 ^ 2) :=
    sqrt_pos.2 (by linarith [(sq_lt_one_iff_abs_lt_one _).2 ha])
  exact div_lt_div_of_pos_right (by nlinarith [mul_pos hpos hsq]) hden

theorem pass_plane (L : Pass m) :
    curveRadius σ (mirrored q) (passTime m (L.1, !L.2)) =
        curveRadius σ (mirrored q) (passTime m L) ∧
      cos (curveAngle (mirrored q) (passTime m (L.1, !L.2))) =
        cos (curveAngle (mirrored q) (passTime m L)) ∧
      sin (curveAngle (mirrored q) (passTime m (L.1, !L.2))) =
        sin (curveAngle (mirrored q) (passTime m L)) := by
  obtain ⟨hR, hθ, -⟩ := pass_coords (σ := σ) m hq hodd L
  obtain ⟨hR', hθ', -⟩ := pass_coords (σ := σ) m hq hodd (L.1, !L.2)
  obtain ⟨k, hk⟩ : ∃ k : ℤ,
      ((passSeg L.1.1 (!L.2) : ℕ) : ℤ) = (passSeg L.1.1 L.2 : ℕ) + 3 * k := by
    have h := passSeg_not (passSeg L.1.1 L.2)
    rw [(passBand_passSeg _ _).1, (passBand_passSeg _ _).2] at h
    refine ⟨(((passSeg L.1.1 (!L.2) : ℕ) : ℤ) - (passSeg L.1.1 L.2 : ℕ)) / 3, ?_⟩
    rw [h, Fin.val_add]
    norm_num
    omega
  have hkr : ((passSeg L.1.1 (!L.2) : ℕ) : ℝ) = (passSeg L.1.1 L.2 : ℕ) + 3 * k := by
    exact_mod_cast hk
  refine ⟨hR'.trans hR.symm, ?_, ?_⟩ <;> rw [hθ, hθ', hkr]
  · rw [show -((((passSeg L.1.1 L.2 : ℕ) : ℝ) + 3 * k) * (2 * π / 3)) =
        -((passSeg L.1.1 L.2 : ℕ) * (2 * π / 3)) + ((-k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      cos_add_int_mul_two_pi]
  · rw [show -((((passSeg L.1.1 L.2 : ℕ) : ℝ) + 3 * k) * (2 * π / 3)) =
        -((passSeg L.1.1 L.2 : ℕ) * (2 * π / 3)) + ((-k : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      sin_add_int_mul_two_pi]

/-- A double point of the projection is a pair of passages. -/
theorem exists_pass_of_double_point (hσ : |σ| ≤ 1)
    (hinc : ∀ i a, |a| ≤ 1 → 0 < deriv (radiusAlong σ (mirrored q i)) a) {x y : ℝ}
    (hX : curveX σ (mirrored q) x = curveX σ (mirrored q) y)
    (hY : curveY σ (mirrored q) x = curveY σ (mirrored q) y)
    (hne : ¬ ∃ k : ℤ, y = x + k * (4 * π)) :
    ∃ (L : Pass m) (k l : ℤ), x = passTime m L + k * (4 * π) ∧
      y = passTime m (L.1, !L.2) + l * (4 * π) := by
  rcases curve_double_point (odd_mirrored hodd) hσ hinc hX hY with h |
    ⟨hu, huy, ⟨l, hl⟩, hc, -⟩
  · exact absurd h hne
  obtain ⟨n, hn⟩ : ∃ n : Fin 6, ∃ k : ℤ, segIndex x = (n : ℕ) + 6 * k :=
    ⟨⟨(segIndex x % 6).toNat, by omega⟩, segIndex x / 6, by simp only; omega⟩
  obtain ⟨k, hk⟩ := hn
  have hband : segBand (segIndex x) = -passBand n := by
    rw [← segBand_pass n]
    refine Fin.ext ?_
    show ((-segIndex x) % 3).toNat = ((-((n : ℕ) : ℤ)) % 3).toNat
    omega
  have hdir : segDir (segIndex x) = if passUp n then 1 else -1 := by
    rw [← segDir_pass n]
    have : Even (segIndex x) ↔ Even ((n : ℕ) : ℤ) := by rw [Int.even_iff, Int.even_iff]; omega
    simp only [segDir, this]
  rw [hband, mirrored, neg_neg] at hc
  obtain ⟨c, hc'⟩ := exists_crossing m hq hodd hc
  have ha := abs_lt.1 (abs_crossingParam_lt m (passBand n) c)
  have hoff : segOffset x = passOffset m (⟨passBand n, c⟩, passUp n) := by
    rw [curveParam, segParam, hdir] at hc'
    have hL := abs_passOffset_lt m (⟨passBand n, c⟩, passUp n)
    have hmem : passOffset m (⟨passBand n, c⟩, passUp n) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) :=
      abs_le.1 (by linarith)
    refine strictMonoOn_strandParam.injOn (abs_le.1 hu.le) hmem ?_
    rw [strandParam_of_abs_le (u := passOffset m (⟨passBand n, c⟩, passUp n)) (by linarith),
      passOffset]
    cases hn : passUp n <;> simp [hn] at hc' ⊢ <;> linarith
  refine ⟨(⟨passBand n, c⟩, passUp n), k, ?_⟩
  have hx : x = passTime m (⟨passBand n, c⟩, passUp n) + k * (4 * π) := by
    conv_lhs => rw [eq_add_segOffset x]
    rw [hoff, hk, passTime, passSeg_unique]
    push_cast
    ring
  obtain ⟨j, hj⟩ : ∃ j : ℤ,
      ((passSeg (passBand n) (!passUp n) : ℕ) : ℤ) = (n : ℕ) + 3 + 6 * j :=
    ⟨(((passSeg (passBand n) (!passUp n) : ℕ) : ℤ) - (n : ℕ) - 3) / 6, by
      rw [passSeg_not, Fin.val_add]
      norm_num
      omega⟩
  refine ⟨k + l - j, hx, ?_⟩
  have hjr : ((passSeg (passBand n) (!passUp n) : ℕ) : ℝ) = (n : ℕ) + 3 + 6 * j := by
    exact_mod_cast hj
  conv_lhs => rw [eq_add_segOffset y]
  rw [huy, hoff, hl, hk, passTime, hjr, passOffset, passOffset]
  cases passUp n <;> simp <;> ring

end Knot

/-- **The branch set is a pretzel knot.**  For odd `q` and small `σ > 0` the branch set of the
mirrored parameters is the carrier of a knot `P(q₀, q₁, q₂)`. -/
theorem exists_isPretzel_branchSet {q : Fin 3 → ℤ} (hodd : ∀ i, Odd (q i)) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
      ∃ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        IsPretzel [q 0, q 1, q 2] K ∧ Subtype.val '' K.carrier = branchSet σ (mirrored q) := by
  obtain ⟨m, hq⟩ : ∃ m : Fin 3 → ℕ, ∀ i, (q i).natAbs = m i + 1 :=
    ⟨fun i => (q i).natAbs - 1, fun i => by
      obtain ⟨k, hk⟩ := hodd i
      simp only
      omega⟩
  obtain ⟨σ₀, hσ₀, hσ₀1, hpos⟩ := exists_forall_deriv_radiusAlong_pos (mirrored q)
  refine ⟨σ₀, hσ₀, hσ₀1, fun σ hσ hle => ?_⟩
  have hσ' : |σ| ≤ σ₀ := by rwa [abs_of_pos hσ]
  have hσ₁ : |σ| ≤ 1 := hσ'.trans hσ₀1
  have hinc := hpos σ hσ'
  have hp := odd_mirrored hodd
  set p := mirrored q with hpdef
  set X := fun t : ℝ => curveX σ p (2 * t) with hXdef
  set Y := fun t : ℝ => curveY σ p (2 * t) with hYdef
  set Z := fun t : ℝ => curveHeight σ p (2 * t) with hZdef
  have h2 : ContDiff ℝ ∞ fun t : ℝ => 2 * t := contDiff_const.mul contDiff_id
  have hcd : ∀ t, HasDerivAt X (2 * deriv (curveX σ p) (2 * t)) t ∧
      HasDerivAt Y (2 * deriv (curveY σ p) (2 * t)) t := fun t => by
    have hd : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    constructor
    · have h := HasDerivAt.comp t
        ((contDiff_curveX hp hσ₁).differentiable (by simp) (2 * t)).hasDerivAt hd
      rwa [mul_comm] at h
    · have h := HasDerivAt.comp t
        ((contDiff_curveY hp hσ₁).differentiable (by simp) (2 * t)).hasDerivAt hd
      rwa [mul_comm] at h
  have himm : ∀ t, 2 * deriv (curveX σ p) (2 * t) ≠ 0 ∨ 2 * deriv (curveY σ p) (2 * t) ≠ 0 :=
    fun t => (velocity_ne_zero hp hσ₁ hinc (2 * t)).imp (mul_ne_zero two_ne_zero)
      (mul_ne_zero two_ne_zero)
  have hper : ∀ x, curvePoint σ p (x + 4 * π) = curvePoint σ p x := fun x => by
    simp only [curvePoint, curveParam_add_six, curveShift_add_six, curveAngle_add_six]
    rw [Circle.exp_eq_exp.2 ⟨-2, by push_cast; ring⟩]
  let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => !₂[X t, Y t, Z t]
  have hg : ContDiff ℝ ∞ g := by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    exacts [(contDiff_curveX hp hσ₁).comp h2, (contDiff_curveY hp hσ₁).comp h2,
      (contDiff_curveHeight hp hσ₁).comp h2]
  have hproj : ∀ t, stereoProj (curvePoint σ p (2 * t)) = g t :=
    fun t => stereoProj_curvePoint σ p (2 * t)
  have hgper : Function.Periodic g (2 * π) := fun t => by
    rw [← hproj, ← hproj, show 2 * (t + 2 * π) = 2 * t + 4 * π by ring, hper]
  have hgd : ∀ t, deriv g t ≠ 0 := fun t h0 => by
    have hd := (hg.differentiable (by simp) t).hasDerivAt
    rw [h0] at hd
    have h0' := (Knot.hasDerivAt_euclidean_iff.1 hd) 0
    have h1' := (Knot.hasDerivAt_euclidean_iff.1 hd) 1
    rcases himm t with h | h
    · exact h ((hcd t).1.unique h0')
    · exact h ((hcd t).2.unique h1')
  have hginj : ∀ s t, g s = g t → ∃ k : ℤ, s - t = k * (2 * π) := fun s t h => by
    obtain ⟨k, hk⟩ := curve_injective hp hσ₁ hinc hσ.ne' (congrArg (fun v => v 0) h)
      (congrArg (fun v => v 1) h) (congrArg (fun v => v 2) h)
    exact ⟨-k, by push_cast; linarith⟩
  let L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
    Link.ofContDiff (fun _ => g) (fun _ => hg) (fun _ => hgper) (fun _ => hgd)
      fun i j s t h => ⟨Subsingleton.elim i j, hginj s t h⟩
  obtain ⟨e, heov, hloops, hin, hout⟩ := Diagram.exists_pretzel_three_equiv q hq
  have hm := even_m m hq hodd
  let o : (Diagram.pretzel [q 0, q 1, q 2]).Orientation :=
    { out := dartOut e
      out_edge := fun d => (dart_edge e hm hin hout d).1
      out_opp := dartOut_opp e
      loopDir := fun _ => true }
  set pt : Fin (∑ n, passCount m n) → ℝ := fun j => passTime m ((passOrder m).symm j) / 2
  set τ : Fin (∑ n, passCount m n) → Fin (∑ n, passCount m n) := fun j =>
    passOrder m (((passOrder m).symm j).1, !((passOrder m).symm j).2) with hτdef
  have hlab : ∀ j, (passOrder m).symm (τ j) =
      (((passOrder m).symm j).1, !((passOrder m).symm j).2) := fun j => by
    simp [hτdef]
  have htwice : ∀ L : Pass m, 2 * (passTime m L / 2) = passTime m L := fun L => by ring
  have hdiag : (Diagram.pretzel [q 0, q 1, q 2]).IsDiagramOf o L₀ := by
    refine Diagram.PD.isDiagramOf_of_slots L₀ (x := X) (y := Y) (z := Z) (fun _ => rfl)
      (fun t => (hcd t).1) (fun t => (hcd t).2) himm (passTime_strictMono m)
      (fun _ _ => passTime_window m _ _) (τ := τ) (fun j => ?_) ?_
      (ov := fun j => passOver m q ((passOrder m).symm j))
      (sgn := fun j => decide (q ((passOrder m).symm j).1.1 < 0)) (fun j => ?_) (fun j => ?_)
      (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) (slot := dartSlot e) (fun d => ?_)
      (fun C => ?_) (fun C => ?_) (fun C => ?_) (fun C C' h => ?_) (fun j => ?_)
      (fun d hd => (dart_edge e hm hin hout d).2 hd) hloops ?_
    · simp [hτdef]
    · intro s t hx hy hne
      obtain ⟨L, k, l, hs, ht⟩ := exists_pass_of_double_point m hq hodd hσ₁ hinc
        (x := 2 * s) (y := 2 * t) hx hy (by
          rintro ⟨k, hk⟩
          refine hne ?_
          rw [show t = s + k * (2 * π) by linarith, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]
          exact ⟨rfl, rfl⟩)
      refine ⟨passOrder m L, ?_, ?_⟩
      · rw [show s = passTime m L / 2 + k * (2 * π) by linarith, sin_add_int_mul_two_pi,
          cos_add_int_mul_two_pi]
        simp
      · rw [show t = passTime m (L.1, !L.2) / 2 + l * (2 * π) by linarith, sin_add_int_mul_two_pi,
          cos_add_int_mul_two_pi, hlab]
        simp
    · show passOver m q ((passOrder m).symm (τ j)) = !passOver m q ((passOrder m).symm j)
      rw [hlab]
      generalize (passOrder m).symm j = L
      rcases L with ⟨⟨i, c⟩, up⟩
      cases up <;> by_cases hc : Even (c : ℕ) <;> by_cases h : 0 < q i <;>
        simp [passOver, hc, h]
    · simp only [hlab]
    · obtain ⟨hR, hc, hs⟩ := pass_plane (σ := σ) m hq hodd ((passOrder m).symm j)
      simp only [hXdef, hYdef, hlab, htwice, curveX, curveY, hpdef, hR, hc, hs, and_self]
    · simp only [hZdef, hlab, htwice, hpdef]
      exact pass_over m hq hodd hσ (hle.trans hσ₀1) hj
    · simp only [hlab, htwice, hpdef]
      generalize (passOrder m).symm j = L at hj ⊢
      obtain ⟨hR, hc, hs⟩ := pass_plane (σ := σ) m hq hodd L
      obtain ⟨hdR, hdθ⟩ := pass_derivs m hq hodd hσ₁ L
      obtain ⟨hdR', hdθ'⟩ := pass_derivs m hq hodd hσ₁ (L.1, !L.2)
      have hX : HasDerivAt (curveX σ (mirrored q)) _ (passTime m L) := hdR.mul hdθ.cos
      have hY : HasDerivAt (curveY σ (mirrored q)) _ (passTime m L) := hdR.mul hdθ.sin
      have hX' : HasDerivAt (curveX σ (mirrored q)) _ (passTime m (L.1, !L.2)) :=
        hdR'.mul hdθ'.cos
      have hY' : HasDerivAt (curveY σ (mirrored q)) _ (passTime m (L.1, !L.2)) :=
        hdR'.mul hdθ'.sin
      rw [hX.deriv, hY.deriv, hX'.deriv, hY'.deriv, hR, hc, hs]
      have hRpos := curveRadius_pos (p := mirrored q) hσ₁ (passTime m L)
      have hD : 0 < deriv (radiusAlong σ (-q L.1.1)) (crossingParam m L.1.1 L.1.2) := by
        have h := hinc (-L.1.1) (crossingParam m L.1.1 L.1.2)
          ((abs_crossingParam_lt m _ _).le.trans (by norm_num))
        rwa [hpdef, mirrored, neg_neg] at h
      have hS := deriv_twistShare_neg (abs_crossingParam_lt m L.1.1 L.1.2)
      set R := curveRadius σ (mirrored q) (passTime m L)
      set θ := curveAngle (mirrored q) (passTime m L)
      set D := deriv (radiusAlong σ (-q L.1.1)) (crossingParam m L.1.1 L.1.2)
      set μ := strandRadius (crossingParam m L.1.1 L.1.2) *
        deriv twistShare (crossingParam m L.1.1 L.1.2) * (m L.1.1 + 1 : ℝ) with hμ
      have hμneg : μ < 0 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
        ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (half_le_strandRadius _)) hS) (by positivity)
      have hdet : ∀ (δ ν : ℝ),
          2 * (D * (δ * (3 / 2)) * cos θ + R * (-sin θ * (3 / 4 * π * ν))) *
            (2 * (D * (-δ * (3 / 2)) * sin θ + R * (cos θ * (3 / 4 * π * ν)))) -
          2 * (D * (δ * (3 / 2)) * sin θ + R * (cos θ * (3 / 4 * π * ν))) *
            (2 * (D * (-δ * (3 / 2)) * cos θ + R * (-sin θ * (3 / 4 * π * ν)))) =
          9 * π * (R * D) * (δ * ν) := fun δ ν => by
        linear_combination (9 * π * R * D * δ * ν) * sin_sq_add_cos_sq θ
      have hνeq : ∀ z : ℝ, 3 / 4 * π * strandRadius (crossingParam m L.1.1 L.1.2) *
          deriv twistShare (crossingParam m L.1.1 L.1.2) * ((m L.1.1 + 1) * z) =
          3 / 4 * π * (μ * z) := fun z => by rw [hμ]; ring
      have hflip : (if (!L.2) = true then (1 : ℝ) else -1) = -(if L.2 = true then 1 else -1) := by
        cases L.2 <;> simp
      rw [hflip, hνeq, hdet]
      simp only [passOver, decide_eq_true_eq] at hj
      have hk : 0 < 9 * π * (R * D) := by positivity
      have hsgn : (if L.2 = true then (1 : ℝ) else -1) * (μ * (-1) ^ (L.1.2 : ℕ)) =
          if 0 < q L.1.1 then μ else -μ := by
        rcases Bool.dichotomy L.2 with hu | hu <;>
          rcases Nat.even_or_odd (L.1.2 : ℕ) with hc' | hc' <;>
          simp_all [hc'.neg_one_pow, Nat.not_even_iff_odd.2]
      rw [hsgn]
      refine ⟨fun h => mul_pos hk ?_, fun h => mul_neg_of_pos_of_neg hk ?_⟩
      · rw [if_neg (by simp only [decide_eq_true_eq] at h; omega)]
        linarith
      · have : q L.1.1 ≠ 0 := fun h => by simpa [h] using hodd L.1.1
        rw [if_pos (by simp only [decide_eq_false_iff_not] at h; omega)]
        exact hμneg
    · exact dartSlot_opp e d
    · obtain ⟨x, rfl⟩ := e.surjective C
      rw [dartSlot_eq, dartSlot_eq, (dartUp_eq e x).1, (dartUp_eq e x).2.1]
      simp [hτdef]
    · obtain ⟨⟨i, c⟩, rfl⟩ := e.surjective C
      show _ = passOver m q ((passOrder m).symm (dartSlot e (e ⟨i, c⟩, 1)))
      rw [heov, dartSlot_eq, (dartUp_eq e _).2.1, Equiv.symm_apply_apply]
      simp [passOver]
    · obtain ⟨⟨i, c⟩, rfl⟩ := e.surjective C
      have hq0 : q i ≠ 0 := fun h => by simpa [h] using hodd i
      show (dartOut e _ == dartOut e _) = (passOver m q ((passOrder m).symm (dartSlot e _)) ==
        decide (q ((passOrder m).symm (dartSlot e _)).1.1 < 0))
      rw [dartSlot_eq, (dartUp_eq e _).1, Equiv.symm_apply_apply]
      rw [(dartOut_eq e _).1, (dartOut_eq e _).2.1]
      by_cases hc : Even (c : ℕ) <;> rcases lt_or_gt_of_ne hq0 with h | h <;>
        simp [passOver, hc, h, h.not_gt]
    · simp only [dartSlot, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      rcases h with h | h <;> exact h.1
    · obtain ⟨⟨x, up⟩, rfl⟩ := (passOrder m).surjective j
      refine ⟨e x, ?_⟩
      rw [dartSlot_eq, dartSlot_eq, (dartUp_eq e x).1, (dartUp_eq e x).2.1]
      by_cases hc : Even (x.2 : ℕ) <;> cases up <;> simp [hc]
    · exact Fin.pos (e ⟨0, 0⟩)
  refine ⟨L₀.toSphere, ⟨o, L₀, ⟨fun _ => L₀.toSphere,
    fun i => (L₀.toSphere.contMDiff i).comp contMDiff_snd, rfl, rfl⟩, hdiag⟩, ?_⟩
  rw [← range_curvePoint hp σ]
  have hval : ∀ t, (stereoInv (g t) : EuclideanSpace ℝ (Fin 4)) = curvePoint σ p (2 * t) :=
    fun t => by
      rw [← hproj, stereoInv_stereoProj (norm_curvePoint hσ₁ _) (curvePoint_three_ne_one hσ₁ _)]
  have hcar : L₀.toSphere.carrier = range fun t => stereoInv (g t) := by
    simp [Link.carrier, iUnion_const, L₀, Link.ofContDiff, Link.toSphere, Link.map]
  rw [hcar, ← range_comp]
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨2 * t, (hval t).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x / 2, by rw [Function.comp_apply, hval, mul_div_cancel₀ x two_ne_zero]⟩

end Knot.PretzelCover
