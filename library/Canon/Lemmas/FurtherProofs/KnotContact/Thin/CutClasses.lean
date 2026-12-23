/-
How often the boundary of a disc passes the place where a thin knot is cut.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BoundaryNumbers
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Family

/-!
# Classes of arcs along a cut knot

A thin knot is cut on the strand `0` in the step `1`.  The boundary of a disc that stays between two
slices passes this place only if it does so at the ends of its chords, so the ends of its letters
count how often it passes.

## Main results

* `KnotContact.Thin.Blocks.sum_class_eq`: the discs between two slices.
* `KnotContact.Thin.Blocks.class_eq_zero`: arcs away from the cut.
-/

open Set Braid

noncomputable section

namespace KnotContact.Thin

variable {n m k : ℕ}

/-- An arc that does not pass the place `θ` has no class along a knot that is cut there. -/
private theorem eq_zero_of_avoids {θ S E r G G' : ℝ} {A : ℤ}
    (hS : S ∈ Ico θ (θ + 2 * Real.pi * n)) (hE : E ∈ Ico θ (θ + 2 * Real.pi * n))
    (hr : (S : Real.Angle) = (θ + r + G : ℝ)) (hG : r + G ∈ Ico 0 (2 * Real.pi))
    (hG' : r + G' ∈ Ico 0 (2 * Real.pi)) (h : E + 2 * Real.pi * n * A - S = G' - G) : A = 0 := by
  obtain ⟨l, hl⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hr
  have hpi := Real.two_pi_pos
  have key {T g : ℝ} {l : ℤ} (hT : T ∈ Ico θ (θ + 2 * Real.pi * n)) (hg : g ∈ Ico 0 (2 * Real.pi))
      (h : T = θ + g + 2 * Real.pi * l) : 0 ≤ l ∧ l < n := by
    constructor
    · by_contra! h1
      have h2 : (l : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h1
      nlinarith [hT.1, hg.2]
    · by_contra! h1
      have h2 : (n : ℝ) ≤ l := by exact_mod_cast h1
      nlinarith [hT.2, hg.1]
  have h1 := key hS hG (l := l) (by linarith)
  have h2 := key hE hG' (l := l - n * A) (by push_cast; linarith)
  have h3 : (n : ℤ) * A = 0 := Int.eq_zero_of_abs_lt_dvd ⟨A, rfl⟩ (by rw [abs_lt]; omega)
  rcases mul_eq_zero.1 h3 with h4 | h4
  · omega
  · exact h4

/-- Next to a wide slice the places of the other steps do not occur. -/
private theorem exists_wideAngle_eq (hm0 : 0 < m) {t c : ZMod (2 * m)} {v : ℝ} (hc : 0 < c.val)
    (hv : v ∈ Ioo (2 * c.val + 1 : ℝ) (2 * c.val + 3)) (ht : t ≠ c) :
    ∃ r ∈ Ico (Real.pi / (2 * m)) (2 * Real.pi - Real.pi / (2 * m)),
      (wideAngle t : Real.Angle) = (v * (Real.pi / (2 * m)) + r : ℝ) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  set u := Real.pi / (2 * m) with hu
  have hu0 : 0 < u := by positivity
  have h3 : 2 * Real.pi = 4 * m * u := by rw [hu]; field_simp; norm_num
  have hc' : (c.val : ℝ) + 1 ≤ 2 * m := by exact_mod_cast ZMod.val_lt c
  have hc'' : (1 : ℝ) ≤ c.val := by exact_mod_cast hc
  rw [wideAngle, ← hu, h3]
  have h0 : t.val ≠ c.val := fun h => ht (ZMod.val_injective _ h)
  obtain h4 | h4 := h0.lt_or_gt
  · refine ⟨(2 * t.val + 2) * u - v * u + 4 * m * u, ?_, ?_⟩
    · have h5 : (t.val : ℝ) + 1 ≤ c.val := by exact_mod_cast h4
      have h6 : (0 : ℝ) ≤ t.val := Nat.cast_nonneg _
      constructor <;> nlinarith [hv.1, hv.2]
    · rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
      exact ⟨-1, by push_cast; rw [h3]; ring⟩
  · refine ⟨(2 * t.val + 2) * u - v * u, ?_, by rw [add_sub_cancel]⟩
    have h5 : (c.val : ℝ) + 1 ≤ t.val := by exact_mod_cast h4
    have h6 : (t.val : ℝ) + 1 ≤ 2 * m := by exact_mod_cast ZMod.val_lt t
    constructor <;> nlinarith [hv.1, hv.2]

namespace Blocks

variable {β : Blocks n} {q : ℕ} {i₀ : Fin n} {T g : ℝ} {s : ZMod (2 * m)} {a : Fin n}

private theorem val_two (hm0 : 1 < m) : (2 : ZMod (2 * m)).val = 2 := by
  simpa using ZMod.val_natCast_of_lt (n := 2 * m) (a := 2) (by omega)

/-- After the cut the first slice is the narrow slice `2`, on the strand `0`. -/
private theorem HasNumber.lt_iff (hρ : ∀ i j, (β.slot β.length).SameCycle i j) (h0 : i₀.val = 0)
    (hm0 : 1 < m) (hq : 2 < q) (hT : T ∈ Ioo (9 / 2 * (Real.pi / (2 * m)))
      (9 / 2 * (Real.pi / (2 * m)) + 2 * Real.pi * n)) (hg : g = -(Real.pi / (2 * m)) ∨ g = 0)
    (h : β.HasNumber q i₀ T s g a) :
    T < 11 / 2 * (Real.pi / (2 * m)) ↔ g ≠ 0 ∧ s = 2 ∧ a.val = 0 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h2 := val_two hm0
  have h1 : β.strandAt q (2 : ZMod (2 * m)) = 1 := by
    rw [strandAt, h2, Nat.div_eq_of_lt hq]
    rfl
  set u := Real.pi / (2 * m) with hu
  have hu0 : 0 < u := by positivity
  have h3 : 2 * Real.pi = 4 * m * u := by rw [hu]; field_simp; norm_num
  obtain ⟨l, rfl, hl⟩ := h
  rw [wideAngle, ← hu, h3] at *
  have hs := ZMod.val_lt s
  constructor
  · intro h4
    have h5 {c : ℤ} (hc : g = (c - 2 : ℤ) * u) : 2 * (s.val : ℤ) + 4 * (m * l) + c = 5 := by
      have h6 : 2 * (s.val : ℤ) + 4 * (m * l) + c < 6 := by
        have : (2 * s.val + 4 * (m * l) + c : ℝ) < 6 := by push_cast at hc; nlinarith
        exact_mod_cast this
      have h7 : 4 < 2 * (s.val : ℤ) + 4 * (m * l) + c := by
        have : (4 : ℝ) < 2 * s.val + 4 * (m * l) + c := by push_cast at hc; nlinarith [hT.1]
        exact_mod_cast this
      omega
    rcases hg with rfl | rfl
    · have h6 := h5 (c := 1) (by push_cast; ring)
      obtain rfl : l = 0 := by
        have h7 : (2 * m : ℤ) * l = 0 := Int.eq_zero_of_abs_lt_dvd ⟨l, rfl⟩ (by
          rw [abs_lt]
          constructor <;> nlinarith)
        exact (mul_eq_zero.1 h7).resolve_left (by omega)
      obtain rfl : s = 2 := ZMod.val_injective _ (by omega)
      refine ⟨by simpa using hu0.ne', rfl, ?_⟩
      rw [h1, zpow_zero] at hl
      exact (congrArg Fin.val hl.symm).trans h0
    · have h6 := h5 (c := 2) (by simp)
      omega
  · rintro ⟨h4, rfl, h5⟩
    obtain rfl := hg.resolve_right h4
    rw [h1, Equiv.Perm.one_apply, show a = i₀ from Fin.ext (h5.trans h0.symm)] at hl
    have h6 : (β.slot β.length).IsCycleOn (Finset.univ : Finset (Fin n)) :=
      ⟨by simp [Set.bijOn_univ], fun i _ j _ => hρ i j⟩
    obtain ⟨c, rfl⟩ := (h6.zpow_apply_eq (Finset.mem_univ i₀)).1 hl
    rw [Finset.card_univ, Fintype.card_fin] at hT ⊢
    have h7 : 8 * u ≤ 4 * m * u * n := by
      have h8 : (2 * 1 : ℝ) ≤ m * n :=
        mul_le_mul (by exact_mod_cast hm0) (by exact_mod_cast i₀.pos) zero_le_one (by positivity)
      nlinarith
    push_cast [h2] at hT ⊢
    obtain rfl : c = 0 := by
      by_contra! h8
      obtain h8 | h8 := h8.lt_or_gt
      · have h9 : (c : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h8
        nlinarith [hT.1]
      · have h9 : (1 : ℝ) ≤ c := by exact_mod_cast h8
        nlinarith [hT.2]
    push_cast
    linarith

/-- The ends of a chord on the strand that is cut, from their places. -/
private theorem firstEnds_eq (hρ : ∀ i j, (β.slot β.length).SameCycle i j) (h0 : i₀.val = 0)
    (hm0 : 1 < m) (hq : 2 < q) {I : Set ℝ} (hI : I = Ioo (9 / 2 * (Real.pi / (2 * m)))
      (9 / 2 * (Real.pi / (2 * m)) + 2 * Real.pi * n)) {S E : ℝ} (hS : S ∈ I) (hE : E ∈ I)
    {y : SlicedChord n m} (h : β.Joins q i₀ S E y) :
    y.firstEnds 2 = (if E < 11 / 2 * (Real.pi / (2 * m)) then 1 else 0) -
      if S < 11 / 2 * (Real.pi / (2 * m)) then 1 else 0 := by
  subst hI
  have hu : -(Real.pi / (2 * m)) ≠ 0 := neg_ne_zero.2 (by positivity)
  have key {T g : ℝ} {s : ZMod (2 * m)} {a : Fin n} := HasNumber.lt_iff (T := T) (g := g) (s := s)
    (a := a) hρ h0 hm0 hq
  rcases y with ⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩
  · simp only [key hS (.inl rfl) h.1, key hE (.inl rfl) h.2, hu, ne_eq, not_false_eq_true,
      true_and, SlicedChord.firstEnds]
    by_cases hs : s = 2 <;> simp [hs]
  · simp [key hS (.inr rfl) h.1, key hE (.inr rfl) h.2, SlicedChord.firstEnds]
  · simp only [key hS (.inl rfl) h.1, key hE (.inl rfl) h.2, hu, ne_eq, not_false_eq_true,
      true_and, SlicedChord.firstEnds]
  · simp [key hS (.inr rfl) h.1, key hE (.inr rfl) h.2, SlicedChord.firstEnds]

private theorem coe_wideAngle_opposite (hm0 : 0 < m) (s : ZMod (2 * m)) :
    (wideAngle (opposite s) : Real.Angle) = wideAngle s + Real.pi := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have h1 := ZMod.val_lt s
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub, wideAngle, wideAngle, opposite,
    ZMod.val_add, ZMod.val_natCast_of_lt (by omega)]
  obtain h2 | h2 := lt_or_ge (s.val + m) (2 * m)
  · refine ⟨0, ?_⟩
    rw [Nat.mod_eq_of_lt h2]
    push_cast
    field_simp
    ring
  · refine ⟨-1, ?_⟩
    rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega), Nat.cast_sub h2]
    push_cast
    field_simp
    ring

section Arcs

variable {L R : SlicedChord n m → ℝ} {x : SlicedChord n m} {y : Fin k → SlicedChord n m}
  {A : Fin (k + 1) → ℤ} {S E : Fin (k + 1) → ℝ}

/-- The arcs of the boundary of a disc are next to the sides of its chord at infinity. -/
private theorem coe_eq_side (hm0 : 0 < m) (hj : ∀ c, β.Joins q i₀ (R c) (L c) c)
    (hx : ¬ x.IsLong → ∀ i, ¬ (y i).IsLong) {s : ZMod (2 * m)}
    (hs : (L x : Real.Angle) = wideAngle s)
    (hS : S = Fin.cons (L x) fun i => R (y i))
    (hE : E = fun j => (Fin.snoc (fun i => L (y i)) (R x) : Fin (k + 1) → ℝ) j +
      2 * Real.pi * n * A j) (j : Fin (k + 1)) :
    ∃ t, (t = s ∨ x.IsLong ∧ t = opposite s) ∧
      (E j : Real.Angle) = wideAngle t + (∑ i ∈ Finset.Iic j, (E i - S i) : ℝ) := by
  classical
  let w (i : Fin k) : Real.Angle := if (y i).IsLong then Real.pi else 0
  have hw (j : Fin (k + 1)) : Fin.partialSum w j = 0 ∨ x.IsLong ∧ Fin.partialSum w j = Real.pi := by
    induction j using Fin.induction with
    | zero => exact .inl (Fin.partialSum_zero w)
    | succ i ih =>
      rw [Fin.partialSum_succ]
      by_cases h1 : (y i).IsLong
      · have h2 : x.IsLong := by_contra fun h => hx h i h1
        have h3 : w i = Real.pi := if_pos h1
        rcases ih with h4 | ⟨-, h4⟩
        · exact .inr ⟨h2, by rw [h3, h4, zero_add]⟩
        · exact .inl (by rw [h3, h4, Real.Angle.coe_pi_add_coe_pi])
      · have h3 : w i = 0 := if_neg h1
        rwa [h3, add_zero]
  rw [coe_eq_add_sum (S := S) (E := E) (w := fun j => L x + Fin.partialSum w j)
    (by simp [hS]) (fun i => ?_) j, hs]
  · rcases hw j with h1 | ⟨h1, h2⟩
    · exact ⟨s, .inl rfl, by rw [h1, add_zero]⟩
    · exact ⟨opposite s, .inr ⟨h1, rfl⟩, by rw [h2, coe_wideAngle_opposite hm0]⟩
  · have h1 : (E i.castSucc : Real.Angle) = L (y i) := by
      rw [hE, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
      exact ⟨n * A i.castSucc, by push_cast; simp; ring⟩
    have h2 : (S i.succ : Real.Angle) = R (y i) := by rw [hS, Fin.cons_succ]
    rw [h1, h2, Fin.partialSum_succ, ← add_assoc, add_sub_cancel_left]
    by_cases h3 : (y i).IsLong
    · rw [(hj (y i)).coe_eq_add_pi hm0 h3, sub_add_cancel_left, Real.Angle.neg_coe_pi]
      exact (if_pos h3).symm
    · rw [(hj (y i)).coe_eq h3, sub_self]
      exact (if_neg h3).symm

/-- **How often a flat disc passes the cut** is seen from the ends of its letters. -/
theorem sum_class_eq (hρ : ∀ i j, (β.slot β.length).SameCycle i j) (h0 : i₀.val = 0) (hm0 : 1 < m)
    (hq : 2 < q) {I : Set ℝ} (hI : I = Ioo (9 / 2 * (Real.pi / (2 * m)))
      (9 / 2 * (Real.pi / (2 * m)) + 2 * Real.pi * n)) (hL : ∀ c, L c ∈ I) (hR : ∀ c, R c ∈ I)
    (hj : ∀ c, β.Joins q i₀ (R c) (L c) c) (hx : ¬ x.IsLong → ∀ i, ¬ (y i).IsLong)
    (hxb : (∃ s p, x = .b s p) ∨ ∃ s i j, x = .e s i j) (hS : S = Fin.cons (L x) fun i => R (y i))
    (hE : E = fun j => (Fin.snoc (fun i => L (y i)) (R x) : Fin (k + 1) → ℝ) j +
      2 * Real.pi * n * A j)
    (hG : ∀ j, |∑ i ∈ Finset.Iic j, (E i - S i)| ≤ Real.pi / (2 * m)) [Decidable
      ((∃ p, x = .b 1 p) ∨ ∃ i j, x = .e 1 i j ∨ x = .e (opposite 1) i j)] :
    ∑ j, A j = if (∃ p, x = .b 1 p) ∨ ∃ i j, x = .e 1 i j ∨ x = .e (opposite 1) i j then
      ((List.ofFn y).map (SlicedChord.firstEnds 2)).sum else 0 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm0
  have hval : (1 : ZMod (2 * m)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have hopp (s : ZMod (2 * m)) : opposite (opposite s) = s := by
    rw [opposite, opposite, add_assoc, ← Nat.cast_add, ← two_mul, ZMod.natCast_self, add_zero]
  set u := Real.pi / (2 * m) with hu
  have hu0 : 0 < u := by positivity
  have hS' (j) : S j ∈ I := by
    rw [hS]
    exact Fin.cases (hL x) (fun i => hR _) j
  set E' : Fin (k + 1) → ℝ := Fin.snoc (fun i => L (y i)) (R x) with hE'
  have hE'' (j) : E' j ∈ I := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hE', Fin.snoc_last]
      exact hR x
    · rw [hE', Fin.snoc_castSucc]
      exact hL _
  have hprev (j) : |∑ i ∈ Finset.Iic j, (E i - S i) - (E j - S j)| ≤ u := by
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [sum_Iic_zero, sub_self, abs_zero]
      exact hu0.le
    · rw [sum_Iic_succ, add_sub_cancel_right]
      exact hG _
  obtain ⟨s, hs, hC⟩ : ∃ s : ZMod (2 * m), (L x : Real.Angle) = wideAngle s ∧
      (((∃ p, x = .b 1 p) ∨ ∃ i j, x = .e 1 i j ∨ x = .e (opposite 1) i j) ↔
        s = 1 ∨ x.IsLong ∧ opposite s = 1) := by
    have key {T : ℝ} {s : ZMod (2 * m)} {a : Fin n} (h : β.HasNumber q i₀ T s 0 a) :
        (T : Real.Angle) = wideAngle s := by
      obtain ⟨l, rfl, -⟩ := h
      exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨l, by ring⟩
    rcases hxb with ⟨s, p, rfl⟩ | ⟨s, i, j, rfl⟩
    · exact ⟨s, key (hj (.b s p)).2, by simp [SlicedChord.IsLong]⟩
    · refine ⟨opposite s, key (hj (.e s i j)).2, ?_⟩
      constructor
      · rintro (⟨p, h⟩ | ⟨i', j', h | h⟩)
        · cases h
        · obtain ⟨rfl, -, -⟩ := SlicedChord.e.inj h
          exact .inr ⟨trivial, hopp 1⟩
        · obtain ⟨rfl, -, -⟩ := SlicedChord.e.inj h
          exact .inl (hopp 1)
      · rintro (h | ⟨-, h⟩)
        · exact .inr ⟨i, j, .inr (by rw [← h, hopp])⟩
        · exact .inr ⟨i, j, .inl (by rw [← h, hopp])⟩
  have harc {c : ZMod (2 * m)} {v : ℝ} (hc : 0 < c.val)
      (hv : v ∈ Ioo (2 * c.val + 1 : ℝ) (2 * c.val + 3))
      (hsc : ∀ t, (t = s ∨ x.IsLong ∧ t = opposite s) → t ≠ c) (j) {a b : ℤ}
      (h1 : S j + 2 * Real.pi * n * a ∈ Ico (v * u) (v * u + 2 * Real.pi * n))
      (h2 : E' j + 2 * Real.pi * n * b ∈ Ico (v * u) (v * u + 2 * Real.pi * n)) : A j = b - a := by
    obtain ⟨t, ht, h3⟩ := coe_eq_side (by omega) hj hx hs hS hE j
    obtain ⟨r, hr, h4⟩ := exists_wideAngle_eq (by omega) hc hv (hsc t ht)
    have h5 := _root_.abs_le.1 (hG j)
    have h6 := _root_.abs_le.1 (hprev j)
    have h7 := eq_zero_of_avoids (r := r) (G := ∑ i ∈ Finset.Iic j, (E i - S i) - (E j - S j))
      (G' := ∑ i ∈ Finset.Iic j, (E i - S i)) (A := A j - b + a) h1 h2 ?_
      ⟨by linarith [hr.1], by linarith [hr.2]⟩ ⟨by linarith [hr.1], by linarith [hr.2]⟩ ?_
    · omega
    · have h8 : ((S j + 2 * Real.pi * n * a : ℝ) : Real.Angle) = S j :=
        Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨n * a, by push_cast; ring⟩
      have h9 : (S j : Real.Angle) = E j - (E j - S j : ℝ) := by
        rw [← Real.Angle.coe_sub, sub_sub_cancel]
      rw [h8, h9, h3, h4, ← Real.Angle.coe_add, ← Real.Angle.coe_sub, add_sub_assoc]
    · have h8 : E j = E' j + 2 * Real.pi * n * A j := congrFun hE j
      rw [h8]
      push_cast
      ring
  split_ifs with h1
  · have h2 := val_two hm0
    let δ (T : ℝ) : ℤ := if T < 11 / 2 * u then 1 else 0
    have hu1 : u ≤ 2 * Real.pi * n := by
      have h3 : 2 * Real.pi = 4 * m * u := by rw [hu]; field_simp; norm_num
      have h4 : (1 : ℝ) ≤ n := by exact_mod_cast i₀.pos
      have h5 : (2 * 1 : ℝ) ≤ m * n := mul_le_mul hm' h4 zero_le_one (by positivity)
      rw [h3]
      nlinarith
    have hIco {T : ℝ} (hT : T ∈ I) : T + 2 * Real.pi * n * δ T ∈
        Ico (11 / 2 * u) (11 / 2 * u + 2 * Real.pi * n) := by
      rw [hI] at hT
      simp only [δ]
      split_ifs with h3
      · rw [Int.cast_one, mul_one]
        constructor <;> linarith [hT.1]
      · rw [Int.cast_zero, mul_zero, add_zero]
        exact ⟨not_lt.1 h3, by linarith [hT.2]⟩
    have h3 (j) : A j = δ (E' j) - δ (S j) := by
      refine harc (c := 2) (by omega) (by rw [h2]; norm_num) ?_ j (hIco (hS' j)) (hIco (hE'' j))
      have h4 : (1 : ZMod (2 * m)) ≠ 2 := fun h => by simpa [hval, h2] using congrArg ZMod.val h
      have h5 : opposite (1 : ZMod (2 * m)) ≠ 2 := fun h => by
        have h6 : ((m : ℕ) : ZMod (2 * m)) = 1 :=
          add_left_cancel (h.trans one_add_one_eq_two.symm)
        have h7 := congrArg ZMod.val h6
        rw [ZMod.val_natCast_of_lt (by omega), hval] at h7
        omega
      rintro t (rfl | ⟨h6, rfl⟩)
      · rcases hC.1 h1 with rfl | ⟨-, h6⟩
        · exact h4
        · rwa [← hopp t, h6]
      · rcases hC.1 h1 with rfl | ⟨-, h6⟩
        · exact h5
        · rwa [h6]
    have h4 (c) : c.firstEnds 2 = δ (L c) - δ (R c) :=
      firstEnds_eq hρ h0 hm0 hq hI (hR c) (hL c) (hj c)
    have h5 : x.firstEnds 2 = 0 := by
      rcases hxb with ⟨s, p, rfl⟩ | ⟨s, i, j, rfl⟩ <;> rfl
    rw [List.map_ofFn, List.sum_ofFn, Finset.sum_congr rfl fun j _ => h3 j, Finset.sum_sub_distrib,
      Fin.sum_univ_castSucc, Fin.sum_univ_succ fun j => δ (S j)]
    simp only [hE', hS, Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ,
      Function.comp_apply, h4, Finset.sum_sub_distrib]
    rw [h4] at h5
    linarith
  · rw [hC, not_or] at h1
    refine Finset.sum_eq_zero fun j _ => ?_
    have hIco {T : ℝ} (hT : T ∈ I) : T + 2 * Real.pi * n * (0 : ℤ) ∈
        Ico (9 / 2 * u) (9 / 2 * u + 2 * Real.pi * n) := by
      rw [Int.cast_zero, mul_zero, add_zero]
      exact Ioo_subset_Ico_self (hI ▸ hT)
    refine harc (c := 1) (by omega) (by rw [hval]; norm_num) ?_ j (hIco (hS' j)) (hIco (hE'' j))
    rintro t (rfl | ⟨h2, rfl⟩)
    exacts [h1.1, fun h3 => h1.2 ⟨h2, h3⟩]

/-- **Half turns over the resting half** do not pass the cut. -/
theorem class_eq_zero (hm0 : 2 < m) {I : Set ℝ} (hI : I = Ioo (9 / 2 * (Real.pi / (2 * m)))
      (9 / 2 * (Real.pi / (2 * m)) + 2 * Real.pi * n)) (hL : ∀ c, L c ∈ I) (hR : ∀ c, R c ∈ I)
    (hj : ∀ c, β.Joins q i₀ (R c) (L c) c) (hy : ∀ i, ¬ (y i).IsLong) {σ : ℤˣ} {a b : Fin n}
    (hx : x = .c (restSlice m σ) a b) (hS : S = Fin.cons (L x) fun i => R (y i))
    (hE : E = fun j => (Fin.snoc (fun i => L (y i)) (R x) : Fin (k + 1) → ℝ) j +
      2 * Real.pi * n * A j)
    (hG : ∀ j, σ * ∑ i ∈ Finset.Iic j, (E i - S i) ∈ Icc (-(Real.pi / m)) (Real.pi + Real.pi / m))
    (j : Fin (k + 1)) : A j = 0 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm0
  have hpi := Real.pi_pos
  set u := Real.pi / (2 * m) with hu
  have hu0 : 0 < u := by positivity
  have h3 : 2 * Real.pi = 4 * m * u := by rw [hu]; field_simp; norm_num
  have h4 : Real.pi / m = 2 * u := by rw [hu]; field_simp
  clear_value u
  obtain ⟨r, hr, hLx⟩ : ∃ r, (r = (2 * m - 7 / 2) * u ∧ σ = 1 ∨ r = (4 * m - 7 / 2) * u ∧ σ = -1) ∧
      (L x : Real.Angle) = (9 / 2 * u + r : ℝ) := by
    have h5 := hj x
    rw [hx] at h5
    obtain ⟨l, h6, -⟩ := h5.2
    rw [← hx, wideAngle, ← hu] at h6
    rcases Int.units_eq_one_or σ with rfl | rfl
    · refine ⟨_, .inl ⟨rfl, rfl⟩, Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨l, ?_⟩⟩
      rw [h6, restSlice, if_pos rfl, opposite, zero_add, ZMod.val_natCast_of_lt (by omega)]
      ring
    · refine ⟨_, .inr ⟨rfl, rfl⟩, Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨l - 1, ?_⟩⟩
      rw [h6, restSlice, if_neg (by decide), opposite, ← Nat.cast_add, ← two_mul, ZMod.natCast_self,
        ZMod.val_zero]
      push_cast
      linear_combination h3
  have hmem {g : ℝ} (hg : σ * g ∈ Icc (-(Real.pi / m)) (Real.pi + Real.pi / m)) :
      r + g ∈ Ico 0 (2 * Real.pi) := by
    rw [h4] at hg
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at hg <;> constructor <;>
      nlinarith [hg.1, hg.2]
  have hprev : σ * (∑ i ∈ Finset.Iic j, (E i - S i) - (E j - S j)) ∈
      Icc (-(Real.pi / m)) (Real.pi + Real.pi / m) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [sum_Iic_zero, sub_self, mul_zero, h4]
      constructor <;> linarith
    · rw [sum_Iic_succ, add_sub_cancel_right]
      exact hG _
  have hIco {T : ℝ} (hT : T ∈ I) : T ∈ Ico (9 / 2 * u) (9 / 2 * u + 2 * Real.pi * n) :=
    Ioo_subset_Ico_self (hI ▸ hT)
  have h5 := coe_eq_add_sum (S := S) (E := E) (w := fun _ => L x) (by simp [hS]) (fun i => ?_) j
  · refine eq_zero_of_avoids (S := S j)
      (E := (Fin.snoc (fun i => L (y i)) (R x) : Fin (k + 1) → ℝ) j) (hIco ?_) (hIco ?_) ?_
      (hmem hprev) (hmem (hG j)) ?_
    · rw [hS]
      exact Fin.cases (hL x) (fun i => hR _) j
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [Fin.snoc_last]
        exact hR x
      · rw [Fin.snoc_castSucc]
        exact hL _
    · have h9 : (S j : Real.Angle) = E j - (E j - S j : ℝ) := by
        rw [← Real.Angle.coe_sub, sub_sub_cancel]
      rw [h9, h5, hLx, ← Real.Angle.coe_add, ← Real.Angle.coe_sub, add_sub_assoc]
    · rw [← congrFun hE j]
      ring
  · have h1 : (E i.castSucc : Real.Angle) = L (y i) := by
      rw [hE, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
      exact ⟨n * A i.castSucc, by push_cast; simp; ring⟩
    rw [h1, hS, Fin.cons_succ, (hj (y i)).coe_eq (hy i), sub_self, sub_self]

end Arcs

end Blocks

end KnotContact.Thin

end
