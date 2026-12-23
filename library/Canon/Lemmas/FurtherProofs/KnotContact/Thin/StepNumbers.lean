/-
The numbers of the strands of a thin knot in the steps of a braid word.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FlatWords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Slots

/-!
# Numbers in the steps of a braid word

The strands of a thin knot along a braid word in blocks are numbered in each step, and the numbers
change after the last step of a block.  A place on the strands is given by a step, the distance from
its wide slice and a number.  So the chords near a wide slice have the names of `Blocks.beside` and
`Blocks.besideLong`, with the numbers of the strands in this step.

## Main definitions

* `KnotContact.Thin.Blocks.HasNumber`: the number of a place on the strands.
* `KnotContact.Thin.Blocks.Joins`: the places of the ends of a chord.

## Main results

* `KnotContact.Thin.Blocks.HasNumber.next`: the numbers in the next step.
* `KnotContact.Thin.Blocks.Joins.mem_arcChords`: the short chords along an arc.
* `KnotContact.Thin.Blocks.Joins.exists_mem_beside`,
  `KnotContact.Thin.Blocks.Joins.exists_mem_besideLong`: the chords near a wide slice.
-/

open Set

noncomputable section

namespace KnotContact.Thin.Blocks

variable {n m : ℕ} {β : Blocks n} {q : ℕ}

section Slices

variable (hm : β.length * q = m) (hm0 : 0 < m)
include hm hm0

/-- The strands rest in the second half of the circle. -/
theorem getD_eq_none {j : ℕ} (hj : m ≤ j) : β.getD (j / q) none = none := by
  refine List.getD_eq_default _ _ ((Nat.le_div_iff_mul_le ?_).2 (hm.trans_le hj))
  exact Nat.pos_of_mul_pos_left (hm.symm ▸ hm0)

/-- Strands turn about each other in one half of the circle only. -/
theorem letter_eq_none_or (s : ZMod (2 * m)) :
    β.letter q s = none ∨ β.letter q (opposite s) = none := by
  have : NeZero (2 * m) := ⟨by omega⟩
  obtain h1 | h1 := le_or_gt m s.val
  · exact .inl (getD_eq_none hm hm0 h1)
  · refine .inr (getD_eq_none hm hm0 ?_)
    rw [opposite, ZMod.val_add, ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- The next wide slice and the strands there.  At the end of the circle they change places. -/
private theorem exists_next (s : ZMod (2 * m)) :
    ∃ w : ℤ, wideAngle (s + 1) = wideAngle s + Real.pi / m - w * (2 * Real.pi) ∧
      ∀ i, β.strandAt q (s + 1) (β.renumber q s i) =
        (β.slot β.length ^ w) (β.strandAt q s i) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have h1 (i : Fin n) : β.renumber q s i = β.slot ((s.val + 1) / q) (β.strandAt q s i) := by
    rw [← renumber_slot β (ZMod.val_lt s), ZMod.natCast_zmod_val]
    exact congrArg _ (Equiv.apply_symm_apply _ _).symm
  have h2 : (s + 1).val = (s.val + 1) % (2 * m) := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  obtain h3 | h3 := (Nat.succ_le_of_lt (ZMod.val_lt s)).lt_or_eq
  · rw [Nat.mod_eq_of_lt h3] at h2
    refine ⟨0, ?_, fun i => ?_⟩
    · rw [wideAngle, wideAngle, h2]
      push_cast
      field_simp
      ring
    · rw [h1, strandAt, h2]
      exact Equiv.symm_apply_apply _ _
  · rw [← Nat.succ_eq_add_one, h3, Nat.mod_self] at h2
    refine ⟨1, ?_, fun i => ?_⟩
    · have h4 : (s.val : ℝ) = 2 * m - 1 := by
        rw [eq_sub_iff_add_eq]
        exact_mod_cast h3
      rw [wideAngle, wideAngle, h2, h4]
      field_simp
      ring
    · have h5 : β.length ≤ (s.val + 1) / q := by
        rw [Nat.le_div_iff_mul_le (Nat.pos_of_mul_pos_left (hm.symm ▸ hm0))]
        omega
      rw [h1, β.slot_of_length_le h5, strandAt, h2, Nat.zero_div, zpow_one]
      rfl

end Slices

/-- At the parameter `T` the strand `i₀` has the number `a` in the step `s`, and `g` is the distance
from the wide slice. -/
def HasNumber (β : Blocks n) (q : ℕ) (i₀ : Fin n) (T : ℝ) (s : ZMod (2 * m)) (g : ℝ) (a : Fin n) :
    Prop :=
  ∃ k : ℤ, T = wideAngle s + g + k * (2 * Real.pi) ∧
    (β.slot β.length ^ k) i₀ = β.strandAt q s a

namespace HasNumber

variable {i₀ : Fin n} {T g g' : ℝ} {s s' : ZMod (2 * m)} {a b : Fin n}

theorem unique (ha : β.HasNumber q i₀ T s g a) (hb : β.HasNumber q i₀ T s g b) : a = b := by
  obtain ⟨k, hk, ha⟩ := ha
  obtain ⟨l, hl, hb⟩ := hb
  obtain rfl : k = l := by
    have h1 := add_left_cancel (hk.symm.trans hl)
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h1
  exact (β.strandAt q s).injective (ha.symm.trans hb)

theorem add (h : β.HasNumber q i₀ T s g a) (δ : ℝ) : β.HasNumber q i₀ (T + δ) s (g + δ) a := by
  obtain ⟨k, rfl, h⟩ := h
  exact ⟨k, by ring, h⟩

theorem exists_of_eq {k : ℤ} (h : T = wideAngle s + g + k * (2 * Real.pi)) :
    ∃ a, β.HasNumber q i₀ T s g a :=
  ⟨(β.strandAt q s).symm ((β.slot β.length ^ k) i₀), k, h, (Equiv.apply_symm_apply _ _).symm⟩

/-- One place in two steps. -/
theorem exists_int (hm0 : 0 < m) (h : β.HasNumber q i₀ T s g a)
    (h' : β.HasNumber q i₀ T s' g' b) : ∃ k : ℤ, s' = s + k ∧ g = g' + k * (Real.pi / m) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  obtain ⟨k, hk, -⟩ := h
  obtain ⟨l, hl, -⟩ := h'
  refine ⟨s'.val - s.val + (2 * m : ℕ) * (l - k), ?_, ?_⟩
  · rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
    simp
  · rw [hk] at hl
    simp only [wideAngle] at hl
    push_cast
    field_simp at hl ⊢
    linear_combination hl

/-- A place in another step. -/
theorem exists_shift (hm0 : 0 < m) (h : β.HasNumber q i₀ T s g a) (k : ℤ) :
    ∃ b, β.HasNumber q i₀ T (s + (k : ZMod (2 * m))) (g - k * (Real.pi / m)) b := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  obtain ⟨l, rfl, -⟩ := h
  obtain ⟨w, hw⟩ : ((2 * m : ℕ) : ℤ) ∣ (s + k : ZMod (2 * m)).val - (s.val + k) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  have hw' : ((s + k : ZMod (2 * m)).val : ℝ) = s.val + k + 2 * m * w := by
    rw [sub_eq_iff_eq_add'] at hw
    exact_mod_cast hw
  refine exists_of_eq (k := l - w) ?_
  rw [wideAngle, wideAngle, hw']
  push_cast
  field_simp
  ring

theorem cos_eq (hm0 : 0 < m) (h : β.HasNumber q i₀ T s (-(Real.pi / (2 * m))) a) :
    Real.cos (2 * m * T) = -1 := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  obtain ⟨k, rfl, -⟩ := h
  have h1 : 2 * m * (wideAngle s + -(Real.pi / (2 * m)) + k * (2 * Real.pi)) =
      Real.pi + (s.val + 2 * m * k : ℤ) * (2 * Real.pi) := by
    rw [wideAngle]
    push_cast
    field_simp
    ring
  rw [h1, Real.cos_add_int_mul_two_pi, Real.cos_pi]

variable (hm : β.length * q = m) (hm0 : 0 < m)
include hm hm0

/-- The numbers in the next step. -/
theorem next : β.HasNumber q i₀ T (s + 1) (g - Real.pi / m) (β.renumber q s a) ↔
    β.HasNumber q i₀ T s g a := by
  obtain ⟨w, hw, h⟩ := exists_next hm hm0 s
  constructor
  · rintro ⟨k, hk, hk'⟩
    refine ⟨k - w, ?_, ?_⟩
    · rw [hk, hw]
      push_cast
      ring
    · rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, hk', h, zpow_neg]
      exact Equiv.symm_apply_apply _ _
  · rintro ⟨k, hk, hk'⟩
    refine ⟨w + k, ?_, ?_⟩
    · rw [hk, hw]
      push_cast
      ring
    · rw [h, zpow_add, Equiv.Perm.mul_apply, hk']

/-- A place near the wide slice of `s` that is known to be at a slice. -/
theorem eq_or_eq (h : β.HasNumber q i₀ T s g a) (hg : |g| ≤ Real.pi / (2 * m))
    (h' : β.HasNumber q i₀ T s' g' b) (hg' : g' = -(Real.pi / (2 * m)) ∨ g' = 0) :
    (s' = s ∧ g' = g ∧ b = a) ∨
      s' = s + 1 ∧ g' = g - Real.pi / m ∧ g' = -(Real.pi / (2 * m)) ∧ b = β.renumber q s a := by
  obtain ⟨k, hs, hk⟩ := h.exists_int hm0 h'
  have hu : 0 < Real.pi / (2 * m) := by positivity
  rw [abs_le, hk, show Real.pi / m = 2 * (Real.pi / (2 * m)) by field_simp] at hg
  have h1 : (-1 : ℝ) < k ∧ (k : ℝ) < 2 := by
    constructor <;> by_contra! h1 <;> rcases hg' with rfl | rfl <;> nlinarith
  obtain rfl | rfl : k = 0 ∨ k = 1 := by
    have h2 : -1 < k := by exact_mod_cast h1.1
    have h3 : k < 2 := by exact_mod_cast h1.2
    omega
  · obtain rfl : s' = s := by simpa using hs
    obtain rfl : g = g' := by simpa using hk
    exact .inl ⟨rfl, rfl, h'.unique h⟩
  · obtain rfl : s' = s + 1 := by simpa using hs
    rw [Int.cast_one, one_mul] at hk hg
    obtain rfl : g' = g - Real.pi / m := by linarith
    refine .inr ⟨rfl, rfl, ?_, h'.unique ((next hm hm0).2 h)⟩
    rcases hg' with h4 | h4 <;> linarith

end HasNumber

/-- The chord with the name `y` begins at the parameter `S` of the strand `i₀` and ends at `E`. -/
def Joins (β : Blocks n) (q : ℕ) (i₀ : Fin n) (S E : ℝ) : SlicedChord n m → Prop
  | .a s p => β.HasNumber q i₀ S s (-(Real.pi / (2 * m))) p.1.2 ∧
      β.HasNumber q i₀ E s (-(Real.pi / (2 * m))) p.1.1
  | .b s p => β.HasNumber q i₀ S s 0 p.1.2 ∧ β.HasNumber q i₀ E s 0 p.1.1
  | .c s i j => β.HasNumber q i₀ S s (-(Real.pi / (2 * m))) j ∧
      β.HasNumber q i₀ E (opposite s) (-(Real.pi / (2 * m))) i
  | .e s i j => β.HasNumber q i₀ S s 0 j ∧ β.HasNumber q i₀ E (opposite s) 0 i

namespace Joins

variable {i₀ : Fin n} {S E g : ℝ} {s : ZMod (2 * m)} {a : Fin n} {y : SlicedChord n m}

/-- Both ends of a short chord are at the same angle. -/
theorem coe_eq (h : β.Joins q i₀ S E y) (hy : ¬ y.IsLong) : (S : Real.Angle) = E := by
  have key {g : ℝ} {s : ZMod (2 * m)} {a b : Fin n} (h : β.HasNumber q i₀ S s g a)
      (h' : β.HasNumber q i₀ E s g b) : (S : Real.Angle) = E := by
    obtain ⟨k, rfl, -⟩ := h
    obtain ⟨l, rfl, -⟩ := h'
    exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨k - l, by push_cast; ring⟩
  rcases y with ⟨s', p⟩ | ⟨s', p⟩ | ⟨s', i, j⟩ | ⟨s', i, j⟩
  exacts [key h.1 h.2, key h.1 h.2, absurd trivial hy, absurd trivial hy]

/-- The ends of a long chord are at opposite angles. -/
theorem coe_eq_add_pi (hm0 : 0 < m) (h : β.Joins q i₀ S E y) (hy : y.IsLong) :
    (E : Real.Angle) = S + Real.pi := by
  have key {g : ℝ} {s : ZMod (2 * m)} {a b : Fin n} (h : β.HasNumber q i₀ S s g a)
      (h' : β.HasNumber q i₀ E (opposite s) g b) : (E : Real.Angle) = S + Real.pi := by
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
    obtain ⟨-, k, rfl, -⟩ := h.exists_shift hm0 m
    obtain ⟨l, rfl, -⟩ := h'
    rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub, opposite]
    refine ⟨l - k, ?_⟩
    push_cast
    field_simp
    ring
  rcases y with ⟨s', p⟩ | ⟨s', p⟩ | ⟨s', i, j⟩ | ⟨s', i, j⟩
  exacts [absurd hy id, absurd hy id, key h.1 h.2, key h.1 h.2]

/-- The short chords along an arc. -/
theorem mem_arcChords {l : ℕ} (hm0 : 0 < m) (h : β.Joins q i₀ S E y) (hy : ¬ y.IsLong)
    (hE : β.HasNumber q i₀ E s g a)
    (hg : g ∈ Icc (-(Real.pi / (2 * m))) (l * (Real.pi / m) - Real.pi / (2 * m))) :
    y ∈ arcChords s l := by
  have hu : 0 < Real.pi / (2 * m) := by positivity
  have h1 : Real.pi / m = 2 * (Real.pi / (2 * m)) := by field_simp
  rw [h1] at hg
  have key {g' : ℝ} {k : ℤ} (hg' : g' ∈ Icc (-(Real.pi / (2 * m))) 0)
      (hk : g = g' + k * (Real.pi / m)) : ∃ k' : ℕ, (k' : ℤ) = k ∧ k' ≤ l ∧ (g' = 0 → k' < l) := by
    obtain ⟨h2, h3⟩ := hg
    rw [h1] at hk
    have h4 : -1 < k := by
      have : (-1 : ℝ) < k := by nlinarith [hg'.2]
      exact_mod_cast this
    lift k to ℕ using by omega
    refine ⟨k, rfl, ?_, fun h5 => ?_⟩
    · have : (k : ℝ) ≤ l := by
        rw [hk] at h3
        push_cast at h3
        nlinarith [hg'.1]
      exact_mod_cast this
    · have : (k : ℝ) < l := by
        rw [hk, h5] at h3
        push_cast at h3
        nlinarith
      exact_mod_cast this
  rcases y with ⟨s', p⟩ | ⟨s', p⟩ | ⟨s', i, j⟩ | ⟨s', i, j⟩
  · obtain ⟨k, rfl, hk⟩ := hE.exists_int hm0 h.2
    obtain ⟨k', rfl, hk', -⟩ := key ⟨le_rfl, by linarith⟩ hk
    exact .inl ⟨k', hk', p, by simp⟩
  · obtain ⟨k, rfl, hk⟩ := hE.exists_int hm0 h.2
    obtain ⟨k', rfl, -, hk'⟩ := key ⟨by linarith, le_rfl⟩ hk
    exact .inr ⟨k', hk' rfl, p, by simp⟩
  · exact absurd trivial hy
  · exact absurd trivial hy

variable (hm : β.length * q = m) (hm0 : 0 < m)
include hm hm0

/-- The short chords near a wide slice. -/
theorem exists_mem_beside (h : β.Joins q i₀ S E y) (hy : ¬ y.IsLong)
    (hE : β.HasNumber q i₀ E s g a) (hg : |g| ≤ Real.pi / (2 * m)) :
    ∃ b, ∃ hab : a ≠ b, β.HasNumber q i₀ S s g b ∧ y ∈ β.beside q s ⟨(a, b), hab⟩ := by
  rcases y with ⟨s', p⟩ | ⟨s', p⟩ | _ | _
  · obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, hg', -, hp⟩ := hE.eq_or_eq hm hm0 hg h.2 (.inl rfl)
    · exact ⟨_, p.2, h.1, .inl rfl⟩
    · obtain ⟨b, hb⟩ := (β.renumber q s).surjective p.1.2
      refine ⟨b, fun e => p.2 (by rw [hp, ← hb, e]), ?_, .inr (.inr ?_)⟩
      · rw [← HasNumber.next hm hm0, ← hg', hb]
        exact h.1
      · rw [NgDGA.pairMap]
        congr 1
        exact Subtype.ext (Prod.ext hp hb.symm)
  · obtain ⟨rfl, rfl, rfl⟩ | ⟨-, -, h1, -⟩ := hE.eq_or_eq hm hm0 hg h.2 (.inr rfl)
    · exact ⟨_, p.2, h.1, .inr (.inl rfl)⟩
    · have : 0 < Real.pi / (2 * m) := by positivity
      linarith
  · exact absurd trivial hy
  · exact absurd trivial hy

/-- The long chords near a wide slice. -/
theorem exists_mem_besideLong (h : β.Joins q i₀ S E y) (hy : y.IsLong)
    (hE : β.HasNumber q i₀ E (opposite s) g a) (hg : |g| ≤ Real.pi / (2 * m)) :
    ∃ b, β.HasNumber q i₀ S s g b ∧ y ∈ β.besideLong q s a b := by
  have hopp {s' t : ZMod (2 * m)} (h : opposite s' = opposite s + t) : s' = s + t := by
    rw [opposite, opposite, add_right_comm] at h
    exact add_right_cancel h
  rcases y with _ | _ | ⟨s', i, j⟩ | ⟨s', i, j⟩
  · exact absurd hy id
  · exact absurd hy id
  · obtain ⟨hs, rfl, rfl⟩ | ⟨hs, hg', -, hp⟩ := hE.eq_or_eq hm hm0 hg h.2 (.inl rfl)
    · obtain rfl : s' = s := by simpa using hopp (t := 0) (by simpa using hs)
      exact ⟨_, h.1, .inl rfl⟩
    · obtain rfl := hopp hs
      obtain ⟨b, hb⟩ := (β.renumber q s).surjective j
      refine ⟨b, ?_, .inr (.inr ?_)⟩
      · rw [← HasNumber.next hm hm0, ← hg', hb]
        exact h.1
      · rw [hp, hb]
        rfl
  · obtain ⟨hs, rfl, rfl⟩ | ⟨-, -, h1, -⟩ := hE.eq_or_eq hm hm0 hg h.2 (.inr rfl)
    · obtain rfl : s' = s := by simpa using hopp (t := 0) (by simpa using hs)
      exact ⟨_, h.1, .inr (.inl rfl)⟩
    · have : 0 < Real.pi / (2 * m) := by positivity
      linarith

end Joins

end KnotContact.Thin.Blocks

end
