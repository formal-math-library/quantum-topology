/-
The numbers of the strands along the boundary of a disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.StepNumbers

/-!
# Numbers along a boundary

The boundary of a disc of the quadric goes along arcs of a thin knot, from the parameter `S j` to
`E j`, and jumps between them by the chords `y i`.  If it stays between two slices, the strands have
numbers all along the boundary.  If it goes over half of the circle, the chords are those of a half
turn; and where the strands rest, they all join the same two numbers.

## Main results

* `KnotContact.Thin.Blocks.exists_numbers`: numbers between two slices.
* `KnotContact.Thin.Blocks.mem_halfChords`: the chords of a half turn.
* `KnotContact.Thin.Blocks.pair_of_rest`: the chord of a half turn where the strands rest.
-/

open Set Braid

noncomputable section

namespace KnotContact.Thin.Blocks

variable {n m k : ℕ} {β : Blocks n} {q : ℕ} {i₀ : Fin n} {S E : Fin (k + 1) → ℝ}

theorem sum_Iic_zero (F : Fin (k + 1) → ℝ) : ∑ j ∈ Finset.Iic 0, F j = F 0 := by
  rw [show Finset.Iic (0 : Fin (k + 1)) = {0} from rfl, Finset.sum_singleton]

theorem sum_Iic_succ (F : Fin (k + 1) → ℝ) (i : Fin k) :
    ∑ j ∈ Finset.Iic i.succ, F j = ∑ j ∈ Finset.Iic i.castSucc, F j + F i.succ := by
  have h1 : Finset.Iic i.succ = insert i.succ (Finset.Iic i.castSucc) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc]
    omega
  rw [h1, Finset.sum_insert (by simp [Fin.le_def]), add_comm]

/-- Angles along a boundary, if they jump between the arcs like the angles `w`. -/
theorem coe_eq_add_sum {w : Fin (k + 1) → Real.Angle} (h0 : S 0 = w 0)
    (h : ∀ i : Fin k, (S i.succ : Real.Angle) - E i.castSucc = w i.succ - w i.castSucc)
    (j : Fin (k + 1)) : (E j : Real.Angle) = w j + (∑ i ∈ Finset.Iic j, (E i - S i) : ℝ) := by
  induction j using Fin.induction with
  | zero => rw [sum_Iic_zero, ← h0, ← Real.Angle.coe_add, add_sub_cancel]
  | succ i ih =>
    rw [sum_Iic_succ, Real.Angle.coe_add, Real.Angle.coe_sub, ← sub_add_cancel (w i.succ)
      (w i.castSucc), ← h i, ih]
    abel

variable {y : Fin k → SlicedChord n m}

/-- The numbers of the strands along a boundary that stays between two slices. -/
theorem exists_numbers {side : Fin (k + 1) → ZMod (2 * m)} {a : Fin n} (hm : β.length * q = m)
    (hm0 : 0 < m) (hy : ∀ i, β.Joins q i₀ (S i.succ) (E i.castSucc) (y i))
    (hside : ∀ i, ((y i).IsLong → side i.castSucc = opposite (side i.succ)) ∧
      (¬ (y i).IsLong → side i.castSucc = side i.succ))
    (h0 : β.HasNumber q i₀ (S 0) (side 0) 0 a)
    (hG : ∀ j, |∑ i ∈ Finset.Iic j, (E i - S i)| ≤ Real.pi / (2 * m)) :
    ∃ c : Fin (k + 1) → Fin n, c 0 = a ∧
      (∀ j, β.HasNumber q i₀ (E j) (side j) (∑ i ∈ Finset.Iic j, (E i - S i)) (c j)) ∧
      ∀ i : Fin k, β.HasNumber q i₀ (S i.succ) (side i.succ)
        (∑ j ∈ Finset.Iic i.castSucc, (E j - S j)) (c i.succ) := by
  have h1 (j : Fin (k + 1)) :
      ∃ b, β.HasNumber q i₀ (E j) (side j) (∑ i ∈ Finset.Iic j, (E i - S i)) b := by
    induction j using Fin.induction with
    | zero => exact ⟨a, by simpa [sum_Iic_zero] using h0.add (E 0 - S 0)⟩
    | succ i ih =>
      obtain ⟨b, hb⟩ := ih
      have h2 : ∃ b, β.HasNumber q i₀ (S i.succ) (side i.succ)
          (∑ j ∈ Finset.Iic i.castSucc, (E j - S j)) b := by
        by_cases h3 : (y i).IsLong
        · rw [(hside i).1 h3] at hb
          obtain ⟨b', hb', -⟩ := (hy i).exists_mem_besideLong hm hm0 h3 hb (hG _)
          exact ⟨b', hb'⟩
        · rw [(hside i).2 h3] at hb
          obtain ⟨b', -, hb', -⟩ := (hy i).exists_mem_beside hm hm0 h3 hb (hG _)
          exact ⟨b', hb'⟩
      obtain ⟨b', hb'⟩ := h2
      have h3 := hb'.add (E i.succ - S i.succ)
      rw [add_sub_cancel, ← sum_Iic_succ] at h3
      exact ⟨b', h3⟩
  choose c hc using h1
  refine ⟨c, (hc 0).unique ?_, hc, fun i => ?_⟩
  · simpa [sum_Iic_zero] using h0.add (E 0 - S 0)
  · have h2 := (hc i.succ).add (S i.succ - E i.succ)
    rw [sum_Iic_succ] at h2
    convert h2 using 1 <;> ring

/-- The chords of a half turn round the axis. -/
theorem mem_halfChords (hm0 : 0 < m) {x : SlicedChord n m} (hx : x.IsLong)
    (hj : β.Joins q i₀ (E (Fin.last k)) (S 0) x)
    (hy : ∀ i, β.Joins q i₀ (S i.succ) (E i.castSucc) (y i)) (hshort : ∀ i, ¬ (y i).IsLong) {σ : ℤˣ}
    (hE : ∀ i, σ * ∑ j ∈ Finset.Iic i, (E j - S j) ∈
      Icc (-(3 * Real.pi / (2 * m))) (Real.pi + 3 * Real.pi / (2 * m)))
    (hE' : ∀ s i j, x = .c s i j → ∀ i, σ * ∑ j ∈ Finset.Iic i, (E j - S j) ∈
      Icc (-(Real.pi / m)) (Real.pi + Real.pi / m)) (i : Fin k) : y i ∈ x.halfChords σ := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have key {s : ZMod (2 * m)} {g : ℝ} {a : Fin n} {l : ℕ}
      (h : β.HasNumber q i₀ (S 0) (opposite s) g a)
      (hl : l * (Real.pi / m) = Real.pi + 3 * (Real.pi / m) + 2 * g)
      (hE : ∀ i, σ * ∑ j ∈ Finset.Iic i, (E j - S j) ∈
        Icc (-g - 3 * Real.pi / (2 * m)) (Real.pi + g + 3 * Real.pi / (2 * m))) :
      y i ∈ arcChords ((if σ = 1 then opposite s else s) - 1) l := by
    have h1 : Real.pi / m = 2 * (Real.pi / (2 * m)) := by field_simp
    have h2 : 3 * Real.pi / (2 * m) = 3 * (Real.pi / (2 * m)) := by ring
    have h3 := coe_eq_add_sum (S := S) (E := E) (w := fun _ => S 0) rfl
      (fun i => by rw [(hy i).coe_eq (hshort i), sub_self, sub_self]) i.castSucc
    have h4 := hE i.castSucc
    set G := ∑ j ∈ Finset.Iic i.castSucc, (E j - S j)
    rw [h2] at h4
    rw [h1] at hl
    obtain ⟨b, hb⟩ : ∃ b, β.HasNumber q i₀ (E i.castSucc) (opposite s) (g + G) b := by
      obtain ⟨N, h5, -⟩ := h
      rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h3
      obtain ⟨N', h3⟩ := h3
      refine HasNumber.exists_of_eq (k := N + N') ?_
      push_cast
      linarith
    rcases Int.units_eq_one_or σ with rfl | rfl
    · obtain ⟨b', hb'⟩ := hb.exists_shift hm0 (-1)
      simp only [Units.val_one, Int.cast_one, one_mul] at h4
      rw [if_pos rfl]
      refine (hy i).mem_arcChords hm0 (hshort i) (g := g + G + Real.pi / m) (a := b') ?_ ?_
      · convert hb' using 1 <;> push_cast <;> ring
      · rw [h1]
        constructor <;> linarith [h4.1, h4.2]
    · obtain ⟨b', hb'⟩ := hb.exists_shift hm0 (-(m + 1))
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h4
      rw [if_neg (by decide)]
      refine (hy i).mem_arcChords hm0 (hshort i) (g := g + G + Real.pi + Real.pi / m) (a := b')
        ?_ ?_
      · convert hb' using 1
        · rw [opposite]
          push_cast
          ring
        · push_cast
          field_simp
          ring
      · rw [h1]
        constructor <;> linarith [h4.1, h4.2]
  rcases x with ⟨s', p⟩ | ⟨s', p⟩ | ⟨s', i, j⟩ | ⟨s', i, j⟩
  · exact absurd hx id
  · exact absurd hx id
  · refine key hj.2 ?_ fun i => ?_
    · push_cast
      field_simp
      ring
    · convert hE' _ _ _ rfl i using 2 <;> field_simp <;> ring
  · refine key hj.2 ?_ fun i => ?_
    · push_cast
      field_simp
      ring
    · convert hE i using 2 <;> ring

section Rest

variable (hm : β.length * q = m) (hm0 : 0 < m)
include hm hm0

private theorem pred_div : (m - 1) / q = β.length - 1 := by
  subst hm
  have hq := Nat.pos_of_mul_pos_left hm0
  obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_of_mul_pos_right hm0).ne'
  rw [hM, Nat.succ_sub_one, Nat.succ_mul]
  exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)

omit hm in
theorem wideAngle_pred : wideAngle ((m - 1 : ℕ) : ZMod (2 * m)) = Real.pi := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  rw [wideAngle, ZMod.val_natCast_of_lt (by omega), Nat.cast_pred hm0]
  field_simp
  ring

variable (h1 : β.getD (β.length - 1) none = none)
include h1

/-- If the last block is empty, the strands have their last slots in its last step. -/
theorem slot_strandAt (i : Fin n) :
    β.slot β.length (β.strandAt q ((m - 1 : ℕ) : ZMod (2 * m)) i) = i := by
  have h2 : β.length - 1 + 1 = β.length :=
    Nat.sub_add_cancel (Nat.pos_of_mul_pos_right (hm.symm ▸ hm0))
  have h3 := β.slot_succ (β.length - 1)
  simp only [h1, h2, Option.elim_none] at h3
  rw [strandAt, ZMod.val_natCast_of_lt (by omega), pred_div hm hm0, h3]
  exact Equiv.apply_symm_apply _ _

variable (h0 : β.getD 0 none = none)
include h0

/-- If the first and the last block are empty, the numbers of the strands do not change over half
of the circle, and a little beyond. -/
private theorem hasNumber_add {T g : ℝ} {a : Fin n} {l : ℕ} (hl : l ≤ m + 2) :
    β.HasNumber q i₀ T ((m - 1 + l : ℕ) : ZMod (2 * m)) (g - l * (Real.pi / m)) a ↔
      β.HasNumber q i₀ T ((m - 1 : ℕ) : ZMod (2 * m)) g a := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← ih (by omega)]
    have h2 : β.letter q ((m - 1 + l : ℕ) : ZMod (2 * m)) = none := by
      rw [letter, ZMod.val_natCast]
      obtain rfl | h3 | h3 : l = 0 ∨ m ≤ (m - 1 + l) % (2 * m) ∨ (m - 1 + l) % (2 * m) = 0 := by
        obtain h3 | rfl : l ≤ m ∨ l = m + 1 := by omega
        · rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · exact .inr (.inr (by rw [show m - 1 + (m + 1) = 2 * m by omega, Nat.mod_self]))
      · rw [add_zero, Nat.mod_eq_of_lt (by omega), pred_div hm hm0, h1]
      · exact getD_eq_none hm hm0 h3
      · rw [h3, Nat.zero_div, h0]
    have h3 := HasNumber.next (i₀ := i₀) (T := T) (g := g - l * (Real.pi / m)) (a := a) hm hm0
      (s := ((m - 1 + l : ℕ) : ZMod (2 * m)))
    rw [renumber, h2, Option.elim_none, ite_self, Equiv.Perm.one_apply] at h3
    rw [← h3]
    push_cast
    ring_nf

/-- The short chords where the numbers do not change. -/
private theorem Joins.exists_pair {S E g : ℝ} {y : SlicedChord n m} {a : Fin n}
    (h : β.Joins q i₀ S E y) (hy : ¬ y.IsLong)
    (hE : β.HasNumber q i₀ E ((m - 1 : ℕ) : ZMod (2 * m)) g a)
    (hg : g ∈ Icc (-(Real.pi / (2 * m))) (Real.pi + 3 * (Real.pi / (2 * m)))) :
    ∃ b, β.HasNumber q i₀ S ((m - 1 : ℕ) : ZMod (2 * m)) g b ∧
      ∃ s o, (y = .a s o ∨ y = .b s o) ∧ o.1 = (a, b) := by
  have hu : 0 < Real.pi / (2 * m) := by positivity
  have h2 : Real.pi / m = 2 * (Real.pi / (2 * m)) := by field_simp
  have h3 : Real.pi = 2 * m * (Real.pi / (2 * m)) := by field_simp
  have key {s : ZMod (2 * m)} {g' : ℝ} {a' b' : Fin n} (hS' : β.HasNumber q i₀ S s g' b')
      (hE' : β.HasNumber q i₀ E s g' a') (hg' : g' ∈ Icc (-(Real.pi / (2 * m))) 0) :
      β.HasNumber q i₀ S ((m - 1 : ℕ) : ZMod (2 * m)) g b' ∧ a' = a := by
    obtain ⟨k, rfl, hk⟩ := hE.exists_int hm0 hE'
    have h4 : -1 < k := by
      have : (-1 : ℝ) < k := by nlinarith [hg.1, hg'.2]
      exact_mod_cast this
    lift k to ℕ using by omega
    have h5 : k < m + 3 := by
      have : (k : ℝ) < m + 3 := by
        by_contra! h5
        have h6 := mul_le_mul_of_nonneg_right h5 hu.le
        have h7 := hg.2
        rw [hk, h2] at h7
        push_cast at h7
        linarith [hg'.1]
      exact_mod_cast this
    obtain rfl : g' = g - k * (Real.pi / m) := by
      rw [hk]
      push_cast
      ring
    have h6 : (((m - 1 : ℕ) : ZMod (2 * m)) + (k : ℤ)) = ((m - 1 + k : ℕ) : ZMod (2 * m)) := by
      push_cast
      rfl
    rw [h6, hasNumber_add hm hm0 h1 h0 (by omega)] at hS' hE'
    exact ⟨hS', hE'.unique hE⟩
  rcases y with ⟨s', p⟩ | ⟨s', p⟩ | ⟨s', i, j⟩ | ⟨s', i, j⟩
  · obtain ⟨h4, rfl⟩ := key h.1 h.2 ⟨le_rfl, by linarith⟩
    exact ⟨_, h4, s', p, .inl rfl, rfl⟩
  · obtain ⟨h4, rfl⟩ := key h.1 h.2 ⟨by linarith, le_rfl⟩
    exact ⟨_, h4, s', p, .inr rfl, rfl⟩
  · exact absurd trivial hy
  · exact absurd trivial hy

/-- The ends of the long chord over the half of the circle where the strands rest. -/
theorem hasNumber_of_rest {σ : ℤˣ} {S E : ℝ} {i j : Fin n}
    (h : β.Joins q i₀ E S (.c (if σ = 1 then 0 else ((m : ℕ) : ZMod (2 * m))) i j)) :
    β.HasNumber q i₀ S ((m - 1 : ℕ) : ZMod (2 * m))
        (Real.pi / (2 * m) + (1 - σ) / 2 * Real.pi) i ∧
      β.HasNumber q i₀ E ((m - 1 : ℕ) : ZMod (2 * m))
        (Real.pi / (2 * m) + (1 + σ) / 2 * Real.pi) j := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have h2 : ((m - 1 + 1 : ℕ) : ZMod (2 * m)) = (m : ℕ) := by rw [Nat.sub_add_cancel hm0]
  have h3 : ((m - 1 + (m + 1) : ℕ) : ZMod (2 * m)) = 0 := by
    rw [show m - 1 + (m + 1) = 2 * m by omega, ZMod.natCast_self]
  have h4 {T : ℝ} {a : Fin n}
      (h : β.HasNumber q i₀ T ((m : ℕ) : ZMod (2 * m)) (-(Real.pi / (2 * m))) a) :
      β.HasNumber q i₀ T ((m - 1 : ℕ) : ZMod (2 * m)) (Real.pi / (2 * m)) a := by
    rw [← hasNumber_add hm hm0 h1 h0 (l := 1) (by omega), h2]
    convert h using 1
    push_cast
    field_simp
    ring
  have h5 {T : ℝ} {a : Fin n}
      (h : β.HasNumber q i₀ T (0 : ZMod (2 * m)) (-(Real.pi / (2 * m))) a) :
      β.HasNumber q i₀ T ((m - 1 : ℕ) : ZMod (2 * m)) (Real.pi / (2 * m) + Real.pi) a := by
    rw [← hasNumber_add hm hm0 h1 h0 (l := m + 1) (by omega), h3]
    convert h using 1
    push_cast
    field_simp
    ring
  obtain ⟨h6, h7⟩ := h
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [if_pos rfl] at h6 h7
    rw [opposite, zero_add] at h7
    convert And.intro (h4 h7) (h5 h6) using 2 <;> norm_num
  · rw [if_neg (by decide)] at h6 h7
    rw [opposite, ← Nat.cast_add, ← two_mul, ZMod.natCast_self] at h7
    convert And.intro (h5 h7) (h4 h6) using 2 <;> norm_num

/-- The chord of a half turn where the strands rest.  It joins the same two numbers as the long
chord. -/
theorem pair_of_rest {σ : ℤˣ} {i j : Fin n} (hx : β.Joins q i₀ (E (Fin.last k)) (S 0)
      (.c (if σ = 1 then 0 else ((m : ℕ) : ZMod (2 * m))) i j))
    (hy : ∀ i, β.Joins q i₀ (S i.succ) (E i.castSucc) (y i)) (hshort : ∀ i, ¬ (y i).IsLong)
    (hE0 : ∑ j, (E j - S j) = σ * Real.pi) (hE : ∀ i, σ * ∑ j ∈ Finset.Iic i, (E j - S j) ∈
      Icc (-(Real.pi / m)) (Real.pi + Real.pi / m)) (hk : k ≤ 1) :
    (k = 0 → i = j) ∧ ∀ l : Fin k, ∃ s o, (y l = .a s o ∨ y l = .b s o) ∧ o.1 = (i, j) ∧
      ∃ g ∈ Icc (-(Real.pi / (2 * m))) (Real.pi + 3 * (Real.pi / (2 * m))),
        β.HasNumber q i₀ (E l.castSucc) ((m - 1 : ℕ) : ZMod (2 * m)) g i ∧
          β.HasNumber q i₀ (S l.succ) ((m - 1 : ℕ) : ZMod (2 * m)) g j := by
  obtain ⟨h2, h3⟩ := hasNumber_of_rest hm hm0 h1 h0 hx
  have h4 := h2.add (E 0 - S 0)
  rw [add_sub_cancel] at h4
  refine ⟨?_, fun l => ?_⟩
  · rintro rfl
    rw [Fin.sum_univ_one] at hE0
    rw [hE0, show Real.pi / (2 * m) + (1 - σ) / 2 * Real.pi + σ * Real.pi =
      Real.pi / (2 * m) + (1 + σ) / 2 * Real.pi by ring] at h4
    exact h4.unique h3
  · obtain rfl : k = 1 := by
      have := l.pos
      omega
    obtain rfl := Subsingleton.elim l 0
    have h5 := hE 0
    rw [show Finset.Iic (0 : Fin 2) = {0} from rfl, Finset.sum_singleton] at h5
    have h6 : Real.pi / (2 * m) + (1 - σ) / 2 * Real.pi + (E 0 - S 0) ∈
        Icc (-(Real.pi / (2 * m))) (Real.pi + 3 * (Real.pi / (2 * m))) := by
      rw [show Real.pi / m = 2 * (Real.pi / (2 * m)) by field_simp] at h5
      rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast at h5 ⊢ <;>
        constructor <;> linarith [h5.1, h5.2]
    obtain ⟨j', h7, s, o, h8, h9⟩ := (hy 0).exists_pair hm hm0 h1 h0 (hshort 0) h4 h6
    have h10 := h7.add (E 1 - S 1)
    rw [Fin.sum_univ_two] at hE0
    rw [show S (Fin.succ 0) + (E 1 - S 1) = E 1 from add_sub_cancel _ _,
      add_assoc _ (E 0 - S 0), hE0, show Real.pi / (2 * m) + (1 - σ) / 2 * Real.pi + σ * Real.pi =
        Real.pi / (2 * m) + (1 + σ) / 2 * Real.pi by ring] at h10
    obtain rfl := h10.unique h3
    exact ⟨s, o, h8, h9, _, h6, h4, h7⟩

end Rest

end KnotContact.Thin.Blocks

end
