/-
The passage through the steps of a thin knot along a braid word in blocks.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FlatHalves
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Passage

/-!
# The steps of the blocks

## Main results

* `KnotContact.Thin.Blocks.steps_passage`: the passage through the blocks is the twist of the word.
* `KnotContact.Thin.Blocks.isConstantHalf_passage`: the strands rest in the other half.
-/

noncomputable section

namespace NgDGA

/-- The change of the numbers of the strands has the same form over all rings. -/
theorem baseChange_permTwist {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] [Fintype ι]
    (π : Equiv.Perm ι) : Twist.baseChange R (permTwist ℤ π) = permTwist R π := by
  refine Twist.ext (FreeAlgebra.hom_ext (funext fun p => ?_)) ?_ ?_
  · simp [Twist.baseChange, permTwist]
  · ext i j
    show FreeAlgebra.lift ℤ (FreeAlgebra.ι R) (if π i = j then 1 else 0) = if π i = j then 1 else 0
    split_ifs
    exacts [map_one _, map_zero _]
  · ext i j
    show FreeAlgebra.lift ℤ (FreeAlgebra.ι R) (if i = π j then 1 else 0) = if i = π j then 1 else 0
    split_ifs
    exacts [map_one _, map_zero _]

end NgDGA

namespace KnotContact.Thin.Blocks

open Braid NgDGA

variable {n m : ℕ} {R : Type*} [CommRing R] (τ : ℕ → Fin (n - 1) × Bool → Twist ℤ (Fin n)) {q : ℕ}
  {β : Blocks n}

private theorem passage_natCast (β : Blocks n) (l : Rˣ) {k : ℕ} (hk : k < 2 * m) :
    β.passage τ q l (k : ZMod (2 * m)) = (β.getD (k / q) none).elim
      (if k = 1 then scaleTwist (firstScale l) else 1) fun g =>
        permTwist R (if q ∣ k + 1 then BraidGroup.adjSwap n g.1 else 1) *
          Twist.baseChange R (τ k g) := by
  have hv := ZMod.val_natCast_of_lt hk
  simp only [passage, renumber, letter, hv]
  rcases β.getD (k / q) none with _ | g
  · have h1 : ((k : ZMod (2 * m)) = 1) ↔ k = 1 := by
      refine ⟨fun h => ?_, fun h => by rw [h, Nat.cast_one]⟩
      rw [← hv, h, ZMod.val_one'' (by omega)]
    by_cases h : k = 1
    · rw [if_pos h]
      exact if_pos (h1.2 h)
    · rw [if_neg h]
      exact if_neg fun h' => h (h1.1 h')
  · simp only [Option.elim_some]

/-- The passage through a part of a block with a letter. -/
private theorem steps_passage_block {l : Rˣ} {t : ZMod (2 * m) → Twist R (Fin n)}
    (ht : t = β.passage τ q l) {j : ℕ} {g : Fin (n - 1) × Bool} (hg : β.getD j none = some g)
    (hq : 0 < q) (hj : j * q + q ≤ 2 * m) {i : ℕ} (hi : i ≤ q) :
    steps t 0 (j * q + i) =
      Twist.baseChange R (permTwist ℤ (if i = q then BraidGroup.adjSwap n g.1 else 1) *
        ((List.range i).map fun i => τ (j * q + i) g).reverse.prod) * steps t 0 (j * q) := by
  induction i with
  | zero => simp [hq.ne]
  | succ i ih =>
    have h1 : (j * q + i) / q = j := by
      rw [mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega), add_zero]
    have h2 : q ∣ j * q + i + 1 ↔ i + 1 = q := by
      rw [add_assoc, Nat.dvd_add_right (Dvd.intro_left j rfl)]
      exact ⟨fun h => le_antisymm hi (Nat.le_of_dvd (Nat.succ_pos i) h), fun h => h ▸ dvd_rfl⟩
    have h3 : i ≠ q := by omega
    rw [← add_assoc, steps_succ', zero_add, ih (by omega), ht,
      passage_natCast τ β l (by omega), h1, hg, List.range_succ]
    simp only [Option.elim_some, h2, h3, if_false, map_one, one_mul, List.map_append,
      List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.prod_cons, map_mul, baseChange_permTwist]
    simp only [mul_assoc]

/-- The passage through a part of an empty block. -/
private theorem steps_passage_empty {l : Rˣ} {t : ZMod (2 * m) → Twist R (Fin n)}
    (ht : t = β.passage τ q l) {j : ℕ} (hg : β.getD j none = none) (hq : 0 < q)
    (hj : j * q + q ≤ 2 * m) {i : ℕ} (hi : i ≤ q) :
    steps t 0 (j * q + i) =
      (if j * q < 2 ∧ 2 ≤ j * q + i then scaleTwist (firstScale l) else 1) * steps t 0 (j * q) := by
  induction i with
  | zero => rw [if_neg (by omega), add_zero, one_mul]
  | succ i ih =>
    have h1 : (j * q + i) / q = j := by
      rw [mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega), add_zero]
    rw [← add_assoc, steps_succ', zero_add, ih (by omega), ht,
      passage_natCast τ β l (by omega), h1, hg, Option.elim_none, ← mul_assoc]
    congr 1
    split_ifs <;> first | omega | simp

/-- The passage through some of the blocks. -/
private theorem steps_passage_take {l : Rˣ} {t : ZMod (2 * m) → Twist R (Fin n)}
    (ht : t = β.passage τ q l) (hq : 2 ≤ q) (hm : β.length * q ≤ 2 * m)
    (h0 : β.getD 0 none = none) {j : ℕ} (hj : j ≤ β.length) :
    steps t 0 (j * q) = Twist.baseChange R (Blocks.twist τ q (β.take j)) *
      if j = 0 then 1 else scaleTwist (firstScale l) := by
  induction j with
  | zero => simp [Blocks.twist, steps]
  | succ j ih =>
    have h1 : (j + 1) * q ≤ β.length * q := Nat.mul_le_mul_right q hj
    rw [add_mul, one_mul] at h1
    have h2 : Blocks.twist τ q (β.take (j + 1)) =
        (β.getD j none).elim 1 (blockTwist τ q j) * Blocks.twist τ q (β.take j) := by
      rw [List.take_succ_eq_append_getElem hj, List.getD_eq_getElem _ _ hj, Blocks.twist,
        List.mapIdx_concat, List.length_take_of_le (Nat.le_of_succ_le hj), List.reverse_append]
      simp [Blocks.twist]
    rw [h2, add_mul, one_mul, map_mul, if_neg j.succ_ne_zero]
    rcases hg : β.getD j none with _ | g
    · rw [steps_passage_empty τ ht hg (by omega) (h1.trans hm) le_rfl, ih (by omega),
        Option.elim_none, map_one, one_mul]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [if_pos (by omega), if_pos rfl, mul_one]
        simp [Blocks.twist]
      · have h3 : 2 ≤ j * q := hq.trans (Nat.le_mul_of_pos_left q hj0)
        rw [if_neg (by omega), one_mul, if_neg hj0.ne']
    · have hj0 : j ≠ 0 := by
        rintro rfl
        exact Option.some_ne_none g (hg.symm.trans h0)
      rw [steps_passage_block τ ht hg (by omega) (h1.trans hm) le_rfl, ih (by omega), if_neg hj0,
        if_pos rfl, Option.elim_some, mul_assoc]
      rfl

end KnotContact.Thin.Blocks

namespace KnotContact.Thin

open NgDGA

variable {n m : ℕ}

/-- **The passage through the blocks.** -/
theorem Blocks.steps_passage {R : Type*} [CommRing R]
    (τ : ℕ → Fin (n - 1) × Bool → Twist ℤ (Fin n)) {q : ℕ} (hq : 2 ≤ q) {β : Blocks n}
    (hβ : β ≠ []) (hm : m = β.length * q) (h0 : β.getD 0 none = none) (l : Rˣ) :
    steps (β.passage τ q l : ZMod (2 * m) → Twist R (Fin n)) 0 m =
      Twist.baseChange R (β.twist τ q) * scaleTwist (firstScale l) := by
  have h := steps_passage_take τ (m := m) (l := l) rfl hq (by omega) h0 le_rfl
  rwa [← hm, List.take_length, if_neg (by simpa using hβ)] at h

/-- The strands rest in the other half, and in the first block and the last one. -/
theorem Blocks.isConstantHalf_passage {R : Type*} [CommRing R]
    (τ : ℕ → Fin (n - 1) × Bool → Twist ℤ (Fin n)) {q : ℕ} (hq : 2 ≤ q) {β : Blocks n}
    (hβ : 1 < β.length) (hm : m = β.length * q) (h0 : β.getD 0 none = none)
    (h1 : β.getD (β.length - 1) none = none) (l : Rˣ) :
    IsConstantHalf (β.passage τ q l : ZMod (2 * m) → Twist R (Fin n)) := by
  intro k hk hk'
  have hm4 : 4 ≤ m := by
    rw [hm]
    exact Nat.mul_le_mul hβ hq
  rcases hk'.lt_or_eq with hk' | rfl
  · have h2 : β.getD (k / q) none = none := by
      have h3 : β.length - 1 ≤ k / q := by
        rw [Nat.le_div_iff_mul_le (by omega), Nat.sub_mul, one_mul, ← hm]
        omega
      rcases h3.eq_or_lt with h3 | h3
      · rwa [← h3]
      · exact List.getD_eq_default _ _ (by omega)
    rw [passage_natCast τ β l hk', h2, Option.elim_none, if_neg (by omega)]
  · have h2 := passage_natCast (m := m) (q := q) τ β l (k := 0) (by omega)
    rw [Nat.zero_div, h0, Option.elim_none, if_neg zero_ne_one] at h2
    rw [ZMod.natCast_self, ← Nat.cast_zero]
    exact h2

end KnotContact.Thin
