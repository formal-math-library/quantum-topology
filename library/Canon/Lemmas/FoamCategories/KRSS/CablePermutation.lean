import Canon.KnotsQuivers.CabledWord
import Canon.Lemmas.Braid.Geometric

/-!
# The permutation of a cabled braid word

The crossing of two blocks exchanges their strands in order, so the permutation of the cable of a
word permutes the blocks as the word permutes the strands. When the permutation of the word
is one cycle every strand of the cable is therefore reached from the first block.

## Main results

* `FoamCat.val_strandPerm_cableWord_div`.
* `FoamCat.exists_pow_strandPerm_cableWord`.
-/

namespace FoamCat

open KnotsQuivers

/-- The transpositions of neighbours at the positions of a list, the first one applied first. -/
def swapsAt : List ℕ → Equiv.Perm ℕ
  | [] => 1
  | p :: l => swapsAt l * Equiv.swap p (p + 1)

/-- Concatenated lists of positions act one after the other. -/
theorem swapsAt_append (l l' : List ℕ) : swapsAt (l ++ l') = swapsAt l' * swapsAt l := by
  induction l with
  | nil => simp [swapsAt]
  | cons p l ih => simp [swapsAt, ih, mul_assoc]

/-- The reversed list acts by the inverse. -/
theorem swapsAt_reverse (l : List ℕ) : swapsAt l.reverse = (swapsAt l)⁻¹ := by
  induction l with
  | nil => simp [swapsAt]
  | cons p l ih => simp [swapsAt, swapsAt_append, ih]

/-- A descending run of `m` neighbouring transpositions carries the top position to the
bottom. -/
theorem swapsAt_run (b m i : ℕ) : swapsAt ((List.range m).reverse.map (b + ·)) i =
    if i = b + m then b else if b ≤ i ∧ i < b + m then i + 1 else i := by
  induction m generalizing i with
  | zero =>
    simp only [List.range_zero, List.reverse_nil, List.map_nil, swapsAt, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ m ih =>
    rw [List.range_succ, List.reverse_append, List.map_append, swapsAt_append,
      Equiv.Perm.mul_apply]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      swapsAt, one_mul, Equiv.swap_apply_def]
    rw [ih]
    split_ifs <;> omega

/-- The first `l` runs of the crossing of two blocks of `m` strands above the position `c`. -/
theorem swapsAt_runs (c m : ℕ) : ∀ l, l ≤ m → ∀ i,
    swapsAt ((List.range l).flatMap fun a => (List.range m).reverse.map (c + a + ·)) i =
      if c ≤ i ∧ i < c + m then i + l
      else if c + m ≤ i ∧ i < c + m + l then i - m else i := by
  intro l
  induction l with
  | zero =>
    intro _ i
    simp only [List.range_zero, List.flatMap_nil, swapsAt, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ l ih =>
    intro hl i
    rw [List.range_succ, List.flatMap_append, swapsAt_append, Equiv.Perm.mul_apply,
      ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, swapsAt_run]
    split_ifs <;> omega

variable {n : ℕ}

/-- The permutation of a word moves the positions as the transpositions at its letters. -/
theorem val_strandPerm (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    (Braid.strandPerm w i : ℕ) = swapsAt (w.map fun x => (x.1 : ℕ)) i := by
  induction w generalizing i with
  | nil => simp [swapsAt]
  | cons a w ih =>
    change ((Braid.strandPerm w (Braid.BraidGroup.adjSwap n a.1 i) : Fin n) : ℕ) = _
    rw [ih, List.map_cons, swapsAt, Equiv.Perm.mul_apply]
    congr 1
    simp only [Braid.BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> rfl

/-- The positions of the crossing of two blocks, run by run. -/
theorem map_val_cableLetter (r : ℕ) (x : Fin (n - 1)) :
    (cableLetter r n x).map (fun y => (y.1 : ℕ)) =
      (List.range r).flatMap fun a => (List.range r).reverse.map (x * r + a + ·) := by
  rw [cableLetter, List.map_flatMap, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  simp only [List.map_map, ← List.map_reverse, Function.comp_def]

/-- The crossing of the blocks `x` and `x + 1` exchanges them. -/
theorem swapsAt_cableLetter_div (r : ℕ) (x : Fin (n - 1)) (i : Fin (n * r)) :
    swapsAt ((cableLetter r n x).map fun y => (y.1 : ℕ)) i / r =
      Equiv.swap (x : ℕ) (x + 1) ((i : ℕ) / r) := by
  rcases r.eq_zero_or_pos with rfl | hr
  · exact absurd i.isLt (by simp)
  rw [map_val_cableLetter, swapsAt_runs _ _ _ le_rfl]
  obtain ⟨b, a, ha, hi⟩ : ∃ b a, a < r ∧ (i : ℕ) = b * r + a :=
    ⟨(i : ℕ) / r, (i : ℕ) % r, Nat.mod_lt _ hr, (Nat.div_add_mod' _ _).symm⟩
  have hdiv : ∀ c : ℕ, (c * r + a) / r = c := fun c => by
    rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt ha, Nat.add_zero]
  rw [hi, hdiv, Equiv.swap_apply_def]
  rcases lt_trichotomy b x with h | rfl | h
  · have h1 : b * r + r ≤ x * r := (Nat.succ_mul b r).ge.trans (Nat.mul_le_mul_right r h)
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hdiv]
  · rw [if_pos ⟨by omega, by omega⟩, if_pos rfl,
      show (x : ℕ) * r + a + r = (x + 1) * r + a by rw [Nat.succ_mul]; omega, hdiv]
  · rcases eq_or_ne b (x + 1) with rfl | h'
    · rw [Nat.succ_mul, if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_neg (by omega),
        if_pos rfl, show (x : ℕ) * r + r + a - r = x * r + a by omega, hdiv]
    · have h1 : ((x : ℕ) + 2) * r ≤ b * r := Nat.mul_le_mul_right r (by omega)
      rw [Nat.add_mul, Nat.two_mul] at h1
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hdiv]

/-- The permutation of the cable of a word carries the blocks as the word carries the
strands. -/
theorem val_strandPerm_cableWord_div (r : ℕ) (w : List (Fin (n - 1) × Bool)) (b : Fin n)
    (i : Fin (n * r)) (hb : (i : ℕ) / r = b) :
    (Braid.strandPerm (cableWord r w) i : ℕ) / r = Braid.strandPerm w b := by
  induction w generalizing b i with
  | nil => exact hb
  | cons x w ih =>
    rw [show cableWord r (x :: w) = (if x.2 then cableLetter r n x.1
        else (cableLetter r n x.1).reverse.map fun y => (y.1, false)) ++ cableWord r w from
        List.flatMap_cons, Braid.strandPerm_append, Equiv.Perm.mul_apply]
    change _ = ((Braid.strandPerm w (Braid.BraidGroup.adjSwap n x.1 b) : Fin n) : ℕ)
    refine ih _ _ ?_
    rw [val_strandPerm]
    have hswap : ((Braid.BraidGroup.adjSwap n x.1 b : Fin n) : ℕ) =
        Equiv.swap (x.1 : ℕ) (x.1 + 1) b := by
      simp only [Braid.BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> rfl
    rw [hswap, ← hb]
    split_ifs
    · exact swapsAt_cableLetter_div r x.1 i
    · rw [List.map_map, Function.comp_def, List.map_reverse, swapsAt_reverse, Equiv.Perm.inv_def]
      set s := swapsAt ((cableLetter r n x.1).map fun y => (y.1 : ℕ))
      have hfix : ∀ p, n * r ≤ p → s p = p := fun p hp => by
        have hle : (x.1 : ℕ) * r + 2 * r ≤ n * r := by
          rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right r (by omega)
        simp only [s, map_val_cableLetter, swapsAt_runs _ _ _ le_rfl]
        rw [if_neg (by omega), if_neg (by omega)]
      have hlt : s.symm i < n * r := by
        by_contra hge
        push Not at hge
        have h := hfix _ hge
        rw [s.apply_symm_apply] at h
        exact absurd i.isLt (by omega)
      have h := swapsAt_cableLetter_div r x.1 ⟨s.symm i, hlt⟩
      change s (s.symm i) / r = _ at h
      rw [s.apply_symm_apply] at h
      rw [h, Equiv.swap_apply_self]

/-- If the permutation of a word is one cycle, every strand of its cable is reached from the
first block. -/
theorem exists_pow_strandPerm_cableWord {r : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : ∀ i j : Fin n, (Braid.strandPerm w).SameCycle i j) (j : Fin (n * r)) :
    ∃ (t : ℕ) (i : Fin (n * r)), (i : ℕ) < r ∧
      (Braid.strandPerm (cableWord r w) ^ t) i = j := by
  have hr : 0 < r := Nat.pos_of_ne_zero fun h => absurd j.isLt (by simp [h])
  have hjr : (j : ℕ) / r < n := (Nat.div_lt_iff_lt_mul hr).mpr j.isLt
  have hn : 0 < n := Nat.zero_lt_of_lt hjr
  obtain ⟨t, ht⟩ := (hw ⟨0, hn⟩ ⟨(j : ℕ) / r, hjr⟩).exists_nat_pow_eq
  obtain ⟨i, rfl⟩ := ((Braid.strandPerm (cableWord r w)) ^ t).surjective j
  refine ⟨t, i, ?_, rfl⟩
  have hpow : ∀ (s : ℕ) (b : Fin n) (i : Fin (n * r)), (i : ℕ) / r = b →
      ((Braid.strandPerm (cableWord r w) ^ s) i : ℕ) / r = (Braid.strandPerm w ^ s) b := by
    intro s
    induction s with
    | zero => exact fun b i h => h
    | succ s ih =>
      intro b i h
      rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact ih _ _ (val_strandPerm_cableWord_div r w b i h)
  have hir : (i : ℕ) / r < n := (Nat.div_lt_iff_lt_mul hr).mpr i.isLt
  have h := hpow t ⟨(i : ℕ) / r, hir⟩ i rfl
  have h0 : (⟨(i : ℕ) / r, hir⟩ : Fin n) = ⟨0, hn⟩ :=
    ((Braid.strandPerm w) ^ t).injective (Fin.ext (by rw [← h, ht]))
  exact Nat.lt_of_div_eq_zero hr (congrArg Fin.val h0)

end FoamCat
