import Canon.KnotsQuivers.CabledWord
import Canon.Lemmas.Braid.Cable.Stabilised
import Canon.Lemmas.Soergel.Symmetrizer.BraidWords

/-!
# The braid of a cabled word

`Braid.cableBraid` follows cables of different widths through the slots that they occupy and
composes the permutation braids of their exchanges.  It is the braid of the official cabled word,
whose labels are the widths of the cables in the order of their first slots.

## Main results

* `map_val_labelledCableWord_cons`: the official cabled word, letter by letter.
* `cableBraid_eq_mk_labelledCableWord`: the braid of the cabled word.
-/

namespace Published3.Links.CabledWord

open Braid Garside KnotsQuivers QuantumInvariant

variable {n : ℕ}

/-- The braid of a word is the value of its letters, counted by natural numbers, in the family of
Artin generators. -/
theorem mk_eq_evalWord (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk n (FreeGroup.mk w) =
      evalWord (BraidGroup.σNat n) (w.map fun x => (x.1.val, x.2)) := by
  induction w with
  | nil => exact map_one _
  | cons x w ih =>
    obtain ⟨i, e⟩ := x
    rw [List.map_cons, evalWord_cons, ← ih, ← List.singleton_append, ← FreeGroup.mul_mk, map_mul,
      Soergel.Symmetrizer.mk_letter]
    cases e <;> simp [evalLetter]

/-- The number of strands before a slot. -/
theorem sum_Iio_eq_bundleOffset (l : Fin n → ℕ) (i : Fin n) :
    ∑ k ∈ Finset.Iio i, l k = bundleOffset id l i := by
  rw [bundleOffset, ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
  rw [Finset.mem_Iio, Finset.mem_filter]
  exact (and_iff_right (Finset.mem_univ k)).symm

/-- The word of the crossing of two blocks, strand by strand. -/
theorem blockCrossingWord_eq_flatMap (a m k : ℕ) :
    blockCrossingWord a m k = (List.finRange m).flatMap fun i =>
      (List.finRange k).reverse.map fun j => (a + i.val + j.val, true) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [blockCrossingWord_succ_left, ih, List.finRange_succ_last, List.flatMap_append,
      List.flatMap_map, List.flatMap_singleton, descWord, List.range'_eq_map_range,
      ← List.map_coe_finRange_eq_range, List.map_map, ← List.map_reverse, List.map_map]
    rfl

/-- The crossing of two neighbouring blocks, with any change `f` of the signs of its letters. -/
theorem map_val_labelledLetter (l : Fin n → ℕ) (i : Fin (n - 1)) (f : Bool → Bool) :
    (labelledLetter l i).map (fun x => (x.1.val, f x.2)) =
      (letterWord l (i, true)).map fun x => (x.1, f x.2) := by
  rw [letterWord, if_pos rfl, blockCrossingWord_eq_flatMap, labelledLetter, List.map_flatMap,
    List.map_flatMap]
  simp only [List.map_map, sum_Iio_eq_bundleOffset]
  rfl

/-- **The official cabled word, letter by letter.** -/
theorem map_val_labelledCableWord_cons (l : Fin n → ℕ) (x : Fin (n - 1) × Bool)
    (w : List (Fin (n - 1) × Bool)) :
    (labelledCableWord l (x :: w)).map (fun x => (x.1.val, x.2)) =
      letterWord l x ++ (labelledCableWord (l ∘ slotSwap x.1) w).map fun x => (x.1.val, x.2) := by
  obtain ⟨i, b⟩ := x
  rw [labelledCableWord, List.map_append, List.map_map]
  congr 1
  cases b
  · rw [if_neg Bool.false_ne_true, List.map_map, List.map_reverse]
    refine congrArg List.reverse ((map_val_labelledLetter _ i fun _ => false).trans ?_)
    exact List.map_congr_left fun x hx => by rw [(mem_blockCrossingWord hx).2.2]; rfl
  · exact (map_val_labelledLetter l i id).trans (List.map_id _)

/-- The braid of cables on `N` strands in the Artin generators, by the official cabled word. -/
theorem cableBraid_eq_evalWord (s : Fin n → ℕ) {N : ℕ} (hN : ∑ a, s a = N) (e : Fin n ≃ Fin n)
    (w : List (Fin (n - 1) × Bool)) :
    cableBraid s hN w e = evalWord (BraidGroup.σNat N)
      ((labelledCableWord (s ∘ e.symm) w).map fun x => (x.1.val, x.2)) := by
  induction w generalizing e with
  | nil => rfl
  | cons x w ih =>
    rw [map_val_labelledCableWord_cons, evalWord_append, cableBraid, cableStep_eq_evalWord, ih]
    rfl

/-- **The braid of a cabled word.**  When cables of `s a` strands start in the slots `e`, the braid
of a word on them is the braid of the official cabled word, whose labels are the widths of the
cables in the order of their slots. -/
theorem cableBraid_eq_mk_labelledCableWord (s : Fin n → ℕ) (e : Fin n ≃ Fin n)
    (w : List (Fin (n - 1) × Bool)) :
    cableBraid s (Equiv.sum_comp e.symm s).symm w e =
      BraidGroup.mk _ (FreeGroup.mk (labelledCableWord (s ∘ e.symm) w)) :=
  (cableBraid_eq_evalWord s _ e w).trans (mk_eq_evalWord _).symm

end Published3.Links.CabledWord
