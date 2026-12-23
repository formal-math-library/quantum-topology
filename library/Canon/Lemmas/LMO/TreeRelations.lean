import Canon.Lemmas.Combinatorics.ShuffleEulerian
import Canon.Lemmas.Combinatorics.WordsHead
import Canon.Lemmas.Combinatorics.WordsReindex
import Canon.Lemmas.LMO.CombWord
import Canon.Lemmas.LMO.PermWords

/-!
# The dihedral symmetry and the fork relation of the trees of Le, Murakami and Ohtsuki

The element `T_{k+2}` (`LMO.tree R k`) is a combination of combs with start leg `0` and end leg
`k + 1`, with Eulerian coefficients. This file proves its basic properties: the same combination
of combs with any other start leg gives the same element; reversing the order of all the legs,
or of all the legs but the last, multiplies it by `(-1) ^ k` (Lemmas 2.3 and 2.4); it is
invariant under rotating the legs (Proposition 2.6); and the difference between `T_{k+3}` and
the same element with two neighbouring legs exchanged is `T_{k+2}` with a fork grafted at a leg
(Proposition 2.7).

The source proves Lemma 2.4 through a basis of the space of trees. Here it follows from the
re-rooting formula for combs and an identity for sums of Eulerian coefficients over shuffles.

## Main definitions

* `LMO.nonlast k`, `LMO.hanging k`: the legs of `T_{k+2}` other than the last, other than the
  first and the last.
* `LMO.treeFrom R k z`: the combination of the combs with start leg `z`.
* `LMO.flipButLast k`: the reflection of the legs that fixes the last one.

## Main results

* `LMO.tree_eq_treeFrom`, `LMO.treeFrom_eq`: `T_{k+2}` is the combination of the combs with any
  start leg.
* `LMO.relabelLegs_rev_tree`: Lemma 2.3.
* `LMO.relabelLegs_flipButLast_tree`: Lemma 2.4.
* `LMO.relabelLegs_finRotate_tree`: Proposition 2.6.
* `LMO.tree_sub_swap`: Proposition 2.7.
-/

noncomputable section

namespace LMO

open Jacobi EulerianWords

open tree forest

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The legs of `T_{k+2}` other than the last one, in their order. -/
def nonlast (k : ℕ) : List (Fin (k + 2)) := (List.finRange (k + 1)).map Fin.castSucc

theorem nonlast_nodup (k : ℕ) : (nonlast k).Nodup :=
  (List.nodup_finRange _).map (Fin.castSucc_injective _)

theorem length_nonlast (k : ℕ) : (nonlast k).length = k + 1 := by
  simp [nonlast]

theorem mem_nonlast {k : ℕ} {a : Fin (k + 2)} : a ∈ nonlast k ↔ a ≠ Fin.last (k + 1) := by
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    exact (Fin.castSucc_lt_last i).ne
  · intro h
    exact List.mem_map.2 ⟨a.castPred h, List.mem_finRange _, Fin.castSucc_castPred a h⟩

theorem nonlast_erase_zero (k : ℕ) :
    (nonlast k).erase 0 = (List.finRange k).map (hangEmb k) := by
  rw [nonlast, List.finRange_succ, List.map_cons, Fin.castSucc_zero, List.erase_cons_head,
    List.map_map]
  rfl

/-- The sum of the combs with start leg `z` and end leg the last one, with the Eulerian
coefficients of the words of their other legs. -/
def treeFrom (k : ℕ) (z : Fin (k + 2)) : Space R (Fin (k + 2)) :=
  ∑ W ∈ (words (nonlast k)).filter (fun W => W.head? = some z),
    algebraMap ℚ R (eul (k + 1) (des W)) • combWord R (W ++ [Fin.last (k + 1)])

omit [Algebra ℚ R] in
/-- The tree of a permutation as the comb of a word. -/
theorem comb_cls_eq_combWord {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    (comb τ).cls R =
      combWord R (0 :: ((List.ofFn τ).map (hangEmb k) ++ [Fin.last (k + 1)])) := by
  have h0 : (τ.viaFintypeEmbedding (hangEmb k)) 0 = 0 := by
    apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
    rintro ⟨j, hj⟩
    exact Fin.succ_ne_zero j.castSucc hj
  have hl : (τ.viaFintypeEmbedding (hangEmb k)) (Fin.last (k + 1)) = Fin.last (k + 1) := by
    apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
    rintro ⟨j, hj⟩
    have : (j.castSucc.succ : Fin (k + 2)) = Fin.last (k + 1) := hj
    rw [← Fin.succ_last, Fin.succ_inj] at this
    exact (Fin.castSucc_lt_last j).ne this
  have hm : ∀ j : Fin k, (τ.viaFintypeEmbedding (hangEmb k)) j.castSucc.succ =
      hangEmb k (τ j) := fun j => Equiv.Perm.viaFintypeEmbedding_apply_image τ (hangEmb k) j
  rw [comb_eq_relabelLegs, ← Space.relabelLegs_cls]
  change Space.relabelLegs R _ (stdComb R (k + 2)) = _
  rw [← combWord_ofFn]
  congr 1
  rw [List.ofFn_succ, List.ofFn_succ_last, List.map_ofFn]
  simp only [h0, Fin.succ_last, hl, hm]
  rfl

/-- `T_{k+2}` as a sum over the words in its legs other than the last that begin with `0`. -/
theorem tree_eq_treeFrom (k : ℕ) : tree R k = treeFrom R k 0 := by
  have h0 : (0 : Fin (k + 2)) ∈ nonlast k := mem_nonlast.2 (Fin.last_pos).ne
  rw [treeFrom, sum_words_head_eq (nonlast k) h0, nonlast_erase_zero,
    sum_words_map_all (hangEmb k) (hangEmb k).injective, ← sum_perm_eq_sum_words, tree]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hdes : des ((0 : Fin (k + 2)) :: (List.ofFn τ).map (hangEmb k)) = descents τ := by
    rw [des_cons_of_forall_lt, des_map_of_strictMonoOn, descents_eq_des]
    · intro a _ b _ hab
      exact Fin.succ_lt_succ_iff.2 (Fin.castSucc_lt_castSucc_iff.2 hab)
    · intro b hb
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
      exact Fin.succ_pos _
  rw [hdes, comb_cls_eq_combWord, List.cons_append]
  congr 2
  rw [eul]
  push_cast
  rfl

/-- The sum of the combs does not depend on the start leg. -/
theorem treeFrom_eq (k : ℕ) {z : Fin (k + 2)} (hz : z ∈ nonlast k) :
    treeFrom R k z = treeFrom R k 0 := by
  have h0 : (0 : Fin (k + 2)) ∈ nonlast k := mem_nonlast.2 (Fin.last_pos).ne
  by_cases hz0 : z = 0
  · rw [hz0]
  have key := sum_words_head_of_sum_shuffles_eul (R := R) sum_shuffles_eul
    (fun W => combWord R (W ++ [Fin.last (k + 1)])) (nonlast k) (nonlast_nodup k) h0 hz
    (Ne.symm hz0) (fun x _ => Fin.zero_le x) (fun g h _ => by
      have := combWord_reroot (R := R) (0 : Fin (k + 2)) g z h (Fin.last (k + 1))
      simpa using this)
  rw [length_nonlast] at key
  exact key.symm

/-- The reflection of the legs of `T_{k+2}` that fixes the last leg: `i ↦ k - i` on the others. -/
def flipButLast (k : ℕ) : Equiv.Perm (Fin (k + 2)) := (finRotate (k + 2)).trans Fin.revPerm

theorem flipButLast_last (k : ℕ) : flipButLast k (Fin.last (k + 1)) = Fin.last (k + 1) := by
  simp [flipButLast]

theorem val_flipButLast {k : ℕ} {a : Fin (k + 2)} (ha : a ≠ Fin.last (k + 1)) :
    (flipButLast k a : ℕ) = k - a := by
  have h := coe_finRotate_of_ne_last ha
  simp only [flipButLast, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev, h]
  omega

theorem flipButLast_mem_nonlast {k : ℕ} {a : Fin (k + 2)} (ha : a ∈ nonlast k) :
    flipButLast k a ∈ nonlast k := by
  rw [mem_nonlast] at ha ⊢
  intro h
  exact ha ((flipButLast k).injective (h.trans (flipButLast_last k).symm))

theorem flipButLast_lt {k : ℕ} {a b : Fin (k + 2)} (ha : a ∈ nonlast k) (hb : b ∈ nonlast k)
    (hab : a < b) : flipButLast k b < flipButLast k a := by
  rw [mem_nonlast] at ha hb
  rw [Fin.lt_def, val_flipButLast ha, val_flipButLast hb]
  have h1 : (b : ℕ) < k + 1 := by
    have := Fin.lt_last_iff_ne_last.2 hb
    simpa [Fin.lt_def] using this
  have h2 : (a : ℕ) < b := hab
  omega

theorem map_flipButLast_perm (k : ℕ) : ((nonlast k).map (flipButLast k)).Perm (nonlast k) := by
  refine (List.perm_ext_iff_of_nodup ((nonlast_nodup k).map (flipButLast k).injective)
    (nonlast_nodup k)).2 fun a => ?_
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    exact flipButLast_mem_nonlast hb
  · intro h
    refine List.mem_map.2 ⟨(flipButLast k).symm a, ?_, by simp⟩
    rw [mem_nonlast] at h ⊢
    intro h'
    apply h
    rw [Equiv.symm_apply_eq] at h'
    rw [h', flipButLast_last]

/-- Lemma 2.4 of Le, Murakami and Ohtsuki: reflecting the legs of `T_{k+2}` other than the last
one multiplies it by `(-1) ^ k`. -/
theorem relabelLegs_flipButLast_tree (k : ℕ) :
    Space.relabelLegs R (flipButLast k) (tree R k) = (-1 : R) ^ k • tree R k := by
  have h0 : (0 : Fin (k + 2)) ∈ nonlast k := mem_nonlast.2 (Fin.last_pos).ne
  have hκ0 : flipButLast k 0 ∈ nonlast k := flipButLast_mem_nonlast h0
  rw [tree_eq_treeFrom]
  conv_rhs => rw [← treeFrom_eq R k hκ0]
  rw [treeFrom, treeFrom, map_sum, Finset.smul_sum]
  conv_rhs => rw [← words_congr (map_flipButLast_perm k)]
  rw [sum_words_map (flipButLast k) (flipButLast k).injective (nonlast k) 0]
  refine Finset.sum_congr rfl fun W hW => ?_
  have hWp : W.Perm (nonlast k) := mem_words.1 (Finset.mem_filter.1 hW).1
  have hdes : des (W.map (flipButLast k)) + des W = k := by
    have := des_map_of_strictAntiOn (flipButLast k) W (hWp.nodup_iff.2 (nonlast_nodup k))
      (fun a ha b hb hab => flipButLast_lt (hWp.mem_iff.1 ha) (hWp.mem_iff.1 hb) hab)
    rw [hWp.length_eq, length_nonlast] at this
    simpa using this
  have hd : des W = k + 1 - 1 - des (W.map (flipButLast k)) := by omega
  rw [map_smul, relabelLegs_combWord, List.map_append, List.map_singleton, flipButLast_last,
    smul_smul, hd, eul_symm (by omega)]
  congr 1
  simp

/-- The hanging legs of the combs of `T_{k+2}`: all legs but the first and the last. -/
def hanging (k : ℕ) : List (Fin (k + 2)) := (List.finRange k).map (hangEmb k)

theorem hanging_nodup (k : ℕ) : (hanging k).Nodup :=
  (List.nodup_finRange _).map (hangEmb k).injective

theorem length_hanging (k : ℕ) : (hanging k).length = k := by
  simp [hanging]

theorem mem_hanging {k : ℕ} {a : Fin (k + 2)} :
    a ∈ hanging k ↔ a ≠ 0 ∧ a ≠ Fin.last (k + 1) := by
  constructor
  · intro h
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 h
    refine ⟨Fin.succ_ne_zero j.castSucc, ?_⟩
    change j.castSucc.succ ≠ Fin.last (k + 1)
    rw [← Fin.succ_last, Ne, Fin.succ_inj]
    exact (Fin.castSucc_lt_last j).ne
  · rintro ⟨h0, hl⟩
    have hl' : a.pred h0 ≠ Fin.last k := by
      intro h
      apply hl
      rw [← Fin.succ_pred a h0, h, Fin.succ_last]
    refine List.mem_map.2 ⟨(a.pred h0).castPred hl', List.mem_finRange _, ?_⟩
    change ((a.pred h0).castPred hl').castSucc.succ = a
    rw [Fin.castSucc_castPred, Fin.succ_pred]

theorem map_rev_hanging_perm (k : ℕ) : ((hanging k).map Fin.revPerm).Perm (hanging k) := by
  refine (List.perm_ext_iff_of_nodup ((hanging_nodup k).map Fin.revPerm.injective)
    (hanging_nodup k)).2 fun a => ?_
  have key : ∀ b : Fin (k + 2), b ∈ hanging k → Fin.rev b ∈ hanging k := by
    intro b hb
    rw [mem_hanging] at hb ⊢
    refine ⟨fun h => hb.2 ?_, fun h => hb.1 ?_⟩
    · rw [← Fin.rev_rev b, h, Fin.rev_zero]
    · rw [← Fin.rev_rev b, h, Fin.rev_last]
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    exact key b hb
  · intro h
    exact List.mem_map.2 ⟨Fin.rev a, key a h, by simp⟩

omit [Algebra ℚ R] in
theorem sum_words_reverse {α M : Type*} [DecidableEq α] [AddCommMonoid M] (ℓ : List α)
    (F : List α → M) : ∑ W ∈ words ℓ, F W.reverse = ∑ W ∈ words ℓ, F W := by
  refine Finset.sum_nbij' List.reverse List.reverse ?_ ?_ ?_ ?_ ?_
  · intro W hW
    rw [mem_words] at hW ⊢
    exact (List.reverse_perm W).trans hW
  · intro W hW
    rw [mem_words] at hW ⊢
    exact (List.reverse_perm W).trans hW
  · intro W _
    exact List.reverse_reverse W
  · intro W _
    exact List.reverse_reverse W
  · intro W _
    rfl

/-- `T_{k+2}` as a sum over the words in the hanging legs. -/
theorem tree_eq_sum_hanging (k : ℕ) :
    tree R k = ∑ V ∈ words (hanging k),
      algebraMap ℚ R (eul (k + 1) (des V)) • combWord R (0 :: (V ++ [Fin.last (k + 1)])) := by
  have h0 : (0 : Fin (k + 2)) ∈ nonlast k := mem_nonlast.2 (Fin.last_pos).ne
  rw [tree_eq_treeFrom, treeFrom, sum_words_head_eq (nonlast k) h0,
    nonlast_erase_zero]
  refine Finset.sum_congr rfl fun V hV => ?_
  have hVp : V.Perm (hanging k) := mem_words.1 hV
  rw [des_cons_of_forall_lt, List.cons_append]
  intro b hb
  exact Fin.pos_of_ne_zero (mem_hanging.1 (hVp.mem_iff.1 hb)).1

/-- Lemma 2.3 of Le, Murakami and Ohtsuki: reversing the order of the legs of `T_{k+2}`
multiplies it by `(-1) ^ k`. -/
theorem relabelLegs_rev_tree (k : ℕ) :
    Space.relabelLegs R Fin.revPerm (tree R k) = (-1 : R) ^ k • tree R k := by
  rw [tree_eq_sum_hanging, map_sum, Finset.smul_sum]
  conv_rhs =>
    rw [← sum_words_reverse (hanging k) (fun V => (-1 : R) ^ k •
        algebraMap ℚ R (eul (k + 1) (des V)) • combWord R (0 :: (V ++ [Fin.last (k + 1)]))),
      ← words_congr (map_rev_hanging_perm k),
      sum_words_map_all Fin.revPerm Fin.revPerm.injective (hanging k)]
  refine Finset.sum_congr rfl fun V hV => ?_
  have hVp : V.Perm (hanging k) := mem_words.1 hV
  have hlen : V.length = k := by rw [hVp.length_eq, length_hanging]
  have hdes : des (V.map Fin.revPerm).reverse = des V :=
    des_reverse_map_of_strictAntiOn _ V fun a _ b _ hab => Fin.rev_lt_rev.2 hab
  have hrev : ((0 : Fin (k + 2)) :: ((V.map Fin.revPerm).reverse ++ [Fin.last (k + 1)])).reverse =
      Fin.last (k + 1) :: (V.map Fin.revPerm ++ [0]) := by simp
  have hC := combWord_reverse (R := R)
    ((0 : Fin (k + 2)) :: ((V.map Fin.revPerm).reverse ++ [Fin.last (k + 1)]))
  rw [hrev] at hC
  rw [map_smul, relabelLegs_combWord, hdes]
  simp only [List.map_cons, List.map_append, List.map_nil, Fin.revPerm_apply, Fin.rev_zero,
    Fin.rev_last]
  have hpow : (-1 : R) ^ ((0 : Fin (k + 2)) :: ((V.map Fin.revPerm).reverse ++
      [Fin.last (k + 1)])).length = (-1) ^ k := by
    have hlen' : ((0 : Fin (k + 2)) :: ((V.map Fin.revPerm).reverse ++
        [Fin.last (k + 1)])).length = k + 2 := by simp [hlen]
    rw [hlen', pow_add]
    simp
  rw [hC, hpow, smul_comm]

/-- Proposition 2.6 of Le, Murakami and Ohtsuki: `T_{k+2}` is invariant under rotating its
legs. -/
theorem relabelLegs_finRotate_tree (k : ℕ) :
    Space.relabelLegs R (finRotate (k + 2)) (tree R k) = tree R k := by
  have h : finRotate (k + 2) = (flipButLast k).trans Fin.revPerm := by
    ext i : 1
    simp [flipButLast]
  rw [h, ← relabelLegs_relabelLegs, relabelLegs_flipButLast_tree, map_smul,
    relabelLegs_rev_tree, smul_smul, ← pow_add, ← two_mul, pow_mul]
  simp

theorem succ_succAbove_eq_castSucc_succAbove {n : ℕ} {j t : Fin n} (h : t ≠ j) :
    j.succ.succAbove t = j.castSucc.succAbove t := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [Fin.succAbove_succ_of_le _ _ h.le, Fin.succAbove_castSucc_of_lt _ _ h]
  · rw [Fin.succAbove_succ_of_lt _ _ h, Fin.succAbove_castSucc_of_le _ _ h.le]

theorem map_succAbove_nonlast_perm (k : ℕ) {p : Fin (k + 3)} (hp : p ≠ Fin.last (k + 2)) :
    ((nonlast k).map p.succAbove).Perm ((nonlast (k + 1)).erase p) := by
  refine (List.perm_ext_iff_of_nodup ((nonlast_nodup k).map Fin.succAbove_right_injective)
    ((nonlast_nodup (k + 1)).erase p)).2 fun a => ?_
  rw [(nonlast_nodup (k + 1)).mem_erase_iff, mem_nonlast]
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    exact ⟨Fin.succAbove_ne p b, Fin.succAbove_ne_last hp (mem_nonlast.1 hb)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq h1
    refine List.mem_map.2 ⟨b, mem_nonlast.2 fun hb => h2 ?_, rfl⟩
    rw [hb, Fin.succAbove_ne_last_last hp]

/-- Proposition 2.7 of Le, Murakami and Ohtsuki for two neighbouring legs `j`, `j + 1` of
`T_{k+3}`, neither the first nor the last leg. -/
theorem tree_sub_swap_inner (k : ℕ) (j : Fin (k + 2)) (hj0 : j ≠ 0)
    (hjl : j ≠ Fin.last (k + 1)) :
    tree R (k + 1) - Space.relabelLegs R (Equiv.swap j.castSucc j.succ) (tree R (k + 1)) =
      Space.relabelLegs R (graftEquiv j.castSucc) (Space.graft R j (tree R k)) := by
  have hxl : j.castSucc ≠ Fin.last (k + 2) := (Fin.castSucc_lt_last j).ne
  have hx'l : j.succ ≠ Fin.last (k + 2) := by
    rw [← Fin.succ_last]
    exact fun h => hjl (Fin.succ_injective _ h)
  have hxx' : j.castSucc < j.succ := Fin.castSucc_lt_succ
  have hadj : ∀ t ∈ nonlast (k + 1), ¬(j.castSucc < t ∧ t < j.succ) := by
    rintro t - ⟨h1, h2⟩
    rw [Fin.lt_def] at h1 h2
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  have h0x : (0 : Fin (k + 3)) ≠ j.castSucc := fun h =>
    hj0 (Fin.castSucc_injective _ (h.symm.trans Fin.castSucc_zero.symm))
  have h0x' : (0 : Fin (k + 3)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  have hW3 := sum_words_swap (R := R) (fun W => combWord R (W ++ [Fin.last (k + 2)]))
    (nonlast (k + 1)) (nonlast_nodup (k + 1)) (mem_nonlast.2 hxl) (mem_nonlast.2 hx'l) hxx' hadj
    h0x h0x'
  rw [length_nonlast] at hW3
  have hL : tree R (k + 1) -
      Space.relabelLegs R (Equiv.swap j.castSucc j.succ) (tree R (k + 1)) =
      ∑ W ∈ (words (nonlast (k + 1))).filter (fun W => W.head? = some 0),
        algebraMap ℚ R (eul (k + 2) (des W)) • (combWord R (W ++ [Fin.last (k + 2)]) -
          combWord R (W.map (Equiv.swap j.castSucc j.succ) ++ [Fin.last (k + 2)])) := by
    rw [tree_eq_treeFrom, treeFrom, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [map_smul, relabelLegs_combWord, List.map_append, List.map_singleton,
      Equiv.swap_apply_of_ne_of_ne hxl.symm hx'l.symm, smul_sub]
  rw [hL, hW3]
  have hperm := map_succAbove_nonlast_perm k hx'l
  have hf0 : j.succ.succAbove (0 : Fin (k + 2)) = 0 :=
    Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero j)
  have key := sum_words_map j.succ.succAbove Fin.succAbove_right_injective (nonlast k) 0
    (fun V => algebraMap ℚ R (eul (k + 2 - 1) (des V)) •
      (combWord R ((V.flatMap fun t => if t = j.castSucc then [j.castSucc, j.succ] else [t]) ++
          [Fin.last (k + 2)]) -
        combWord R ((V.flatMap fun t => if t = j.castSucc then [j.succ, j.castSucc] else [t]) ++
          [Fin.last (k + 2)])))
  rw [hf0, words_congr hperm] at key
  rw [key, tree_eq_treeFrom R k, treeFrom, map_sum, map_sum]
  refine Finset.sum_congr rfl fun V hV => ?_
  rw [Finset.mem_filter, mem_words] at hV
  obtain ⟨hVp, hVh⟩ := hV
  have hjV : j ∈ V := hVp.mem_iff.2 (mem_nonlast.2 hjl)
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hjV
  have hnd : (u ++ j :: v).Nodup := hVp.nodup_iff.2 (nonlast_nodup k)
  rw [List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hnd
  obtain ⟨⟨hju, hjv⟩, -⟩ := hnd
  have hu : u ≠ [] := by
    rintro rfl
    simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hVh
    exact hj0 hVh
  have hdes : des ((u ++ j :: v).map j.succ.succAbove) = des (u ++ j :: v) :=
    des_map_of_strictMonoOn _ _ fun a _ b _ hab => Fin.strictMono_succAbove _ hab
  have hmu : u.map j.succ.succAbove = u.map j.castSucc.succAbove :=
    List.map_congr_left fun t ht =>
      succ_succAbove_eq_castSucc_succAbove fun h => hju (h ▸ ht)
  have hmv : v.map j.succ.succAbove = v.map j.castSucc.succAbove :=
    List.map_congr_left fun t ht =>
      succ_succAbove_eq_castSucc_succAbove fun h => hjv (h ▸ ht)
  have hxu : j.castSucc ∉ u.map j.castSucc.succAbove := fun h => by
    obtain ⟨t, -, ht⟩ := List.mem_map.1 h
    exact Fin.succAbove_ne _ _ ht
  have hxv : j.castSucc ∉ v.map j.castSucc.succAbove := fun h => by
    obtain ⟨t, -, ht⟩ := List.mem_map.1 h
    exact Fin.succAbove_ne _ _ ht
  have hfork := combWord_fork (R := R) (graftEquiv j.castSucc) u hu j v (Fin.last (k + 1))
  simp only [graftEquiv_inl, graftEquiv_inr, Fin.succAbove_castSucc_self,
    Fin.succAbove_ne_last_last hxl] at hfork
  have e1 : (u ++ j :: v) ++ [Fin.last (k + 1)] = u ++ j :: (v ++ [Fin.last (k + 1)]) := by
    simp
  rw [hdes, List.map_append, List.map_cons, Fin.succAbove_succ_self, hmu, hmv,
    flatMap_pair_append_cons hxu hxv, flatMap_pair_append_cons hxu hxv, map_smul, map_smul,
    e1, hfork]
  congr 3 <;> simp

theorem finRotate_castSucc_of_ne_last {n : ℕ} {j : Fin (n + 1)} (hj : j ≠ Fin.last n) :
    finRotate (n + 2) j.castSucc = (finRotate (n + 1) j).castSucc := by
  apply Fin.ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last j).ne, Fin.val_castSucc,
    Fin.val_castSucc, coe_finRotate_of_ne_last hj]

theorem finRotate_succ_of_ne_last {n : ℕ} {j : Fin (n + 1)} (hj : j ≠ Fin.last n) :
    finRotate (n + 2) j.succ = (finRotate (n + 1) j).succ := by
  have h : j.succ ≠ Fin.last (n + 1) := by
    rw [← Fin.succ_last]
    exact fun h => hj (Fin.succ_injective _ h)
  apply Fin.ext
  rw [coe_finRotate_of_ne_last h, Fin.val_succ, Fin.val_succ, coe_finRotate_of_ne_last hj]

theorem graftEquiv_trans_finRotate (k : ℕ) {j : Fin (k + 2)} (hj : j ≠ Fin.last (k + 1)) :
    (graftEquiv j.castSucc).trans (finRotate (k + 3)) =
      (Equiv.sumCongr (finRotate (k + 2)) (Equiv.refl Unit)).trans
        (graftEquiv (finRotate (k + 2) j).castSucc) := by
  have hjv : (j : ℕ) < k + 1 := by
    have := Fin.lt_last_iff_ne_last.2 hj
    simpa [Fin.lt_def] using this
  ext s : 1
  rcases s with i | u
  · simp only [Equiv.trans_apply, graftEquiv_inl, Equiv.sumCongr_apply, Sum.map_inl]
    apply Fin.ext
    have hi := i.isLt
    simp only [coe_finRotate, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.ext_iff,
      Fin.val_last, apply_ite Fin.val, Fin.val_succ]
    split_ifs <;> omega
  · simp only [Equiv.trans_apply, graftEquiv_inr, Equiv.sumCongr_apply, Sum.map_inr]
    exact finRotate_castSucc_of_ne_last hj

/-- The relation of Proposition 2.7 for the legs `j`, `j + 1` is equivalent to the relation for
the legs `j + 1`, `j + 2`, by rotating the legs. -/
theorem tree_sub_swap_iff_rotate (k : ℕ) {j : Fin (k + 2)} (hj : j ≠ Fin.last (k + 1)) :
    tree R (k + 1) - Space.relabelLegs R (Equiv.swap j.castSucc j.succ) (tree R (k + 1)) =
        Space.relabelLegs R (graftEquiv j.castSucc) (Space.graft R j (tree R k)) ↔
      tree R (k + 1) - Space.relabelLegs R
          (Equiv.swap (finRotate (k + 2) j).castSucc (finRotate (k + 2) j).succ)
          (tree R (k + 1)) =
        Space.relabelLegs R (graftEquiv (finRotate (k + 2) j).castSucc)
          (Space.graft R (finRotate (k + 2) j) (tree R k)) := by
  have hL : Space.relabelLegs R (finRotate (k + 3))
      (tree R (k + 1) - Space.relabelLegs R (Equiv.swap j.castSucc j.succ) (tree R (k + 1))) =
      tree R (k + 1) - Space.relabelLegs R
          (Equiv.swap (finRotate (k + 2) j).castSucc (finRotate (k + 2) j).succ)
          (tree R (k + 1)) := by
    have hs : (Equiv.swap j.castSucc j.succ).trans (finRotate (k + 3)) =
        (finRotate (k + 3)).trans
          (Equiv.swap (finRotate (k + 2) j).castSucc (finRotate (k + 2) j).succ) := by
      rw [← finRotate_castSucc_of_ne_last hj, ← finRotate_succ_of_ne_last hj,
        ← Equiv.symm_trans_swap_trans, ← Equiv.trans_assoc, ← Equiv.trans_assoc,
        Equiv.self_trans_symm, Equiv.refl_trans]
    rw [map_sub, relabelLegs_finRotate_tree, relabelLegs_relabelLegs, hs,
      ← relabelLegs_relabelLegs, relabelLegs_finRotate_tree]
  have hR : Space.relabelLegs R (finRotate (k + 3))
      (Space.relabelLegs R (graftEquiv j.castSucc) (Space.graft R j (tree R k))) =
      Space.relabelLegs R (graftEquiv (finRotate (k + 2) j).castSucc)
          (Space.graft R (finRotate (k + 2) j) (tree R k)) := by
    rw [relabelLegs_relabelLegs, graftEquiv_trans_finRotate k hj, ← relabelLegs_relabelLegs,
      ← Space.graft_relabelLegs, relabelLegs_finRotate_tree]
  constructor
  · intro h
    rw [← hL, ← hR, h]
  · intro h
    have h' := congrArg (Space.relabelLegs R (finRotate (k + 3)).symm)
      (hL.trans (h.trans hR.symm))
    rwa [relabelLegs_relabelLegs, relabelLegs_relabelLegs, Equiv.self_trans_symm,
      relabelLegs_refl, relabelLegs_refl] at h'

omit [Algebra ℚ R] in
theorem stdComb_eq_combWord (n : ℕ) : stdComb R n = combWord R (List.finRange n) := by
  have h := combWord_ofFn (R := R) (Equiv.refl (Fin n))
  rw [relabelLegs_refl] at h
  rw [← h]
  congr 1

theorem tree_sub_swap_zero :
    tree R 1 - Space.relabelLegs R (Equiv.swap (0 : Fin 2).castSucc (0 : Fin 2).succ) (tree R 1) =
      Space.relabelLegs R (graftEquiv (0 : Fin 2).castSucc)
        (Space.graft R (0 : Fin 2) (tree R 0)) := by
  have h1 : tree R 1 = algebraMap ℚ R (1 / 2) • combWord R [0, 1, 2] := by
    rw [tree_one, ← comb_one]
    change _ • stdComb R 3 = _
    rw [stdComb_eq_combWord]
    rfl
  have h0 : tree R 0 = combWord R [0, 1] := by
    rw [tree_zero]
    change stdComb R 2 = _
    rw [stdComb_eq_combWord]
    rfl
  have hsw : Space.relabelLegs R (Equiv.swap (0 : Fin 3) 1) (combWord R [0, 1, 2]) =
      - combWord R [0, 1, 2] := by
    have e : [(0 : Fin 3), 1, 2].map (Equiv.swap (0 : Fin 3) 1) = [1, 0, 2] := by decide
    rw [relabelLegs_combWord, e, combWord_swap_first _ _ _ (by simp)]
  have hg := graft_combWord_first (R := R) (graftEquiv (0 : Fin 3)) (0 : Fin 2) [1] (by simp)
  have e2 : graftEquiv (0 : Fin 3) (Sum.inr ()) :: graftEquiv (0 : Fin 3) (Sum.inl 0) ::
      List.map (fun l => graftEquiv (0 : Fin 3) (Sum.inl l)) [1] = [0, 1, 2] := by
    simp only [graftEquiv_inr, graftEquiv_inl, List.map_cons, List.map_nil]
    decide
  rw [e2] at hg
  rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, h1, h0, hg, map_smul, hsw, smul_neg,
    sub_neg_eq_add, ← add_smul, ← map_add]
  norm_num

/-- Proposition 2.7 of Le, Murakami and Ohtsuki: exchanging two neighbouring legs `j`, `j + 1`
of `T_{k+3}`. The difference is `T_{k+2}` with a fork grafted at its leg `j`: the new leg is
named `j` and the old legs `j, …, k + 1` are renamed `j + 1, …, k + 2`. -/
theorem tree_sub_swap (k : ℕ) (j : Fin (k + 2)) :
    tree R (k + 1) - Space.relabelLegs R (Equiv.swap j.castSucc j.succ) (tree R (k + 1)) =
      Space.relabelLegs R (graftEquiv j.castSucc) (Space.graft R j (tree R k)) := by
  have key : ∀ (i : ℕ) (hi : i < k + 2),
      (tree R (k + 1) - Space.relabelLegs R
          (Equiv.swap (⟨i, hi⟩ : Fin (k + 2)).castSucc (⟨i, hi⟩ : Fin (k + 2)).succ)
          (tree R (k + 1)) =
        Space.relabelLegs R (graftEquiv (⟨i, hi⟩ : Fin (k + 2)).castSucc)
          (Space.graft R (⟨i, hi⟩ : Fin (k + 2)) (tree R k))) ↔
      (tree R (k + 1) - Space.relabelLegs R
          (Equiv.swap (0 : Fin (k + 2)).castSucc (0 : Fin (k + 2)).succ) (tree R (k + 1)) =
        Space.relabelLegs R (graftEquiv (0 : Fin (k + 2)).castSucc)
          (Space.graft R (0 : Fin (k + 2)) (tree R k))) := by
    intro i
    induction i with
    | zero => intro hi; rfl
    | succ i ih =>
      intro hi
      have hne : (⟨i, by omega⟩ : Fin (k + 2)) ≠ Fin.last (k + 1) := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_last] at this
        omega
      have hrot : finRotate (k + 2) ⟨i, by omega⟩ = ⟨i + 1, hi⟩ :=
        Fin.ext (by rw [coe_finRotate_of_ne_last hne])
      rw [← hrot, ← tree_sub_swap_iff_rotate R k hne]
      exact ih (by omega)
  refine (key j.val j.isLt).2 ?_
  rcases k with _ | k
  · exact tree_sub_swap_zero R
  · have h1 := tree_sub_swap_inner R (k + 1) 1 (by simp) (by
      intro h
      have := congrArg Fin.val h
      simp at this)
    exact (key 1 (by omega)).1 h1

end LMO

