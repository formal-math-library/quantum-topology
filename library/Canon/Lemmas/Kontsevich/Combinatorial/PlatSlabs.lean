/-
The word of crossings, cups and caps of a plat.
-/
import Canon.Lemmas.Tangle.Ribbon.Word
import Canon.Lemmas.Kontsevich.Plat.WordDatum

/-!
# The slab word of a plat

A plat of a word `W` of Artin generators on `2 * n` strands is, read upwards, `n` cups, the
crossings of the letters of `W` from the last to the first, and `n` caps.  The strands that start
at even places are directed upwards and those at odd places downwards, so every cup is passed
from right to left and every cap from left to right.  The cups are born from the right, the last
pair first, and the caps close from the left, the first pair first: this is the order of the tips
in `Kontsevich.Plat.wordDatum`.

## Main definitions

* `Kontsevich.Plat.platSign`: the sign of the strand of a bottom place, `true` for downwards.
* `Kontsevich.Plat.strandSigns W`: the signs of the places below the plat word `W`, read on the
  strands that a word performed there brings to the bottom.
* `Kontsevich.Plat.pairWord j`: the sign word of `j` pairs.
* `Kontsevich.Plat.cupSlabs`, `letterSlabs`, `capSlabs`, `platSlabs`: the slabs of a plat.

## Main statements

* `Kontsevich.Plat.isPath_letterSlabs`, `Kontsevich.Plat.isPath_platSlabs`: the slabs are typed
  words.
-/

open Autonomous.WordCat Braid StrandChord.Plat

namespace Kontsevich

namespace Plat

variable {n : ℕ}

/-- The sign of the strand that starts at a bottom place of a plat: `true`, downwards, at the odd
places. -/
def platSign (e : Fin (2 * n)) : Bool :=
  !isUp e

/-- The signs of the places above the word `W`, performed over strands that leave the bottom
places with their plat signs: the sign of the place `q` is that of the strand
`Braid.strandPerm W q`. -/
def strandSigns (W : List (Fin (2 * n - 1) × Bool)) : List Bool :=
  List.ofFn fun q => platSign (strandPerm W q)

/-- The sign word of `j` pairs of strands, upwards and downwards. -/
def pairWord : ℕ → List Bool
  | 0 => []
  | j + 1 => false :: true :: pairWord j

/-- The crossing of the letter `a` between strands with the signs `l`. -/
def letterSlab (l : List Bool) (a : Fin (2 * n - 1) × Bool) : Slab TangleB.RibbonCat.sig :=
  ⟨l.take a.1, .box (a.2, l.getD a.1 false, l.getD (a.1 + 1) false), l.drop (a.1 + 2)⟩

/-- The crossings of the letters of a word, read upwards: the last letter is the lowest. -/
def letterSlabs :
    List (Fin (2 * n - 1) × Bool) → List (Slab TangleB.RibbonCat.sig)
  | [] => []
  | a :: W => letterSlabs W ++ [letterSlab (strandSigns W) a]

/-- The slab of a cup born to the left of `j` pairs. -/
def cupSlab (j : ℕ) : Slab TangleB.RibbonCat.sig :=
  ⟨[], .cup false, pairWord j⟩

/-- The slab of a cap that closes to the left of `j` pairs. -/
def capSlab (j : ℕ) : Slab TangleB.RibbonCat.sig :=
  ⟨[], .cap true, pairWord j⟩

/-- The cups of a plat of `n` pairs, read upwards. -/
def cupSlabs (n : ℕ) : List (Slab TangleB.RibbonCat.sig) :=
  (List.range n).map cupSlab

/-- The caps of a plat of `n` pairs, read upwards. -/
def capSlabs (n : ℕ) : List (Slab TangleB.RibbonCat.sig) :=
  (List.range n).reverse.map capSlab

/-- The slabs of the plat of the word `W`, read upwards. -/
def platSlabs (W : List (Fin (2 * n - 1) × Bool)) : List (Slab TangleB.RibbonCat.sig) :=
  cupSlabs n ++ (letterSlabs W ++ capSlabs n)

/-- The cups lead from the empty word to the pairs. -/
theorem isPath_cupSlabs (n : ℕ) :
    IsPath (S := TangleB.RibbonCat.sig) [] (cupSlabs n) (pairWord n) := by
  induction n with
  | zero => exact rfl
  | succ n ih =>
    rw [cupSlabs, List.range_succ, List.map_append]
    refine ih.append ⟨?_, ?_⟩
    · simp [cupSlab, Slab.src, Gen.dom]
    · show _ = pairWord (n + 1)
      simp [cupSlab, Slab.tgt, Gen.cod, pairWord]

/-- The caps lead from the pairs to the empty word. -/
theorem isPath_capSlabs (n : ℕ) :
    IsPath (S := TangleB.RibbonCat.sig) (pairWord n) (capSlabs n) [] := by
  induction n with
  | zero => exact rfl
  | succ n ih =>
    rw [capSlabs, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons]
    refine ⟨?_, ?_⟩
    · simp [capSlab, Slab.src, Gen.dom, pairWord]
    · simpa [capSlab, Slab.tgt, Gen.cod, capSlabs] using ih

/-- A list read at two neighbouring places. -/
theorem eq_take_append_pair {l : List Bool} {p : ℕ} (hp : p + 1 < l.length) :
    l = l.take p ++ ([l.getD p false, l.getD (p + 1) false] ++ l.drop (p + 2)) := by
  conv_lhs => rw [← List.take_append_drop p l]
  congr 1
  rw [List.drop_eq_getElem_cons (by omega : p < l.length),
    List.drop_eq_getElem_cons hp, ← List.getElem_eq_getD (h := by omega),
    ← List.getElem_eq_getD (h := hp)]
  rfl

/-- The signs above a letter: the two strands of the letter change places. -/
theorem strandSigns_cons (a : Fin (2 * n - 1) × Bool) (W : List (Fin (2 * n - 1) × Bool)) :
    strandSigns (a :: W) = (strandSigns W).take a.1 ++
      ([(strandSigns W).getD (a.1 + 1) false, (strandSigns W).getD a.1 false] ++
        (strandSigns W).drop (a.1 + 2)) := by
  have ha := a.1.isLt
  have hlen : ∀ V : List (Fin (2 * n - 1) × Bool), (strandSigns V).length = 2 * n :=
    fun V => by simp [strandSigns]
  have hget : ∀ (V : List (Fin (2 * n - 1) × Bool)) (i : ℕ) (hi : i < (strandSigns V).length),
      (strandSigns V)[i] = platSign (strandPerm V ⟨i, hlen V ▸ hi⟩) := fun V i hi => by
    simp [strandSigns]
  refine List.ext_getElem ?_ fun i h1 h2 => ?_
  · simp [hlen]
    omega
  · rw [hget, strandPerm_cons, Equiv.Perm.mul_apply]
    simp only [List.getElem_append, List.length_take, hlen,
      show min a.1.val (2 * n) = a.1.val by omega]
    rw [hlen] at h1
    split_ifs with hi hi'
    · rw [List.getElem_take, hget]
      refine congrArg _ (congrArg _ (Fin.ext ?_))
      rw [adjSwap_val_other a.1 (by dsimp only; omega) (by dsimp only; omega)]
    · simp only [List.length_cons, List.length_nil] at hi'
      rcases (show i = a.1.val ∨ i = a.1.val + 1 by omega) with rfl | rfl
      · simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [← List.getElem_eq_getD (h := by rw [hlen]; omega), hget]
        refine congrArg _ (congrArg _ (Fin.ext ?_))
        rw [adjSwap_val_left a.1 rfl]
      · simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [← List.getElem_eq_getD (h := by rw [hlen]; omega), hget]
        refine congrArg _ (congrArg _ (Fin.ext ?_))
        rw [adjSwap_val_right a.1 rfl]
    · simp only [List.length_cons, List.length_nil] at hi'
      simp only [List.getElem_drop, List.length_cons, List.length_nil]
      rw [hget]
      refine congrArg _ (congrArg _ (Fin.ext ?_))
      rw [adjSwap_val_other a.1 (by dsimp only; omega) (by dsimp only; omega)]
      dsimp only
      omega

/-- The places at the bottom carry the pairs. -/
theorem strandSigns_nil : strandSigns ([] : List (Fin (2 * n - 1) × Bool)) = pairWord n := by
  have h : ∀ m : ℕ, (List.ofFn fun q : Fin (2 * m) => decide (q.val % 2 = 1)) = pairWord m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.ofFn_congr (show 2 * (m + 1) = 2 * m + 1 + 1 by ring), List.ofFn_succ,
        List.ofFn_succ, pairWord]
      simp only [Fin.val_succ, Fin.val_zero, Fin.val_cast]
      refine congrArg₂ _ rfl (congrArg₂ _ rfl ?_)
      rw [← ih]
      refine congrArg List.ofFn (funext fun q => ?_)
      congr 1
      exact propext (by omega)
  rw [← h n]
  refine congrArg List.ofFn (funext fun q => ?_)
  simp only [strandPerm_nil, Equiv.Perm.one_apply, platSign, isUp]
  rcases Nat.mod_two_eq_zero_or_one q.val with hq | hq <;> simp [hq]

/-- The crossings of a word lead from the pairs to the signs above the word. -/
theorem isPath_letterSlabs (W : List (Fin (2 * n - 1) × Bool)) :
    IsPath (S := TangleB.RibbonCat.sig) (pairWord n) (letterSlabs W) (strandSigns W) := by
  induction W with
  | nil => exact (strandSigns_nil (n := n)).symm
  | cons a W ih =>
    rw [letterSlabs]
    refine ih.append ⟨?_, ?_⟩
    · have hl : a.1.val + 1 < (strandSigns W).length := by
        simp [strandSigns]
        omega
      exact eq_take_append_pair hl
    · exact (strandSigns_cons a W).symm

/-- Above a plat word the places carry the pairs again. -/
theorem strandSigns_of_isPlatWord {W : List (Fin (2 * n - 1) × Bool)} (hW : IsPlatWord W) :
    strandSigns W = pairWord n := by
  rw [← strandSigns_nil (n := n)]
  refine congrArg List.ofFn (funext fun q => ?_)
  have h := hW (strandPerm W q)
  rw [strandPerm_eq_toPerm_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
  show (!decide _) = !decide _
  refine congrArg _ (decide_eq_decide.2 ?_)
  simp only [strandPerm_nil, Equiv.Perm.one_apply]
  rw [strandPerm_eq_toPerm_inv, Equiv.Perm.inv_def]
  omega

/-- The slabs of a plat word are a typed word of a closed diagram. -/
theorem isPath_platSlabs {W : List (Fin (2 * n - 1) × Bool)} (hW : IsPlatWord W) :
    IsPath (S := TangleB.RibbonCat.sig) [] (platSlabs W) [] := by
  refine (isPath_cupSlabs n).append ((isPath_letterSlabs W).append ?_)
  rw [strandSigns_of_isPlatWord hW]
  exact isPath_capSlabs n

end Plat

end Kontsevich
