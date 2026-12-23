import Canon.Lemmas.GarsideBaxter.DualBraid.NoncrossingMoves
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Noncrossing partitions coded by numbers

A partition of `0, …, n - 1` is given by the list of the least elements of the blocks of the
points. Its code is the bit mask of the pairs of related points, so that refinement is a bitwise
test; its leaf mask records the ordered pairs `(i, j)` of neighbouring points of the cycle such
that `i` is alone in its block or in the block of `j`; its height is the number of points that are
not least in their blocks.

## Main results

* `GarsideBaxter.NCCode.labelList_mem_labels`: the computed list of all lists is complete.
* `GarsideBaxter.NCCode.le_iff_code`: refinement in terms of codes.
* `GarsideBaxter.NCCode.height_strictMono`: the height is strictly monotone.
-/

namespace GarsideBaxter.NCCode

open DualBraid

/-- Joining the point `k` to the block with least element `j` makes it cross a block, for a
partition of the points below `k` given by `l`. -/
def closesCrossing (l : List ℕ) (k j : ℕ) : Bool :=
  (List.range k).any fun b => l.getD b 0 == j &&
    (List.range b).any fun a => l.getD a 0 != j &&
      (List.range k).any fun c => Nat.blt b c && l.getD c 0 == l.getD a 0

/-- The noncrossing partitions of `0, …, k - 1` as lists of least elements of blocks. -/
def labels : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (labels k).flatMap fun l =>
      (((List.range (k + 1)).filter fun j => j == k || l.getD j 0 == j).filter
        fun j => !closesCrossing l k j).map fun j => l ++ [j]

/-- The number whose digit `q < k` is `f q`. -/
def ofBits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bif f k then ofBits f k ||| 1 <<< k else ofBits f k

/-- The bit mask of the pairs of related points. -/
def code (n : ℕ) (l : List ℕ) : ℕ :=
  ofBits (fun q => l.getD (q / n) 0 == l.getD (q % n) 0) (n * n)

/-- The second point of the pair numbered `q`: the pairs `2 i` and `2 i + 1` are those of `i` with
its two neighbours on the cycle. -/
def leafEnd (n q : ℕ) : ℕ := bif q % 2 == 0 then (q / 2 + 1) % n else (q / 2 + (n - 1)) % n

/-- The bit mask of the leaf pairs of a partition. -/
def leafMask (n : ℕ) (l : List ℕ) : ℕ :=
  ofBits (fun q => l.getD (q / 2) 0 == l.getD (leafEnd n q) 0 ||
    (List.range n).all fun k => k == q / 2 || l.getD k 0 != l.getD (q / 2) 0) (2 * n)

/-- The number of points that are not least in their blocks. -/
def height (n : ℕ) (l : List ℕ) : ℕ := (List.range n).countP fun k => l.getD k 0 != k

/-- The digits of `ofBits f k` are the first `k` values of `f`. -/
theorem testBit_ofBits (f : ℕ → Bool) (k i : ℕ) :
    (ofBits f k).testBit i = (decide (i < k) && f i) := by
  induction k with
  | zero => simp [ofBits]
  | succ k ih =>
    rcases eq_or_ne i k with rfl | hi
    · cases h : f i <;> simp [ofBits, h, ih, Nat.testBit_shiftLeft]
    · have : (1 <<< k).testBit i = false := by
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow_of_ne (Ne.symm hi)]
      cases h : f k <;> simp [ofBits, h, ih, this, show i < k + 1 ↔ i < k by omega]

variable {n : ℕ}

open scoped Classical in
/-- The least element of the block of `k`. -/
noncomputable def leastInBlock (p : NoncrossingPartition n) (k : Fin n) : Fin n :=
  ({x | p.1 k x} : Finset (Fin n)).min' ⟨k, by simp⟩

/-- A point is in the block of the least element of its block. -/
theorem rel_leastInBlock (p : NoncrossingPartition n) (k : Fin n) :
    p.1 k (leastInBlock p k) := by
  classical
  rw [leastInBlock]
  simpa using Finset.min'_mem ({x | p.1 k x} : Finset (Fin n)) ⟨k, by simp⟩

/-- The least element of a block is at most every element of it. -/
theorem leastInBlock_le (p : NoncrossingPartition n) {k x : Fin n} (h : p.1 k x) :
    leastInBlock p k ≤ x := by
  classical
  exact Finset.min'_le _ _ (by simpa using h)

/-- Two points have the same least element exactly when they share a block. -/
theorem leastInBlock_eq_iff (p : NoncrossingPartition n) {a b : Fin n} :
    leastInBlock p a = leastInBlock p b ↔ p.1 a b := by
  refine ⟨fun h => p.1.trans' (rel_leastInBlock p a) (h ▸ p.1.symm' (rel_leastInBlock p b)),
    fun h => le_antisymm ?_ ?_⟩
  · exact leastInBlock_le p (p.1.trans' h (rel_leastInBlock p b))
  · exact leastInBlock_le p (p.1.trans' (p.1.symm' h) (rel_leastInBlock p a))

/-- The list of the least elements of the blocks. -/
noncomputable def labelList (p : NoncrossingPartition n) : List ℕ :=
  List.ofFn fun k => (leastInBlock p k : ℕ)

/-- The label of a point is the least element of its block. -/
theorem getD_labelList (p : NoncrossingPartition n) (k : Fin n) :
    (labelList p).getD k 0 = leastInBlock p k := by
  rw [List.getD_eq_getElem _ _ (by simp [labelList])]
  simp [labelList]

/-- The search meets the labels of every noncrossing partition. -/
theorem labelList_mem_labels (p : NoncrossingPartition n) : labelList p ∈ labels n := by
  suffices h : ∀ k ≤ n, (labelList p).take k ∈ labels k by
    simpa [List.take_of_length_le, labelList] using h n le_rfl
  intro k hk
  induction k with
  | zero => simp [labels]
  | succ k ih =>
    have hlt : k < n := hk
    set x : Fin n := ⟨k, hlt⟩
    have hget : ∀ y : Fin n, y < x →
        ((labelList p).take k).getD y 0 = leastInBlock p y := fun y hy => by
      rw [List.getD_eq_getElem _ _ (by simp [labelList]; exact hy),
        List.getElem_take]
      simp [labelList]
    simp only [labels, List.mem_flatMap]
    refine ⟨_, ih (Nat.le_of_succ_le hk), List.mem_map.2 ⟨leastInBlock p x, ?_, ?_⟩⟩
    · have hle : leastInBlock p x ≤ x := leastInBlock_le p (p.1.refl' x)
      simp only [List.mem_filter, List.mem_range, Bool.or_eq_true, beq_iff_eq,
        Bool.not_eq_true']
      refine ⟨⟨Nat.lt_succ_of_le hle, ?_⟩, ?_⟩
      · rcases hle.eq_or_lt with h | h
        · exact .inl (by rw [h])
        · rw [hget _ h, Fin.val_inj, leastInBlock_eq_iff]
          exact .inr (p.1.symm' (rel_leastInBlock p x))
      · rw [Bool.eq_false_iff]
        intro hc
        simp only [closesCrossing, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
          bne_iff_ne, Nat.blt_eq] at hc
        obtain ⟨b, hb, hbx, a, ha, hax, c, hc, hbc, hca⟩ := hc
        lift b to Fin n using hb.trans hlt
        lift a to Fin n using ha.trans b.2
        lift c to Fin n using hc.trans hlt
        rw [hget b hb, Fin.val_inj, leastInBlock_eq_iff] at hbx
        rw [hget a (Fin.lt_def.2 (lt_trans ha hb))] at hax hca
        rw [hget c hc, Fin.val_inj, leastInBlock_eq_iff] at hca
        refine hax ?_
        rw [Fin.val_inj, leastInBlock_eq_iff]
        exact p.1.trans' (p.2 a b c x ha hbc hc (p.1.symm' hca) hbx) hbx
    · rw [List.take_succ_eq_append_getElem (by simpa [labelList] using hlt)]
      simp [labelList, x]

/-- The code has the digit of a pair exactly when the pair shares a block. -/
theorem testBit_code (p : NoncrossingPartition n) {a b : Fin n} :
    (code n (labelList p)).testBit (a * n + b) = true ↔ p.1 a b := by
  have h : (a : ℕ) * n + b < n * n :=
    calc (a : ℕ) * n + b < (a + 1) * n := by rw [Nat.succ_mul]; omega
      _ ≤ n * n := Nat.mul_le_mul_right n a.2
  rw [code, testBit_ofBits, decide_eq_true h, Bool.true_and, beq_iff_eq,
    Nat.mul_add_mod', Nat.mod_eq_of_lt b.2, Nat.add_comm ((a : ℕ) * n),
    Nat.add_mul_div_right _ _ (Fin.pos a), Nat.div_eq_of_lt b.2, Nat.zero_add,
    getD_labelList, getD_labelList, Fin.val_inj, leastInBlock_eq_iff]

/-- The order of partitions is inclusion of codes. -/
theorem le_iff_code {p q : NoncrossingPartition n} :
    p ≤ q ↔ code n (labelList p) &&& code n (labelList q) = code n (labelList p) := by
  refine ⟨fun h => Nat.eq_of_testBit_eq fun i => ?_, fun h => ?_⟩
  · rw [Nat.testBit_and]
    cases hi : (code n (labelList p)).testBit i
    · rfl
    rw [Bool.true_and]
    have hlt : i < n * n := by
      rw [code, testBit_ofBits] at hi
      simpa using (Bool.and_eq_true_iff.1 hi).1
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hlt
    obtain ⟨a, b, rfl⟩ : ∃ a b : Fin n, i = a * n + b :=
      ⟨⟨i / n, Nat.div_lt_of_lt_mul hlt⟩, ⟨i % n, Nat.mod_lt _ hn⟩,
        (Nat.div_add_mod' i n).symm⟩
    exact (testBit_code q).2 (h ((testBit_code p).1 hi))
  · intro a b hab
    have hb := (testBit_code p).2 hab
    rw [← h, Nat.testBit_and, Bool.and_eq_true] at hb
    exact (testBit_code q).1 hb.2

/-- The height counts the points that are not least in their blocks. -/
theorem height_eq_card (p : NoncrossingPartition n) :
    height n (labelList p) =
      (Finset.univ.filter fun k => leastInBlock p k ≠ k).card := by
  rw [height, List.countP_eq_length_filter,
    ← Finset.card_map Fin.valEmbedding (s := Finset.univ.filter fun k => leastInBlock p k ≠ k)]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_range, bne_iff_ne, Finset.mem_map,
    Finset.mem_univ,
    true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨⟨k, hk⟩, fun he => h (by rw [getD_labelList p ⟨k, hk⟩, he]), rfl⟩
  · rintro ⟨k, h, rfl⟩
    exact ⟨k.2, by rwa [getD_labelList, Ne, Fin.val_inj]⟩

/-- The number of blocks and the height add up to the number of points. -/
theorem numClasses_add_height (p : NoncrossingPartition n) :
    numClasses p.1 + height n (labelList p) = n := by
  let e : Quotient p.1 ≃ {k : Fin n // leastInBlock p k = k} :=
    { toFun := Quotient.lift (fun k => ⟨leastInBlock p k,
        (leastInBlock_eq_iff p).2 (p.1.symm' (rel_leastInBlock p k))⟩)
          fun a b h => Subtype.ext ((leastInBlock_eq_iff p).2 h)
      invFun := fun k => Quotient.mk p.1 k
      left_inv := fun x => x.inductionOn fun k =>
        Quotient.sound (p.1.symm' (rel_leastInBlock p k))
      right_inv := fun k => Subtype.ext k.2 }
  rw [numClasses, Nat.card_congr e, height_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- The height increases strictly along the order. -/
theorem height_strictMono {p q : NoncrossingPartition n} (h : p < q) :
    height n (labelList p) < height n (labelList q) := by
  have hp := numClasses_add_height p
  have hq := numClasses_add_height q
  by_contra hle
  exact h.ne (Subtype.ext (eq_of_le_of_numClasses_le h.le (by omega)))

/-- A set bit of the leaf mask is an ordered pair of neighbours whose first point is alone in its
block or in the block of the second. -/
theorem of_testBit_leafMask (p : NoncrossingPartition n) {q : ℕ} {i j : Fin n}
    (hi : (i : ℕ) = q / 2) (hj : (j : ℕ) = leafEnd n q)
    (h : (leafMask n (labelList p)).testBit q = true) :
    p.1 i j ∨ ∀ k, p.1 i k → k = i := by
  rw [leafMask, testBit_ofBits, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨-, h | h⟩ := h
  · rw [← hi, ← hj, getD_labelList, getD_labelList, Fin.val_inj, leastInBlock_eq_iff] at h
    exact .inl h
  · refine .inr fun k hk => ?_
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
    rcases h k k.2 with he | hne
    · exact Fin.ext (he.trans hi.symm)
    · refine absurd ?_ hne
      rw [← hi, getD_labelList, getD_labelList, Fin.val_inj, leastInBlock_eq_iff]
      exact p.1.symm' hk

end GarsideBaxter.NCCode
