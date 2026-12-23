import Batteries.Data.List.Lemmas
import Canon.Lemmas.Braid.HMWords
import Canon.Published3.Braid.ShuffleBraid

/-!
# The shuffle braids of Hogancamp and Mellit

One form of these words, in the namespace `Garside`, numbers the strands from the other side than
the official one, `Published3.shuffleWord` and `Published3.shufflePairWord`.

## Main results

* `Published3.Links.ShuffleWords.hmSortWord_eq`: the word of a sequence of zeros and ones is the
  official one, turned over.
* `Published3.Links.ShuffleWords.evalWord_hmWord`: the braid of a pair of sequences is conjugate to
  the official one, turned over.
-/

namespace Published3.Links.ShuffleWords

open Garside

/-- A braid word on `n` strands **turned over**: the strands are numbered from the other side. -/
def turnOver {n : ℕ} (w : Published3.Braid.Word n) : List (ℕ × Bool) :=
  w.map fun a => (n - 2 - a.1.val, a.2)

/-- A descending run, turned over. -/
theorem turnOver_run (n i j : ℕ) (hi : i < n) :
    turnOver (n := n) (positiveBraidWord
      ((List.finRange (n - 1)).filter fun s => j ≤ s.val ∧ s.val < i).reverse) =
      ascWord (n - 1 - i) (i - j) := by
  have h : ((List.finRange (n - 1)).filter fun s => j ≤ s.val ∧ s.val < i).map Fin.val =
      List.range' j (i - j) := by
    have h : ((List.finRange (n - 1)).filter fun s => j ≤ s.val ∧ s.val < i).map Fin.val =
        (List.range (n - 1)).filter fun s => j ≤ s ∧ s < i := by
      rw [← List.map_coe_finRange_eq_range, List.filter_map]
      rfl
    rw [h]
    refine List.Perm.eq_of_pairwise' (r := (· < ·)) (List.pairwise_lt_range.filter _)
      List.pairwise_lt_range' ?_
    refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
      List.nodup_range').mpr fun s => ?_
    simp
    lia
  have h' : turnOver (n := n) (positiveBraidWord
      ((List.finRange (n - 1)).filter fun s => j ≤ s.val ∧ s.val < i).reverse) =
      ((((List.finRange (n - 1)).filter fun s => j ≤ s.val ∧ s.val < i).map
        Fin.val).map fun s => (n - 2 - s, true)).reverse := by
    simp [turnOver, positiveBraidWord]
  rw [h', h, ascWord]
  refine List.ext_getElem (by simp) fun s h1 h2 => ?_
  simp at h1 ⊢
  lia

/-- The runs of a shuffle braid, turned over. -/
theorem turnOver_shuffleWord (v : List Bool) : turnOver (shuffleWord v) =
    (v.findIdxs not).zipIdx.flatMap fun p => ascWord (v.length - 1 - p.1) (p.1 - p.2) := by
  rw [turnOver, shuffleWord, positiveBraidWord, List.map_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun p hp => ?_
  have h : p.1 < v.length := by
    obtain ⟨h1, h2⟩ := List.mem_zipIdx' hp
    rw [h2]
    simpa using List.getElem_findIdxs_lt (s := 0) h1
  exact turnOver_run v.length p.1 p.2 h

/-- **The shuffle braids agree**: the word `A_v` is the word `α_v` turned over. -/
theorem hmSortWord_eq (v : List Bool) : hmSortWord v = turnOver (shuffleWord v) := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v b ih =>
    rw [turnOver_shuffleWord] at ih ⊢
    have hs : Garside.shiftWord 1 (hmSortWord v) = (v.findIdxs not).zipIdx.flatMap fun p =>
        ascWord (v.length - p.1) (p.1 - p.2) := by
      rw [ih, Garside.shiftWord, List.map_flatMap]
      refine List.flatMap_congr fun p hp => ?_
      have h : p.1 < v.length := by
        obtain ⟨h1, h2⟩ := List.mem_zipIdx' hp
        rw [h2]
        simpa using List.getElem_findIdxs_lt (s := 0) h1
      refine List.ext_getElem (by simp [ascWord]) fun s h1 h2 => ?_
      simp [ascWord] at h1 ⊢
      lia
    cases b
    · have h : v.countP not = v.count false := List.countP_congr fun b _ => by cases b <;> rfl
      have h' : v.length - v.count false = v.count true := by
        have := v.count_true_add_count_false
        lia
      rw [hmSortWord_append_false, hs, List.findIdxs_append, List.findIdxs_singleton]
      simp [List.zipIdx_append, h, h']
    · rw [hmSortWord_append_true, hs, List.findIdxs_append, List.findIdxs_singleton]
      simp

/-- The word of `B_w` is that of `A_w` read backwards. -/
theorem hmUnsortWord_eq (w : List Bool) : hmUnsortWord w = (hmSortWord w).reverse := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    have h : Garside.shiftWord 1 (hmUnsortWord w) =
        (Garside.shiftWord 1 (hmSortWord w)).reverse := by
      rw [ih]
      exact List.map_reverse
    cases b
    · rw [hmUnsortWord_append_false, hmSortWord_append_false, List.reverse_append, reverse_ascWord,
        h]
    · rw [hmUnsortWord_append_true, hmSortWord_append_true, h]

/-- Straight strands in front of a braid word, turned over, are strands behind it. -/
theorem turnOver_shiftWord {m n k : ℕ} (h : k + m ≤ n) (w : Published3.Braid.Word m) :
    turnOver (Published3.shiftWord k h w) = Garside.shiftWord (n - (k + m)) (turnOver w) := by
  rw [turnOver, Published3.shiftWord, turnOver, Garside.shiftWord, List.map_map, List.map_map]
  refine List.map_congr_left fun a _ => Prod.ext ?_ rfl
  have := a.1.2
  simp
  lia

variable {G : Type*} [Group G] {s : ℕ → G} {M : ℕ}

/-- A sequence of ones does not shuffle. -/
theorem hmSortWord_replicate_true (n : ℕ) : hmSortWord (List.replicate n true) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ', hmSortWord_append_true, ih, shiftWord_nil]

/-- The shuffle braid of `n` ones and `m` zeros is the crossing of two cables. -/
theorem evalWord_hmSortWord_replicate (hs : ArtinFamily s M) (n m : ℕ) {a : ℕ}
    (hM : a + n + m ≤ M + 1) :
    evalWord s (Garside.shiftWord a
      (hmSortWord (List.replicate n true ++ List.replicate m false))) =
        evalWord s (blockCrossingWord a n m) := by
  induction m generalizing a with
  | zero => simp [hmSortWord_replicate_true]
  | succ m ih =>
    have h : Garside.shiftWord a (ascWord 0 n) = ascWord a n := by
      refine List.ext_getElem (by simp [Garside.shiftWord, ascWord]) fun s h1 h2 => ?_
      simp [Garside.shiftWord, ascWord, add_comm]
    have h' : ∀ u, Garside.shiftWord a (Garside.shiftWord 1 u) = Garside.shiftWord (a + 1) u :=
      fun u => by simp [Garside.shiftWord, add_assoc, add_comm 1]
    have h1 : (List.replicate n true ++ List.replicate m false).count true = n := by
      simp [List.count_replicate]
    rw [List.replicate_succ', ← List.append_assoc, hmSortWord_append_false,
      hs.evalWord_blockCrossingWord_succ_right' (by lia), ← ih (by lia), shiftWord_append, h', h1,
      h, evalWord_append, evalWord_ascWord]

/-- **The braids of a pair of sequences agree**: turned over, the official braid is conjugate to the
word of the proof by the braid `A_v`. -/
theorem evalWord_hmWord (hs : ArtinFamily s M) {v w : List Bool} (h : v.count true = w.count true)
    (hM : w.count false + v.length ≤ M + 1) :
    evalWord s (turnOver (shufflePairWord v w h)) * evalWord s (hmSortWord v) =
      evalWord s (hmSortWord v) * evalWord s (hmWord v w) := by
  have hv := v.count_true_add_count_false
  have hw := w.count_true_add_count_false
  have h1 : turnOver (shufflePairWord v w h) = hmSortWord v ++ Garside.shiftWord (v.count true)
      (hmSortWord (List.replicate (w.count false) true ++ List.replicate (v.count false) false)) ++
        hmUnsortWord w := by
    have h0 : ∀ u, Garside.shiftWord 0 u = u := fun u => by simp [Garside.shiftWord]
    have hr : turnOver (shuffleWord w).reverse = hmUnsortWord w := by
      rw [hmUnsortWord_eq, hmSortWord_eq]
      exact List.map_reverse
    rw [shufflePairWord, turnOver, List.map_append, List.map_append]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
    · refine (turnOver_shiftWord _ _).trans ?_
      rw [Nat.sub_self, h0, hmSortWord_eq]
    · refine (turnOver_shiftWord _ _).trans ?_
      rw [hmSortWord_eq]
      congr 1
      simp
      lia
    · refine (turnOver_shiftWord _ _).trans ?_
      rw [hr, count_false_add_length h, Nat.sub_self, h0]
  rw [h1, hmWord, evalWord_append, evalWord_append, evalWord_append, evalWord_append,
    evalWord_hmSortWord_replicate hs _ _ (by lia)]
  simp only [mul_assoc]

end Published3.Links.ShuffleWords
