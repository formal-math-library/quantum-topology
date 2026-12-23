/-
The standard vectors of a basis with one gappy vector.
-/
import Canon.Lemmas.Greene.Gappy.Shapes
import Canon.Lemmas.Greene.VertexBasis.Standard

/-!
# The vectors of a standard basis with one gappy vector

The standard vectors of a basis with one gappy and no tight vector, as combinations of segments.

## Main statements

* `Greene.Gappy.HasOneGap.stdVec_eq`, `stdVec_gap`: the vectors.
* `Greene.Gappy.HasOneGap.stdVec_tail`: what follows the gappy vector.
* `Greene.Gappy.HasOneGap.shortTail_mem`, `stdVec_mem_of_shortTail`: what follows it spans the
  vectors of those indices.
-/

namespace Greene.Gappy

open Finset Matrix

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ} {g k j : ℕ}

/-- A vector other than the gappy one. -/
theorem HasOneGap.stdVec_eq (hG : HasOneGap (supports σ) low g k j n)
    (hnt : ∀ i : Idx n, ¬ IsTightAt σ i) {i : ℕ} (h1 : 1 ≤ i) (hin : i ≤ n) (hig : i ≠ g) :
    stdVec σ i = seg (low i) i - unit i :=
  stdVec_eq_of_supports hin (hnt (idx i ⟨h1, hin⟩)) (hG.2.2.2.2.2 i h1 hin hig).2

/-- The gappy vector. -/
theorem HasOneGap.stdVec_gap (hG : HasOneGap (supports σ) low g k j n)
    (hnt : ∀ i : Idx n, ¬ IsTightAt σ i) :
    stdVec σ g = unit k + seg j g - unit g :=
  stdVec_eq_of_supports_insert hG.1
    (Or.inl (lt_trans (Nat.lt_succ_self k) hG.2.2.1))
    (hnt (idx g ⟨(Nat.zero_le j).trans_lt hG.2.2.2.1, hG.1⟩)) hG.2.2.2.2.1

/-- A vector of norm two other than the gappy one. -/
theorem HasOneGap.stdVec_eq_stepVec (hG : HasOneGap (supports σ) low g k j n)
    (hnt : ∀ i : Idx n, ¬ IsTightAt σ i) {i : ℕ} (h1 : 1 ≤ i) (hin : i ≤ n) (hig : i ≠ g)
    (hs : low i + 1 = i) : stdVec σ i = stepVec i := by
  rw [hG.stdVec_eq hnt h1 hin hig, stepVec, show low i = i - 1 by omega]
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel, seg_self_succ]

/-- The vectors after the gappy one under `HasShortTail`. -/
theorem HasOneGap.stdVec_tail (hG : HasOneGap (supports σ) low g k j n)
    (hnt : ∀ i : Idx n, ¬ IsTightAt σ i) (hT : HasShortTail low g n) {i : ℕ} (hgi : g < i)
    (hin : i ≤ n) :
    stdVec σ i = if i = g + 1 then seg (g - 1) (g + 1) - unit (g + 1) else stepVec i := by
  rcases hT with rfl | ⟨-, hl, hs⟩
  · omega
  split_ifs with hi
  · subst hi
    rw [hG.stdVec_eq hnt (by omega) hin (by omega), show low (g + 1) = g - 1 by omega]
  · exact hG.stdVec_eq_stepVec hnt (by omega) hin (by omega) (hs i (by omega) (by omega))

/-- The vectors of the `c` indices after `g` under `HasShortTail`. -/
def shortTail (g c : ℕ) : List (Fin (n + 1) → ℤ) :=
  tailList (seg (g - 1) (g + 1) - unit (g + 1)) (g + 1) c

/-- A short tail is a chain. -/
theorem isChainList_shortTail {g c : ℕ} (h : g + c ≤ n) :
    IsChainList (shortTail g c : List (Fin (n + 1) → ℤ)) := by
  refine isChainList_tailList (by omega) fun i h1 h2 => ?_
  simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
    (try split_ifs) <;> first | omega | contradiction

/-- The decoration of a short tail. -/
theorem decoration_shortTail {g c : ℕ} (hg : 2 ≤ g) (h : g + c ≤ n) :
    decoration (shortTail g c : List (Fin (n + 1) → ℤ)) =
      (tailTwos 3 c).map fun y => (y, (0 : ℤ)) :=
  decoration_tailList (by omega) (by omega)
    (fun hc => by
      simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction)
    (fun hc => by
      simp (disch := omega) only [segment_rules, if_true, if_false, ↓reduceIte] <;>
        (try split_ifs) <;> first | omega | contradiction)

/-- The tail from an index `m` above `g`, if only vectors of norm two follow it. -/
theorem HasOneGap.tailList_mem (hG : HasOneGap (supports σ) low g k j n)
    (hnt : ∀ i : Idx n, ¬ IsTightAt σ i) {m c : ℕ} (hgm : g < m)
    (hs : SmallBetween low (m + 1) (n + 1)) (hmc : m + c = n + 1)
    {S : Submodule ℤ (Fin (n + 1) → ℤ)} (hS : ∀ i, 1 ≤ i → i ≤ n → stdVec σ i ∈ S) :
    ∀ y ∈ tailList (stdVec σ m) m c, y ∈ S := by
  rw [forall_mem_tailList]
  refine ⟨fun hc => hS m (by omega) (by omega), fun i h1 h2 => ?_⟩
  have := hS i (by omega) (by omega)
  rwa [hG.stdVec_eq_stepVec hnt (by omega) (by omega) (by omega)
    (hs i (by omega) (by omega))] at this

/-- That tail spans the vectors from `m` on. -/
theorem HasOneGap.stdVec_mem_of_tailList (hG : HasOneGap (supports σ) low g k j n)
    (hnt : ∀ i : Idx n, ¬ IsTightAt σ i) {m c : ℕ} (hgm : g < m)
    (hs : SmallBetween low (m + 1) (n + 1)) (hmc : m + c = n + 1)
    {S : Submodule ℤ (Fin (n + 1) → ℤ)} (hS : ∀ y ∈ tailList (stdVec σ m) m c, y ∈ S) {i : ℕ}
    (hmi : m ≤ i) (hin : i ≤ n) : stdVec σ i ∈ S := by
  rw [forall_mem_tailList] at hS
  rcases hmi.eq_or_lt with rfl | h
  · exact hS.1 (by omega)
  · rw [hG.stdVec_eq_stepVec hnt (by omega) hin (by omega) (hs i (by omega) (by omega))]
    exact hS.2 i h (by omega)

/-- A short tail consists of standard vectors. -/
theorem HasOneGap.shortTail_mem (hG : HasOneGap (supports σ) low g k j n)
    (hnt : ∀ i : Idx n, ¬ IsTightAt σ i) (hT : HasShortTail low g n) {c : ℕ} (hc : g + c = n)
    {S : Submodule ℤ (Fin (n + 1) → ℤ)} (hS : ∀ i, 1 ≤ i → i ≤ n → stdVec σ i ∈ S) :
    ∀ y ∈ (shortTail g c : List (Fin (n + 1) → ℤ)), y ∈ S := by
  rcases hT with h | ⟨h, hl, hs⟩
  · obtain rfl : c = 0 := by omega
    simp [shortTail, tailList]
  · have h1 := hG.stdVec_tail hnt (Or.inr ⟨h, hl, hs⟩) (Nat.lt_succ_self g) h
    rw [if_pos rfl] at h1
    rw [shortTail, ← h1]
    exact hG.tailList_mem hnt (Nat.lt_succ_self g) hs (by omega) hS

/-- A short tail spans the vectors after the gappy one. -/
theorem HasOneGap.stdVec_mem_of_shortTail (hG : HasOneGap (supports σ) low g k j n)
    (hnt : ∀ i : Idx n, ¬ IsTightAt σ i) (hT : HasShortTail low g n) {c : ℕ} (hc : g + c = n)
    {S : Submodule ℤ (Fin (n + 1) → ℤ)}
    (hS : ∀ y ∈ (shortTail g c : List (Fin (n + 1) → ℤ)), y ∈ S) {i : ℕ} (hgi : g < i)
    (hin : i ≤ n) : stdVec σ i ∈ S := by
  rcases hT with h | ⟨h, hl, hs⟩
  · omega
  · have h1 := hG.stdVec_tail hnt (Or.inr ⟨h, hl, hs⟩) (Nat.lt_succ_self g) h
    rw [if_pos rfl] at h1
    rw [shortTail, ← h1] at hS
    exact hG.stdVec_mem_of_tailList hnt (Nat.lt_succ_self g) hs (by omega) hS hgi hin

end Greene.Gappy
