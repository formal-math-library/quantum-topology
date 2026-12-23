import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Basic

/-!
# Permutations that run through their cycles downwards

The permutation of a canonical factor of a braid sends each strand to the next smaller strand of
its cycle, and the least strand of a cycle to the greatest one. Such a permutation is determined by
its cycles, and an algorithm finds the cycles and the permutation from one another in one passage
through the strands.

## Main definitions

* `FurtherTheorems.BandWordProblem.IsDescending π`: the permutation `π` is of this kind.
* `FurtherTheorems.BandWordProblem.IsBuilt τ key i T N`: the cycles of `τ` have been built up from the
  elements before `i`.

## Main results

* `FurtherTheorems.BandWordProblem.IsDescending.exists_label`: the least strand of the cycle of
  each strand, and how it is found.
* `FurtherTheorems.BandWordProblem.IsDescending.inv_apply_eq_of_next`,
  `FurtherTheorems.BandWordProblem.IsDescending.inv_apply_eq_of_max`: the values of the inverse
  permutation.
* `FurtherTheorems.BandWordProblem.IsBuilt.step_new`, `FurtherTheorems.BandWordProblem.IsBuilt.step_old`,
  `FurtherTheorems.BandWordProblem.IsBuilt.inv_apply`: one more element is taken into account, and when
  all have been, the inverse permutation is known.
-/

namespace FurtherTheorems.BandWordProblem

variable {n : ℕ}

/-- The permutation `π` runs through each of its cycles downwards: it sends `i` to the next smaller
element of the cycle of `i`, if there is a smaller one, and else to the greatest element. -/
def IsDescending (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, (π i < i → ∀ k, π.SameCycle i k → k < i → k ≤ π i) ∧
    (i ≤ π i → ∀ k, π.SameCycle i k → i ≤ k ∧ k ≤ π i)

namespace IsDescending

variable {π : Equiv.Perm (Fin n)}

/-- The least element of the cycle of `i` is that of the cycle of `π i`, if `π i < i`, and `i`
otherwise; two elements lie on one cycle exactly when these least elements agree. -/
theorem exists_label (h : IsDescending π) :
    ∃ lab : Fin n → Fin n, (∀ i, lab i = if π i < i then lab (π i) else i) ∧
      ∀ x y, lab x = lab y ↔ π.SameCycle x y := by
  classical
  have hne : ∀ i, (Finset.univ.filter fun k => π.SameCycle i k).Nonempty := fun i =>
    ⟨i, by simp [Equiv.Perm.SameCycle.refl]⟩
  refine ⟨fun i => (Finset.univ.filter fun k => π.SameCycle i k).min' (hne i), fun i => ?_,
    fun x y => ⟨fun hxy => ?_, fun hxy => ?_⟩⟩
  · have hcyc : ∀ k, π.SameCycle (π i) k ↔ π.SameCycle i k := fun k =>
      Equiv.Perm.sameCycle_apply_left
    split_ifs with hi
    · simp only [hcyc]
    · refine le_antisymm (Finset.min'_le _ _ (by simp [Equiv.Perm.SameCycle.refl]))
        (Finset.le_min' _ _ _ fun k hk => ?_)
      exact ((h i).2 (not_lt.1 hi) k (by simpa using hk)).1
  · have h1 := Finset.min'_mem _ (hne x)
    have h2 := Finset.min'_mem _ (hne y)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    simp only at hxy
    rw [hxy] at h1
    exact h1.trans h2.symm
  · have hcyc : ∀ k, π.SameCycle x k ↔ π.SameCycle y k := fun k =>
      ⟨fun hk => hxy.symm.trans hk, fun hk => hxy.trans hk⟩
    simp only [hcyc]

/-- The inverse of `π` sends `j` to the next greater element of its cycle. -/
theorem inv_apply_eq_of_next (h : IsDescending π) {j k : Fin n} (hjk : π.SameCycle j k)
    (hlt : j < k) (hnext : ∀ k', π.SameCycle j k' → j < k' → k ≤ k') : π⁻¹ j = k := by
  rw [Equiv.Perm.inv_eq_iff_eq]
  have hk : π k < k := by
    by_contra hk
    exact absurd ((h k).2 (not_lt.1 hk) j hjk.symm).1 (not_le.2 hlt)
  have h1 := (h k).1 hk j hjk.symm hlt
  by_contra hne
  have h2 := hnext (π k) (Equiv.Perm.sameCycle_apply_right.2 hjk) (lt_of_le_of_ne h1 hne)
  exact absurd h2 (not_le.2 hk)

/-- The inverse of `π` sends the greatest element of a cycle to the least one. -/
theorem inv_apply_eq_of_max (h : IsDescending π) {j k : Fin n} (hjk : π.SameCycle j k)
    (hmax : ∀ k', π.SameCycle j k' → k' ≤ j) (hmin : ∀ k', π.SameCycle j k' → k ≤ k') :
    π⁻¹ j = k := by
  rw [Equiv.Perm.inv_eq_iff_eq]
  have h1 := hmin (π k) (Equiv.Perm.sameCycle_apply_right.2 hjk)
  exact le_antisymm ((h k).2 h1 j hjk.symm).2 (hmax _ (Equiv.Perm.sameCycle_apply_right.2 hjk))

end IsDescending

/-! ### Cycles built up strand by strand -/

/-- The cycles of `τ` are built up from the strands before `i`: for each of these strands, the
function `T` of the keys gives the last strand of its cycle, and `N` the next strand of its cycle,
where the first strand follows the last one. -/
structure IsBuilt (τ : Equiv.Perm (Fin n)) (key : Fin n → ℕ) (i : ℕ) (T N : ℕ → ℤ) : Prop where
  /-- The last strands. -/
  last : ∀ j : Fin n, (j : ℕ) < i → ∃ k : Fin n, (k : ℕ) < i ∧ τ.SameCycle j k ∧
    T (key j) = ((k : ℕ) : ℤ) ∧ ∀ k' : Fin n, (k' : ℕ) < i → τ.SameCycle j k' → k' ≤ k
  /-- The next strands. -/
  next : ∀ j : Fin n, (j : ℕ) < i → ∃ k : Fin n, (k : ℕ) < i ∧ τ.SameCycle j k ∧
    N j = ((k : ℕ) : ℤ) ∧ ((j < k ∧ ∀ k', τ.SameCycle j k' → j < k' → k ≤ k') ∨
      (∀ k' : Fin n, (k' : ℕ) < i → τ.SameCycle j k' → k' ≤ j) ∧ ∀ k', τ.SameCycle j k' → k ≤ k')

/-- A further strand `i` is the first of its cycle. -/
theorem IsBuilt.step_new {τ : Equiv.Perm (Fin n)} {key : Fin n → ℕ} {i : Fin n} {T N T' N' : ℕ → ℤ}
    (hkey : ∀ x y, key x = key y ↔ τ.SameCycle x y) (h : IsBuilt τ key i T N)
    (hnew : ∀ m : Fin n, m < i → τ.SameCycle m i → T (key i) ≠ ((m : ℕ) : ℤ))
    (hT : ∀ x, T' x = if x = key i then ((i : ℕ) : ℤ) else T x)
    (hN : ∀ x, N' x = if x = i then ((i : ℕ) : ℤ) else N x) : IsBuilt τ key (i + 1) T' N' := by
  have hno : ∀ j : Fin n, (j : ℕ) < i → ¬ τ.SameCycle j i := by
    intro j hj hji
    obtain ⟨k, hk, hjk, hTk, -⟩ := h.last j hj
    rw [(hkey j i).2 hji] at hTk
    exact hnew k hk (hjk.symm.trans hji) hTk
  have hno' : ∀ j : Fin n, (j : ℕ) < i + 1 → τ.SameCycle i j → j = i := by
    intro j hj hij
    by_contra hne
    have : (j : ℕ) ≠ i := fun e => hne (Fin.ext e)
    exact hno j (by omega) hij.symm
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · by_cases hji : j = i
    · subst hji
      refine ⟨j, hj, Equiv.Perm.SameCycle.refl _ _, by simp [hT], fun k' hk' hs => ?_⟩
      rw [hno' k' hk' hs]
    · have hji' : (j : ℕ) ≠ i := fun e => hji (Fin.ext e)
      have hj' : (j : ℕ) < i := by omega
      obtain ⟨k, hk, hjk, hTk, hmax⟩ := h.last j hj'
      refine ⟨k, by omega, hjk, ?_, fun k' hk' hs => ?_⟩
      · rw [hT, if_neg (fun e => hno j hj' ((hkey j i).1 e)), hTk]
      · have : (k' : ℕ) ≠ i := fun e => hno j hj' (by rwa [← show k' = i from Fin.ext e])
        exact hmax k' (by omega) hs
  · by_cases hji : j = i
    · subst hji
      refine ⟨j, hj, Equiv.Perm.SameCycle.refl _ _, by simp [hN], Or.inr
        ⟨fun k' hk' hs => (hno' k' hk' hs).le, fun k' hs => ?_⟩⟩
      by_contra hlt
      exact hno k' (not_le.1 hlt) hs.symm
    · have hji' : (j : ℕ) ≠ i := fun e => hji (Fin.ext e)
      have hj' : (j : ℕ) < i := by omega
      obtain ⟨k, hk, hjk, hNk, hor⟩ := h.next j hj'
      refine ⟨k, by omega, hjk, by rw [hN, if_neg hji', hNk], hor.imp id fun ⟨h1, h2⟩ =>
        ⟨fun k' hk' hs => ?_, h2⟩⟩
      have : (k' : ℕ) ≠ i := fun e => hno j hj' (by rwa [← show k' = i from Fin.ext e])
      exact h1 k' (by omega) hs

/-- A further strand `i` is inserted behind the last strand of its cycle before it. -/
theorem IsBuilt.step_old {τ : Equiv.Perm (Fin n)} {key : Fin n → ℕ} {i m : Fin n}
    {T N T' N' : ℕ → ℤ} (hkey : ∀ x y, key x = key y ↔ τ.SameCycle x y)
    (h : IsBuilt τ key i T N) (hmi : m < i) (hs : τ.SameCycle m i)
    (hTm : T (key i) = ((m : ℕ) : ℤ))
    (hT : ∀ x, T' x = if x = key i then ((i : ℕ) : ℤ) else T x)
    (hN : ∀ x, N' x = if x = i then N m else if x = m then ((i : ℕ) : ℤ) else N x) :
    IsBuilt τ key (i + 1) T' N' := by
  have hmi' : (m : ℕ) < i := hmi
  -- `m` is the last strand of the cycle before `i`
  have hlast : ∀ k' : Fin n, k' < i → τ.SameCycle i k' → k' ≤ m := by
    intro k' hk' hik'
    obtain ⟨k, hk, hmk, hTk, hmax⟩ := h.last m hmi
    rw [(hkey m i).2 hs, hTm] at hTk
    have : m = k := Fin.ext (by exact_mod_cast hTk)
    subst this
    exact hmax k' hk' (hs.trans hik')
  have hsplit : ∀ k' : Fin n, (k' : ℕ) < i + 1 → k' = i ∨ k' < i := fun k' hk' => by
    by_cases e : k' = i
    · exact Or.inl e
    · have : (k' : ℕ) ≠ i := fun e' => e (Fin.ext e')
      exact Or.inr (by change (k' : ℕ) < i; omega)
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · by_cases hji : τ.SameCycle j i
    · refine ⟨i, by omega, hji, by rw [hT, if_pos ((hkey j i).2 hji)], fun k' hk' _ => ?_⟩
      change (k' : ℕ) ≤ i
      omega
    · have hne : j ≠ i := fun e => hji (by rw [e])
      have hj' : j < i := (hsplit j hj).resolve_left hne
      obtain ⟨k, hk, hjk, hTk, hmax⟩ := h.last j hj'
      refine ⟨k, by omega, hjk, by rw [hT, if_neg (fun e => hji ((hkey j i).1 e)), hTk],
        fun k' hk' hs' => ?_⟩
      rcases hsplit k' hk' with rfl | hlt
      · exact absurd hs' hji
      · exact hmax k' hlt hs'
  · rcases hsplit j hj with rfl | hj'
    · obtain ⟨k, hk, hmk, hNk, hor⟩ := h.next m hmi
      refine ⟨k, by omega, hs.symm.trans hmk, by rw [hN, if_pos rfl, hNk], Or.inr
        ⟨fun k' hk' _ => ?_, ?_⟩⟩
      · change (k' : ℕ) ≤ j
        omega
      · rcases hor with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact absurd (hlast k hk (hs.symm.trans hmk)) (not_le.2 h1)
        · exact fun k' hs' => h2 k' (hs.trans hs')
    · have hji' : (j : ℕ) ≠ i := (show (j : ℕ) < i from hj').ne
      by_cases hjm : j = m
      · subst hjm
        refine ⟨i, by omega, hs, by rw [hN, if_neg hji', if_pos rfl], Or.inl ⟨hj', fun k' hs' hlt =>
          ?_⟩⟩
        by_contra hlt'
        exact absurd (hlast k' (not_le.1 hlt') (hs.symm.trans hs')) (not_le.2 hlt)
      · have hjm' : (j : ℕ) ≠ m := fun e => hjm (Fin.ext e)
        obtain ⟨k, hk, hjk, hNk, hor⟩ := h.next j hj'
        refine ⟨k, by omega, hjk, by rw [hN, if_neg hji', if_neg hjm', hNk], hor.imp id
          fun ⟨h1, h2⟩ => ⟨fun k' hk' hs' => ?_, h2⟩⟩
        rcases hsplit k' hk' with rfl | hlt
        · have h3 := h1 m hmi' (hs'.trans hs.symm)
          exact absurd (le_antisymm (hlast j hj' hs'.symm) h3) hjm
        · exact h1 k' hlt hs'

/-- When all strands have been taken, the next strands are given by the inverse permutation. -/
theorem IsBuilt.inv_apply {τ : Equiv.Perm (Fin n)} (hτ : IsDescending τ) {key : Fin n → ℕ}
    {T N : ℕ → ℤ} (h : IsBuilt τ key n T N) (j : Fin n) : N j = (((τ⁻¹ j : Fin n) : ℕ) : ℤ) := by
  obtain ⟨k, -, hjk, hNk, hor⟩ := h.next j j.isLt
  rw [hNk]
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hτ.inv_apply_eq_of_next hjk h1 h2]
  · rw [hτ.inv_apply_eq_of_max hjk (fun k' hs => h1 k' k'.isLt hs) h2]

end FurtherTheorems.BandWordProblem
