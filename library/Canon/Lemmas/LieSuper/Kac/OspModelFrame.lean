/-
The hyperbolic frames of the matrix model of the orthosymplectic Lie superalgebras.
-/
import Canon.Lemmas.LieSuper.Kac.OspFrame
import Canon.Lemmas.LieSuper.Kac.OspSpanning

/-!
# The hyperbolic frames of the matrix model of `osp(M|2n)`

The form of the matrix model of `osp(M|2n)` is the sum of squares on the `M` even basis vectors
and the standard symplectic form on the `2n` odd basis vectors.  Over a field with an element
`I`, `I * I = -1`, in which `2 ≠ 0`, the vectors

* `e_(inr (inl l))`, `e_(inr (inr l))` for `l < n` (odd), and
* `e_(2j) + I e_(2j+1)`, `(e_(2j) - I e_(2j+1)) / 2` for `2j + 1 < M` (even)

form hyperbolic pairs; for `M = 2m + 1` the basis vector `e_(2m)` is left over.

## Main definitions

* `LieSuper.ospFrame I M m n hI hm`: the hyperbolic frame of rank `n + m` with the odd pairs
  first (the order of the distinguished simple roots of `osp(2m+1|2n)` and `osp(2m|2n)`).
* `LieSuper.ospFrameEvenFirst I M m n hI hm`: the frame with the even pairs first (the order for
  `osp(2|2n)`).
* `LieSuper.ospLast M m n`: the even basis vector `e_(2m)`.

## Main statements

* `LieSuper.ospSubmodule_le_of_ospFrame`, `LieSuper.ospSubmodule_le_of_ospFrameEvenFirst`,
  `LieSuper.ospSubmodule_le_of_ospFrame_unit`: a subspace that contains the rank two operators
  of the vectors of the frame (and of `e_(2m)` when `M = 2m + 1`) contains the matrix model of
  `osp(M|2n)`.
-/

open Matrix

namespace LieSuper

open LieSuperalgebraB

variable {K : Type*} [Field K]

section Entries

variable (K) (M n : ℕ)

/-- The form of `osp(M|2n)` on two even basis vectors. -/
theorem ospForm_inl_inl (a b : Fin M) :
    ospForm K M n (Sum.inl a) (Sum.inl b) = if a = b then 1 else 0 := by
  simp [ospForm, Matrix.one_apply]

/-- The form of `osp(M|2n)` on two odd basis vectors of the first half. -/
theorem ospForm_inr_inl_inr_inl (a b : Fin n) :
    ospForm K M n (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl b)) = 0 := rfl

/-- The form of `osp(M|2n)` on two odd basis vectors of the second half. -/
theorem ospForm_inr_inr_inr_inr (a b : Fin n) :
    ospForm K M n (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inr b)) = 0 := rfl

/-- The form of `osp(M|2n)` on an odd basis vector of the second half and one of the first
half. -/
theorem ospForm_inr_inr_inr_inl (a b : Fin n) :
    ospForm K M n (Sum.inr (Sum.inr a)) (Sum.inr (Sum.inl b)) = if a = b then 1 else 0 := by
  simp [ospForm, Matrix.J, Matrix.one_apply]

end Entries

section Vectors

variable (I : K) (M n : ℕ)

/-- The odd basis vector `e_(inr (inl l))`, zero out of range. -/
def oddP (l : ℕ) : Fin M ⊕ (Fin n ⊕ Fin n) → K :=
  if h : l < n then Pi.single (Sum.inr (Sum.inl ⟨l, h⟩)) 1 else 0

/-- The odd basis vector `e_(inr (inr l))`, zero out of range. -/
def oddQ (l : ℕ) : Fin M ⊕ (Fin n ⊕ Fin n) → K :=
  if h : l < n then Pi.single (Sum.inr (Sum.inr ⟨l, h⟩)) 1 else 0

/-- The isotropic even vector `e_(2j) + I e_(2j+1)`, zero out of range. -/
def evenP (j : ℕ) : Fin M ⊕ (Fin n ⊕ Fin n) → K :=
  if h : 2 * j + 1 < M then
    Pi.single (Sum.inl ⟨2 * j, by omega⟩) 1 + I • Pi.single (Sum.inl ⟨2 * j + 1, h⟩) 1
  else 0

/-- The isotropic even vector `(e_(2j) - I e_(2j+1)) / 2`, zero out of range. -/
def evenQ (j : ℕ) : Fin M ⊕ (Fin n ⊕ Fin n) → K :=
  if h : 2 * j + 1 < M then
    (2 : K)⁻¹ • (Pi.single (Sum.inl ⟨2 * j, by omega⟩) 1 -
      I • Pi.single (Sum.inl ⟨2 * j + 1, h⟩) 1)
  else 0

variable {M n}

/-- The odd basis vectors of the first half are mutually orthogonal. -/
theorem formPair_oddP_oddP (i j : ℕ) :
    formPair (ospForm K M n) (oddP M n i) (oddP M n j) = 0 := by
  unfold oddP
  split_ifs <;> simp [formPair_single_single, ospForm_inr_inl_inr_inl]

/-- The odd basis vectors of the second half are mutually orthogonal. -/
theorem formPair_oddQ_oddQ (i j : ℕ) :
    formPair (ospForm K M n) (oddQ M n i) (oddQ M n j) = 0 := by
  unfold oddQ
  split_ifs <;> simp [formPair_single_single, ospForm_inr_inr_inr_inr]

/-- The odd basis vectors of the two halves are paired. -/
theorem formPair_oddQ_oddP (i j : ℕ) :
    formPair (ospForm K M n) (oddQ M n i) (oddP M n j) = if i = j ∧ i < n then 1 else 0 := by
  unfold oddP oddQ
  split_ifs <;> simp_all [formPair_single_single, ospForm_inr_inr_inr_inl] <;> omega

/-- The form of `osp(M|2n)` on two even basis vectors, as a pairing. -/
theorem formPair_single_inl (a b : Fin M) :
    formPair (ospForm K M n) (Pi.single (Sum.inl a) 1) (Pi.single (Sum.inl b) 1) =
      if a = b then 1 else 0 := by
  rw [formPair_single_single, ospForm_inl_inl]

/-- The vectors `oddP` are odd. -/
theorem oddP_mem (l : ℕ) :
    oddP M n l ∈ homVec (K := K) (blockParity (Fin M) (Fin n ⊕ Fin n)) 1 := by
  unfold oddP
  split_ifs
  · exact single_mem_homVec (K := K) (ε := blockParity (Fin M) (Fin n ⊕ Fin n)) (Sum.inr _) _
  · exact Submodule.zero_mem (homVec (K := K) (blockParity (Fin M) (Fin n ⊕ Fin n)) 1)

/-- The vectors `oddQ` are odd. -/
theorem oddQ_mem (l : ℕ) :
    oddQ M n l ∈ homVec (K := K) (blockParity (Fin M) (Fin n ⊕ Fin n)) 1 := by
  unfold oddQ
  split_ifs
  · exact single_mem_homVec (K := K) (ε := blockParity (Fin M) (Fin n ⊕ Fin n)) (Sum.inr _) _
  · exact Submodule.zero_mem (homVec (K := K) (blockParity (Fin M) (Fin n ⊕ Fin n)) 1)

/-- The vectors `evenP` are even. -/
theorem evenP_mem (j : ℕ) :
    evenP I M n j ∈ homVec (K := K) (blockParity (Fin M) (Fin n ⊕ Fin n)) 0 := by
  unfold evenP
  split_ifs
  · exact Submodule.add_mem _
      (single_mem_homVec (ε := blockParity (Fin M) (Fin n ⊕ Fin n)) (Sum.inl _) _)
      (Submodule.smul_mem _ _
        (single_mem_homVec (ε := blockParity (Fin M) (Fin n ⊕ Fin n)) (Sum.inl _) _))
  · exact Submodule.zero_mem (homVec (K := K) (blockParity (Fin M) (Fin n ⊕ Fin n)) 0)

/-- The vectors `evenQ` are even. -/
theorem evenQ_mem (j : ℕ) :
    evenQ I M n j ∈ homVec (K := K) (blockParity (Fin M) (Fin n ⊕ Fin n)) 0 := by
  unfold evenQ
  split_ifs
  · exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (single_mem_homVec (ε := blockParity (Fin M) (Fin n ⊕ Fin n)) (Sum.inl _) _)
      (Submodule.smul_mem _ _
        (single_mem_homVec (ε := blockParity (Fin M) (Fin n ⊕ Fin n)) (Sum.inl _) _)))
  · exact Submodule.zero_mem (homVec (K := K) (blockParity (Fin M) (Fin n ⊕ Fin n)) 0)

variable {I}

/-- The vectors `e_(2j) + I e_(2j+1)` are isotropic and mutually orthogonal. -/
theorem formPair_evenP_evenP (hI : I * I = -1) (i j : ℕ) :
    formPair (ospForm K M n) (evenP I M n i) (evenP I M n j) = 0 := by
  by_cases h1 : 2 * i + 1 < M
  · by_cases h2 : 2 * j + 1 < M
    · rw [evenP, evenP, dif_pos h1, dif_pos h2]
      simp only [formPair_add_left, formPair_add_right, formPair_smul_left,
        formPair_smul_right, formPair_single_inl, Fin.mk.injEq]
      by_cases hij : i = j
      · subst hij
        have e2 : ¬ 2 * i = 2 * i + 1 := by omega
        have e3 : ¬ 2 * i + 1 = 2 * i := by omega
        simp only [e2, e3, if_true, if_false]
        linear_combination hI
      · have e1 : ¬ 2 * i = 2 * j := by omega
        have e2 : ¬ 2 * i = 2 * j + 1 := by omega
        have e3 : ¬ 2 * i + 1 = 2 * j := by omega
        have e4 : ¬ 2 * i + 1 = 2 * j + 1 := by omega
        simp only [e1, e2, e3, e4, if_false]
        ring
    · rw [evenP, evenP, dif_neg h2, formPair_zero_right]
  · rw [evenP, dif_neg h1, formPair_zero_left]

/-- The vectors `(e_(2j) - I e_(2j+1)) / 2` are isotropic and mutually orthogonal. -/
theorem formPair_evenQ_evenQ (hI : I * I = -1) (i j : ℕ) :
    formPair (ospForm K M n) (evenQ I M n i) (evenQ I M n j) = 0 := by
  by_cases h1 : 2 * i + 1 < M
  · by_cases h2 : 2 * j + 1 < M
    · rw [evenQ, evenQ, dif_pos h1, dif_pos h2]
      simp only [formPair_sub_left, formPair_sub_right, formPair_smul_left,
        formPair_smul_right, formPair_single_inl, Fin.mk.injEq]
      by_cases hij : i = j
      · subst hij
        have e2 : ¬ 2 * i = 2 * i + 1 := by omega
        have e3 : ¬ 2 * i + 1 = 2 * i := by omega
        simp only [e2, e3, if_true, if_false]
        linear_combination (2 : K)⁻¹ * (2 : K)⁻¹ * hI
      · have e1 : ¬ 2 * i = 2 * j := by omega
        have e2 : ¬ 2 * i = 2 * j + 1 := by omega
        have e3 : ¬ 2 * i + 1 = 2 * j := by omega
        have e4 : ¬ 2 * i + 1 = 2 * j + 1 := by omega
        simp only [e1, e2, e3, e4, if_false]
        ring
    · rw [evenQ, evenQ, dif_neg h2, formPair_zero_right]
  · rw [evenQ, dif_neg h1, formPair_zero_left]

/-- The vectors `(e_(2j) - I e_(2j+1)) / 2` and `e_(2j) + I e_(2j+1)` are paired. -/
theorem formPair_evenQ_evenP [NeZero (2 : K)] (hI : I * I = -1) (i j : ℕ) :
    formPair (ospForm K M n) (evenQ I M n i) (evenP I M n j) =
      if i = j ∧ 2 * i + 1 < M then 1 else 0 := by
  have h2' : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ two_ne_zero
  by_cases h1 : 2 * i + 1 < M
  · by_cases h2 : 2 * j + 1 < M
    · by_cases hij : i = j
      · subst hij
        rw [if_pos ⟨rfl, h1⟩, evenQ, evenP, dif_pos h1, dif_pos h1]
        simp only [formPair_sub_left, formPair_add_right, formPair_smul_left,
          formPair_smul_right, formPair_single_inl, Fin.mk.injEq]
        have e2 : ¬ 2 * i = 2 * i + 1 := by omega
        have e3 : ¬ 2 * i + 1 = 2 * i := by omega
        simp only [e2, e3, if_true, if_false]
        linear_combination (-(2 : K)⁻¹) * hI + h2'
      · rw [if_neg (fun h => hij h.1), evenQ, evenP, dif_pos h1, dif_pos h2]
        simp only [formPair_sub_left, formPair_add_right, formPair_smul_left,
          formPair_smul_right, formPair_single_inl, Fin.mk.injEq]
        have e1 : ¬ 2 * i = 2 * j := by omega
        have e2 : ¬ 2 * i = 2 * j + 1 := by omega
        have e3 : ¬ 2 * i + 1 = 2 * j := by omega
        have e4 : ¬ 2 * i + 1 = 2 * j + 1 := by omega
        simp only [e1, e2, e3, e4, if_false]
        ring
    · rw [evenP, dif_neg h2, formPair_zero_right, if_neg]
      rintro ⟨rfl, _⟩
      exact h2 h1
  · rw [evenQ, dif_neg h1, formPair_zero_left, if_neg (fun h => h1 h.2)]

end Vectors

section Last

variable (M m n : ℕ)

/-- The even basis vector `e_(2m)`, the one left over by the `m` hyperbolic pairs of even
vectors when `M = 2m + 1`; zero when `M ≤ 2m`. -/
def ospLast : Fin M ⊕ (Fin n ⊕ Fin n) → K :=
  if h : 2 * m < M then Pi.single (Sum.inl ⟨2 * m, h⟩) 1 else 0

variable {M m n}

/-- The last even basis vector is even. -/
theorem ospLast_mem :
    ospLast M m n ∈ homVec (K := K) (blockParity (Fin M) (Fin n ⊕ Fin n)) 0 := by
  unfold ospLast
  split_ifs
  · exact single_mem_homVec (K := K) (ε := blockParity (Fin M) (Fin n ⊕ Fin n)) (Sum.inl _) _
  · exact Submodule.zero_mem (homVec (K := K) (blockParity (Fin M) (Fin n ⊕ Fin n)) 0)

/-- The norm of the last even basis vector. -/
theorem formPair_ospLast_ospLast :
    formPair (ospForm K M n) (ospLast M m n) (ospLast M m n) = if 2 * m < M then 1 else 0 := by
  unfold ospLast
  split_ifs with h
  · rw [formPair_single_inl, if_pos rfl]
  · rw [formPair_zero_left]

/-- The last even basis vector is orthogonal to the vectors `e_(2j) + I e_(2j+1)`, `j < m`. -/
theorem formPair_ospLast_evenP (I : K) {j : ℕ} (hj : j < m) :
    formPair (ospForm K M n) (ospLast M m n) (evenP I M n j) = 0 := by
  unfold ospLast evenP
  split_ifs with h1 h2
  · have e1 : ¬ 2 * m = 2 * j := by omega
    have e2 : ¬ 2 * m = 2 * j + 1 := by omega
    simp only [formPair_add_right, formPair_smul_right, formPair_single_inl, Fin.mk.injEq, e1,
      e2, if_false]
    ring
  · rw [formPair_zero_right]
  · rw [formPair_zero_left]
  · rw [formPair_zero_left]

/-- The last even basis vector is orthogonal to the vectors `(e_(2j) - I e_(2j+1)) / 2`,
`j < m`. -/
theorem formPair_ospLast_evenQ (I : K) {j : ℕ} (hj : j < m) :
    formPair (ospForm K M n) (ospLast M m n) (evenQ I M n j) = 0 := by
  unfold ospLast evenQ
  split_ifs with h1 h2
  · have e1 : ¬ 2 * m = 2 * j := by omega
    have e2 : ¬ 2 * m = 2 * j + 1 := by omega
    simp only [formPair_sub_right, formPair_smul_right, formPair_single_inl, Fin.mk.injEq, e1,
      e2, if_false]
    ring
  · rw [formPair_zero_right]
  · rw [formPair_zero_left]
  · rw [formPair_zero_left]

end Last

section Frame

variable (I : K) (M m n : ℕ)

/-- The vectors `P l` of the frame with the odd vectors first. -/
def ospFrameP (l : ℕ) : Fin M ⊕ (Fin n ⊕ Fin n) → K :=
  if l < n then oddP M n l else if l < n + m then evenP I M n (l - n) else 0

/-- The vectors `Q l` of the frame with the odd vectors first. -/
def ospFrameQ (l : ℕ) : Fin M ⊕ (Fin n ⊕ Fin n) → K :=
  if l < n then oddQ M n l else if l < n + m then evenQ I M n (l - n) else 0

variable {I M m n}

/-- The vectors `P l` of the frame with the odd vectors first are homogeneous. -/
theorem ospFrameP_mem (l : ℕ) : ospFrameP I M m n l ∈
    homVec (K := K) (blockParity (Fin M) (Fin n ⊕ Fin n)) (if l < n then 1 else 0) := by
  unfold ospFrameP
  by_cases hl : l < n
  · rw [if_pos hl, if_pos hl]
    exact oddP_mem l
  · rw [if_neg hl, if_neg hl]
    by_cases hl' : l < n + m
    · rw [if_pos hl']
      exact evenP_mem I _
    · rw [if_neg hl']
      exact Submodule.zero_mem _

/-- The vectors `Q l` of the frame with the odd vectors first are homogeneous. -/
theorem ospFrameQ_mem (l : ℕ) : ospFrameQ I M m n l ∈
    homVec (K := K) (blockParity (Fin M) (Fin n ⊕ Fin n)) (if l < n then 1 else 0) := by
  unfold ospFrameQ
  by_cases hl : l < n
  · rw [if_pos hl, if_pos hl]
    exact oddQ_mem l
  · rw [if_neg hl, if_neg hl]
    by_cases hl' : l < n + m
    · rw [if_pos hl']
      exact evenQ_mem I _
    · rw [if_neg hl']
      exact Submodule.zero_mem _

/-- The vectors `P l` of the frame with the odd vectors first are mutually orthogonal. -/
theorem formPair_ospFrameP_ospFrameP (hI : I * I = -1) (i j : ℕ) :
    formPair (ospForm K M n) (ospFrameP I M m n i) (ospFrameP I M m n j) = 0 := by
  have hS := isSuperForm_ospForm K M n
  unfold ospFrameP
  by_cases hi : i < n
  · rw [if_pos hi]
    by_cases hj : j < n
    · rw [if_pos hj]
      exact formPair_oddP_oddP i j
    · rw [if_neg hj]
      by_cases hj' : j < n + m
      · rw [if_pos hj']
        exact hS.formPair_eq_zero (oddP_mem _) (evenP_mem I _) (by decide)
      · rw [if_neg hj']
        exact formPair_zero_right _
  · rw [if_neg hi]
    by_cases hi' : i < n + m
    · rw [if_pos hi']
      by_cases hj : j < n
      · rw [if_pos hj]
        exact hS.formPair_eq_zero (evenP_mem I _) (oddP_mem _) (by decide)
      · rw [if_neg hj]
        by_cases hj' : j < n + m
        · rw [if_pos hj']
          exact formPair_evenP_evenP hI _ _
        · rw [if_neg hj']
          exact formPair_zero_right _
    · rw [if_neg hi']
      exact formPair_zero_left _

/-- The vectors `Q l` of the frame with the odd vectors first are mutually orthogonal. -/
theorem formPair_ospFrameQ_ospFrameQ (hI : I * I = -1) (i j : ℕ) :
    formPair (ospForm K M n) (ospFrameQ I M m n i) (ospFrameQ I M m n j) = 0 := by
  have hS := isSuperForm_ospForm K M n
  unfold ospFrameQ
  by_cases hi : i < n
  · rw [if_pos hi]
    by_cases hj : j < n
    · rw [if_pos hj]
      exact formPair_oddQ_oddQ i j
    · rw [if_neg hj]
      by_cases hj' : j < n + m
      · rw [if_pos hj']
        exact hS.formPair_eq_zero (oddQ_mem _) (evenQ_mem I _) (by decide)
      · rw [if_neg hj']
        exact formPair_zero_right _
  · rw [if_neg hi]
    by_cases hi' : i < n + m
    · rw [if_pos hi']
      by_cases hj : j < n
      · rw [if_pos hj]
        exact hS.formPair_eq_zero (evenQ_mem I _) (oddQ_mem _) (by decide)
      · rw [if_neg hj]
        by_cases hj' : j < n + m
        · rw [if_pos hj']
          exact formPair_evenQ_evenQ hI _ _
        · rw [if_neg hj']
          exact formPair_zero_right _
    · rw [if_neg hi']
      exact formPair_zero_left _

/-- The vectors `Q i` and `P j` of the frame with the odd vectors first are paired. -/
theorem formPair_ospFrameQ_ospFrameP [NeZero (2 : K)] (hI : I * I = -1) (hm : 2 * m ≤ M)
    (i j : ℕ) :
    formPair (ospForm K M n) (ospFrameQ I M m n i) (ospFrameP I M m n j) =
      if i = j ∧ i < n + m then 1 else 0 := by
  have hS := isSuperForm_ospForm K M n
  unfold ospFrameQ ospFrameP
  by_cases hi : i < n
  · rw [if_pos hi]
    by_cases hj : j < n
    · rw [if_pos hj, formPair_oddQ_oddP]
      exact if_congr ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, hi⟩⟩ rfl rfl
    · rw [if_neg hj, if_neg (fun h : i = j ∧ i < n + m => by omega)]
      by_cases hj' : j < n + m
      · rw [if_pos hj']
        exact hS.formPair_eq_zero (oddQ_mem _) (evenP_mem I _) (by decide)
      · rw [if_neg hj']
        exact formPair_zero_right _
  · rw [if_neg hi]
    by_cases hi' : i < n + m
    · rw [if_pos hi']
      by_cases hj : j < n
      · rw [if_pos hj, if_neg (fun h : i = j ∧ i < n + m => by omega)]
        exact hS.formPair_eq_zero (evenQ_mem I _) (oddP_mem _) (by decide)
      · rw [if_neg hj]
        by_cases hj' : j < n + m
        · rw [if_pos hj', formPair_evenQ_evenP hI]
          exact if_congr ⟨fun h => ⟨by omega, hi'⟩, fun h => ⟨by omega, by omega⟩⟩ rfl rfl
        · rw [if_neg hj', formPair_zero_right, if_neg (fun h : i = j ∧ i < n + m => by omega)]
    · rw [if_neg hi', formPair_zero_left, if_neg (fun h : i = j ∧ i < n + m => by omega)]

variable (I M m n)

/-- **The hyperbolic frame of the matrix model of `osp(M|2n)`, odd vectors first**: the pairs
`e_(inr (inl l))`, `e_(inr (inr l))` of odd basis vectors for `l < n`, then the pairs
`e_(2j) + I e_(2j+1)`, `(e_(2j) - I e_(2j+1)) / 2` of isotropic even vectors for `j < m`, where
`I * I = -1`. -/
def ospFrame [NeZero (2 : K)] (hI : I * I = -1) (hm : 2 * m ≤ M) :
    HypFrame (blockParity (Fin M) (Fin n ⊕ Fin n)) (ospForm K M n) (n + m) where
  P := ospFrameP I M m n
  Q := ospFrameQ I M m n
  par l := if l < n then 1 else 0
  P_mem := ospFrameP_mem
  Q_mem := ospFrameQ_mem
  formPair_P_P := formPair_ospFrameP_ospFrameP hI
  formPair_Q_Q := formPair_ospFrameQ_ospFrameQ hI
  formPair_Q_P := formPair_ospFrameQ_ospFrameP hI hm

/-- The vectors `P l` of the frame with the odd vectors first. -/
theorem ospFrame_P [NeZero (2 : K)] (hI : I * I = -1) (hm : 2 * m ≤ M) (l : ℕ) :
    (ospFrame I M m n hI hm).P l = ospFrameP I M m n l :=
  rfl

/-- The vectors `Q l` of the frame with the odd vectors first. -/
theorem ospFrame_Q [NeZero (2 : K)] (hI : I * I = -1) (hm : 2 * m ≤ M) (l : ℕ) :
    (ospFrame I M m n hI hm).Q l = ospFrameQ I M m n l :=
  rfl

/-- The vectors `P l` of the frame with the even vectors first. -/
def ospFrameEvenFirstP (l : ℕ) : Fin M ⊕ (Fin n ⊕ Fin n) → K :=
  if l < m then evenP I M n l else if l < n + m then oddP M n (l - m) else 0

/-- The vectors `Q l` of the frame with the even vectors first. -/
def ospFrameEvenFirstQ (l : ℕ) : Fin M ⊕ (Fin n ⊕ Fin n) → K :=
  if l < m then evenQ I M n l else if l < n + m then oddQ M n (l - m) else 0

variable {I M m n}

/-- The vectors `P l` of the frame with the even vectors first are homogeneous. -/
theorem ospFrameEvenFirstP_mem (l : ℕ) : ospFrameEvenFirstP I M m n l ∈
    homVec (K := K) (blockParity (Fin M) (Fin n ⊕ Fin n)) (if l < m then 0 else 1) := by
  unfold ospFrameEvenFirstP
  by_cases hl : l < m
  · rw [if_pos hl, if_pos hl]
    exact evenP_mem I l
  · rw [if_neg hl, if_neg hl]
    by_cases hl' : l < n + m
    · rw [if_pos hl']
      exact oddP_mem _
    · rw [if_neg hl']
      exact Submodule.zero_mem _

/-- The vectors `Q l` of the frame with the even vectors first are homogeneous. -/
theorem ospFrameEvenFirstQ_mem (l : ℕ) : ospFrameEvenFirstQ I M m n l ∈
    homVec (K := K) (blockParity (Fin M) (Fin n ⊕ Fin n)) (if l < m then 0 else 1) := by
  unfold ospFrameEvenFirstQ
  by_cases hl : l < m
  · rw [if_pos hl, if_pos hl]
    exact evenQ_mem I l
  · rw [if_neg hl, if_neg hl]
    by_cases hl' : l < n + m
    · rw [if_pos hl']
      exact oddQ_mem _
    · rw [if_neg hl']
      exact Submodule.zero_mem _

/-- The vectors `P l` of the frame with the even vectors first are mutually orthogonal. -/
theorem formPair_ospFrameEvenFirstP_ospFrameEvenFirstP (hI : I * I = -1) (i j : ℕ) :
    formPair (ospForm K M n) (ospFrameEvenFirstP I M m n i) (ospFrameEvenFirstP I M m n j) =
      0 := by
  have hS := isSuperForm_ospForm K M n
  unfold ospFrameEvenFirstP
  by_cases hi : i < m
  · rw [if_pos hi]
    by_cases hj : j < m
    · rw [if_pos hj]
      exact formPair_evenP_evenP hI i j
    · rw [if_neg hj]
      by_cases hj' : j < n + m
      · rw [if_pos hj']
        exact hS.formPair_eq_zero (evenP_mem I _) (oddP_mem _) (by decide)
      · rw [if_neg hj']
        exact formPair_zero_right _
  · rw [if_neg hi]
    by_cases hi' : i < n + m
    · rw [if_pos hi']
      by_cases hj : j < m
      · rw [if_pos hj]
        exact hS.formPair_eq_zero (oddP_mem _) (evenP_mem I _) (by decide)
      · rw [if_neg hj]
        by_cases hj' : j < n + m
        · rw [if_pos hj']
          exact formPair_oddP_oddP _ _
        · rw [if_neg hj']
          exact formPair_zero_right _
    · rw [if_neg hi']
      exact formPair_zero_left _

/-- The vectors `Q l` of the frame with the even vectors first are mutually orthogonal. -/
theorem formPair_ospFrameEvenFirstQ_ospFrameEvenFirstQ (hI : I * I = -1) (i j : ℕ) :
    formPair (ospForm K M n) (ospFrameEvenFirstQ I M m n i) (ospFrameEvenFirstQ I M m n j) =
      0 := by
  have hS := isSuperForm_ospForm K M n
  unfold ospFrameEvenFirstQ
  by_cases hi : i < m
  · rw [if_pos hi]
    by_cases hj : j < m
    · rw [if_pos hj]
      exact formPair_evenQ_evenQ hI i j
    · rw [if_neg hj]
      by_cases hj' : j < n + m
      · rw [if_pos hj']
        exact hS.formPair_eq_zero (evenQ_mem I _) (oddQ_mem _) (by decide)
      · rw [if_neg hj']
        exact formPair_zero_right _
  · rw [if_neg hi]
    by_cases hi' : i < n + m
    · rw [if_pos hi']
      by_cases hj : j < m
      · rw [if_pos hj]
        exact hS.formPair_eq_zero (oddQ_mem _) (evenQ_mem I _) (by decide)
      · rw [if_neg hj]
        by_cases hj' : j < n + m
        · rw [if_pos hj']
          exact formPair_oddQ_oddQ _ _
        · rw [if_neg hj']
          exact formPair_zero_right _
    · rw [if_neg hi']
      exact formPair_zero_left _

/-- The vectors `Q i` and `P j` of the frame with the even vectors first are paired. -/
theorem formPair_ospFrameEvenFirstQ_ospFrameEvenFirstP [NeZero (2 : K)] (hI : I * I = -1)
    (hm : 2 * m ≤ M) (i j : ℕ) :
    formPair (ospForm K M n) (ospFrameEvenFirstQ I M m n i) (ospFrameEvenFirstP I M m n j) =
      if i = j ∧ i < n + m then 1 else 0 := by
  have hS := isSuperForm_ospForm K M n
  unfold ospFrameEvenFirstQ ospFrameEvenFirstP
  by_cases hi : i < m
  · rw [if_pos hi]
    by_cases hj : j < m
    · rw [if_pos hj, formPair_evenQ_evenP hI]
      exact if_congr ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩ rfl rfl
    · rw [if_neg hj, if_neg (fun h : i = j ∧ i < n + m => by omega)]
      by_cases hj' : j < n + m
      · rw [if_pos hj']
        exact hS.formPair_eq_zero (evenQ_mem I _) (oddP_mem _) (by decide)
      · rw [if_neg hj']
        exact formPair_zero_right _
  · rw [if_neg hi]
    by_cases hi' : i < n + m
    · rw [if_pos hi']
      by_cases hj : j < m
      · rw [if_pos hj, if_neg (fun h : i = j ∧ i < n + m => by omega)]
        exact hS.formPair_eq_zero (oddQ_mem _) (evenP_mem I _) (by decide)
      · rw [if_neg hj]
        by_cases hj' : j < n + m
        · rw [if_pos hj', formPair_oddQ_oddP]
          exact if_congr ⟨fun h => ⟨by omega, hi'⟩, fun h => ⟨by omega, by omega⟩⟩ rfl rfl
        · rw [if_neg hj', formPair_zero_right,
            if_neg (fun h : i = j ∧ i < n + m => by omega)]
    · rw [if_neg hi', formPair_zero_left, if_neg (fun h : i = j ∧ i < n + m => by omega)]

variable (I M m n)

/-- **The hyperbolic frame of the matrix model of `osp(M|2n)`, even vectors first**: the pairs
`e_(2j) + I e_(2j+1)`, `(e_(2j) - I e_(2j+1)) / 2` of isotropic even vectors for `j < m`, where
`I * I = -1`, then the pairs `e_(inr (inl l))`, `e_(inr (inr l))` of odd basis vectors for
`l < n`. -/
def ospFrameEvenFirst [NeZero (2 : K)] (hI : I * I = -1) (hm : 2 * m ≤ M) :
    HypFrame (blockParity (Fin M) (Fin n ⊕ Fin n)) (ospForm K M n) (n + m) where
  P := ospFrameEvenFirstP I M m n
  Q := ospFrameEvenFirstQ I M m n
  par l := if l < m then 0 else 1
  P_mem := ospFrameEvenFirstP_mem
  Q_mem := ospFrameEvenFirstQ_mem
  formPair_P_P := formPair_ospFrameEvenFirstP_ospFrameEvenFirstP hI
  formPair_Q_Q := formPair_ospFrameEvenFirstQ_ospFrameEvenFirstQ hI
  formPair_Q_P := formPair_ospFrameEvenFirstQ_ospFrameEvenFirstP hI hm

/-- The vectors `P l` of the frame with the even vectors first. -/
theorem ospFrameEvenFirst_P [NeZero (2 : K)] (hI : I * I = -1) (hm : 2 * m ≤ M) (l : ℕ) :
    (ospFrameEvenFirst I M m n hI hm).P l = ospFrameEvenFirstP I M m n l :=
  rfl

/-- The vectors `Q l` of the frame with the even vectors first. -/
theorem ospFrameEvenFirst_Q [NeZero (2 : K)] (hI : I * I = -1) (hm : 2 * m ≤ M) (l : ℕ) :
    (ospFrameEvenFirst I M m n hI hm).Q l = ospFrameEvenFirstQ I M m n l :=
  rfl

end Frame

section Spanning

variable {I : K} [NeZero (2 : K)] {M m n : ℕ}

/-- The even basis vector `e_(2j)` in terms of the isotropic vectors. -/
theorem single_inl_two_mul {j : ℕ} (h : 2 * j + 1 < M) :
    Pi.single (Sum.inl ⟨2 * j, by omega⟩) (1 : K) =
      (2 : K)⁻¹ • evenP I M n j + evenQ I M n j := by
  have h22 : (2 : K)⁻¹ + 2⁻¹ = 1 := by rw [← two_mul, mul_inv_cancel₀ two_ne_zero]
  rw [evenP, evenQ, dif_pos h, dif_pos h]
  funext b
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  generalize (Pi.single (Sum.inl ⟨2 * j, _⟩) (1 : K) : Fin M ⊕ (Fin n ⊕ Fin n) → K) b = x
  generalize (Pi.single (Sum.inl ⟨2 * j + 1, _⟩) (1 : K) : Fin M ⊕ (Fin n ⊕ Fin n) → K) b = y
  linear_combination (-x) * h22

/-- The even basis vector `e_(2j+1)` in terms of the isotropic vectors. -/
theorem single_inl_two_mul_add_one (hI : I * I = -1) {j : ℕ} (h : 2 * j + 1 < M) :
    Pi.single (Sum.inl ⟨2 * j + 1, h⟩) (1 : K) =
      (-((2 : K)⁻¹ * I)) • evenP I M n j + I • evenQ I M n j := by
  have h22 : (2 : K)⁻¹ + 2⁻¹ = 1 := by rw [← two_mul, mul_inv_cancel₀ two_ne_zero]
  rw [evenP, evenQ, dif_pos h, dif_pos h]
  funext b
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  generalize (Pi.single (Sum.inl ⟨2 * j, _⟩) (1 : K) : Fin M ⊕ (Fin n ⊕ Fin n) → K) b = x
  generalize (Pi.single (Sum.inl ⟨2 * j + 1, _⟩) (1 : K) : Fin M ⊕ (Fin n ⊕ Fin n) → K) b = y
  linear_combination y * hI + I * I * y * h22

/-- Every basis vector is a combination of the vectors of its degree among the odd basis
vectors, the isotropic even vectors and the last even basis vector. -/
theorem single_mem_span_of_mem (hI : I * I = -1) (hm : 2 * m ≤ M) (hM : M ≤ 2 * m + 1)
    {S : ZMod 2 → Set (Fin M ⊕ (Fin n ⊕ Fin n) → K)}
    (hodd : ∀ k, k < n → oddP M n k ∈ S 1 ∧ oddQ M n k ∈ S 1)
    (heven : ∀ j, j < m → evenP I M n j ∈ S 0 ∧ evenQ I M n j ∈ S 0)
    (hlast : 2 * m < M → ospLast M m n ∈ S 0) (a : Fin M ⊕ (Fin n ⊕ Fin n)) :
    Pi.single a (1 : K) ∈ Submodule.span K (S (blockParity (Fin M) (Fin n ⊕ Fin n) a)) := by
  rcases a with i | i | i
  · show Pi.single (Sum.inl i) (1 : K) ∈ Submodule.span K (S 0)
    by_cases hi : i.val = 2 * m
    · have h2m : 2 * m < M := hi ▸ i.isLt
      have e : Pi.single (Sum.inl i) (1 : K) = ospLast M m n := by
        rw [ospLast, dif_pos h2m]
        congr 2
        exact Fin.ext hi
      rw [e]
      exact Submodule.subset_span (hlast h2m)
    · have hiM := i.isLt
      have hlt : i.val < 2 * m := by omega
      have hj : i.val / 2 < m := by omega
      obtain ⟨hP, hQ⟩ := heven _ hj
      rcases Nat.mod_two_eq_zero_or_one i.val with h0 | h1
      · have hh : 2 * (i.val / 2) + 1 < M := by have := i.isLt; omega
        have e : i = ⟨2 * (i.val / 2), by omega⟩ := Fin.ext (by simp only; omega)
        rw [e, single_inl_two_mul (I := I) hh]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hP))
          (Submodule.subset_span hQ)
      · have hh : 2 * (i.val / 2) + 1 < M := by have := i.isLt; omega
        have e : i = ⟨2 * (i.val / 2) + 1, hh⟩ := Fin.ext (by simp only; omega)
        rw [e, single_inl_two_mul_add_one hI hh]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hP))
          (Submodule.smul_mem _ _ (Submodule.subset_span hQ))
  · show Pi.single (Sum.inr (Sum.inl i)) (1 : K) ∈ Submodule.span K (S 1)
    have e : oddP (K := K) M n i.val = Pi.single (Sum.inr (Sum.inl i)) 1 := by
      rw [oddP, dif_pos i.isLt]
    rw [← e]
    exact Submodule.subset_span (hodd _ i.isLt).1
  · show Pi.single (Sum.inr (Sum.inr i)) (1 : K) ∈ Submodule.span K (S 1)
    have e : oddQ (K := K) M n i.val = Pi.single (Sum.inr (Sum.inr i)) 1 := by
      rw [oddQ, dif_pos i.isLt]
    rw [← e]
    exact Submodule.subset_span (hodd _ i.isLt).2

/-- A subspace that contains the rank two operators of the odd basis vectors, the isotropic even
vectors and the last even basis vector contains the matrix model of `osp(M|2n)`. -/
theorem ospSubmodule_le_of_wedge_mem (hI : I * I = -1) (hm : 2 * m ≤ M)
    (hM : M ≤ 2 * m + 1)
    {S : ZMod 2 → Set (Fin M ⊕ (Fin n ⊕ Fin n) → K)}
    (hodd : ∀ k, k < n → oddP M n k ∈ S 1 ∧ oddQ M n k ∈ S 1)
    (heven : ∀ j, j < m → evenP I M n j ∈ S 0 ∧ evenQ I M n j ∈ S 0)
    (hlast : 2 * m < M → ospLast M m n ∈ S 0)
    {N : Submodule K (Matrix (Fin M ⊕ (Fin n ⊕ Fin n)) (Fin M ⊕ (Fin n ⊕ Fin n)) K)}
    (h : ∀ i j, ∀ x ∈ S i, ∀ y ∈ S j, wedge (ospForm K M n) i j x y ∈ N) :
    ospSubmodule K M n ≤ N :=
  ospSubmodule_le_of_wedge_single_mem fun a b =>
    wedge_mem_of_mem_span (h _ _) (single_mem_span_of_mem hI hm hM hodd heven hlast a)
      (single_mem_span_of_mem hI hm hM hodd heven hlast b)

end Spanning

section Final

variable {I : K} [NeZero (2 : K)] {M m n : ℕ} (hI : I * I = -1) (hm : 2 * m ≤ M)

include hI hm

/-- **The operators of the frame with the odd vectors first span `osp(2m|2n)`.** -/
theorem ospSubmodule_le_of_ospFrame (hM : M = 2 * m)
    {N : Submodule K (Matrix (Fin M ⊕ (Fin n ⊕ Fin n)) (Fin M ⊕ (Fin n ⊕ Fin n)) K)}
    (h : ∀ ix iy x y, x ∈ (ospFrame I M m n hI hm).vecs ix →
      y ∈ (ospFrame I M m n hI hm).vecs iy → wedge (ospForm K M n) ix iy x y ∈ N) :
    ospSubmodule K M n ≤ N := by
  refine ospSubmodule_le_of_wedge_mem (S := (ospFrame I M m n hI hm).vecs) hI hm (by omega)
    (fun k hk => ?_) (fun j hj => ?_) (fun h' => absurd h' (by omega)) fun i j x hx y hy =>
      h i j x y hx hy
  · exact ⟨⟨k, by omega, if_pos hk, Or.inl (by rw [ospFrame_P, ospFrameP, if_pos hk])⟩,
      ⟨k, by omega, if_pos hk, Or.inr (by rw [ospFrame_Q, ospFrameQ, if_pos hk])⟩⟩
  · exact ⟨⟨n + j, by omega, if_neg (by omega), Or.inl (by
        rw [ospFrame_P, ospFrameP, if_neg (by omega), if_pos (by omega),
          Nat.add_sub_cancel_left])⟩,
      ⟨n + j, by omega, if_neg (by omega), Or.inr (by
        rw [ospFrame_Q, ospFrameQ, if_neg (by omega), if_pos (by omega),
          Nat.add_sub_cancel_left])⟩⟩

/-- **The operators of the frame with the even vectors first span `osp(2m|2n)`.** -/
theorem ospSubmodule_le_of_ospFrameEvenFirst (hM : M = 2 * m)
    {N : Submodule K (Matrix (Fin M ⊕ (Fin n ⊕ Fin n)) (Fin M ⊕ (Fin n ⊕ Fin n)) K)}
    (h : ∀ ix iy x y, x ∈ (ospFrameEvenFirst I M m n hI hm).vecs ix →
      y ∈ (ospFrameEvenFirst I M m n hI hm).vecs iy → wedge (ospForm K M n) ix iy x y ∈ N) :
    ospSubmodule K M n ≤ N := by
  refine ospSubmodule_le_of_wedge_mem (S := (ospFrameEvenFirst I M m n hI hm).vecs) hI hm
    (by omega) (fun k hk => ?_) (fun j hj => ?_) (fun h' => absurd h' (by omega))
    fun i j x hx y hy => h i j x y hx hy
  · exact ⟨⟨m + k, by omega, if_neg (by omega), Or.inl (by
        rw [ospFrameEvenFirst_P, ospFrameEvenFirstP, if_neg (by omega), if_pos (by omega),
          Nat.add_sub_cancel_left])⟩,
      ⟨m + k, by omega, if_neg (by omega), Or.inr (by
        rw [ospFrameEvenFirst_Q, ospFrameEvenFirstQ, if_neg (by omega), if_pos (by omega),
          Nat.add_sub_cancel_left])⟩⟩
  · exact ⟨⟨j, by omega, if_pos hj, Or.inl (by
        rw [ospFrameEvenFirst_P, ospFrameEvenFirstP, if_pos hj])⟩,
      ⟨j, by omega, if_pos hj, Or.inr (by
        rw [ospFrameEvenFirst_Q, ospFrameEvenFirstQ, if_pos hj])⟩⟩

omit [NeZero (2 : K)] hI hm in
/-- The last even basis vector has norm one when `M = 2m + 1`. -/
theorem formPair_ospLast_ospLast_of_lt (h : 2 * m < M) :
    formPair (ospForm K M n) (ospLast M m n) (ospLast M m n) = 1 := by
  rw [formPair_ospLast_ospLast, if_pos h]

/-- The vectors `P l` of the frame are orthogonal to the last even basis vector. -/
theorem formPair_ospFrame_P_ospLast (l : ℕ) :
    formPair (ospForm K M n) ((ospFrame I M m n hI hm).P l) (ospLast M m n) = 0 := by
  have hS := isSuperForm_ospForm K M n
  rw [ospFrame_P, ospFrameP]
  by_cases hl : l < n
  · rw [if_pos hl]
    exact hS.formPair_eq_zero (oddP_mem _) ospLast_mem (by decide)
  · rw [if_neg hl]
    by_cases hl' : l < n + m
    · rw [if_pos hl', hS.formPair_comm ospLast_mem (evenP_mem I _),
        formPair_ospLast_evenP I (by omega), mul_zero]
    · rw [if_neg hl', formPair_zero_left]

/-- The vectors `Q l` of the frame are orthogonal to the last even basis vector. -/
theorem formPair_ospFrame_Q_ospLast (l : ℕ) :
    formPair (ospForm K M n) ((ospFrame I M m n hI hm).Q l) (ospLast M m n) = 0 := by
  have hS := isSuperForm_ospForm K M n
  rw [ospFrame_Q, ospFrameQ]
  by_cases hl : l < n
  · rw [if_pos hl]
    exact hS.formPair_eq_zero (oddQ_mem _) ospLast_mem (by decide)
  · rw [if_neg hl]
    by_cases hl' : l < n + m
    · rw [if_pos hl', hS.formPair_comm ospLast_mem (evenQ_mem I _),
        formPair_ospLast_evenQ I (by omega), mul_zero]
    · rw [if_neg hl', formPair_zero_left]

/-- **The operators of the frame with the odd vectors first and of the last even basis vector
span `osp(2m+1|2n)`.** -/
theorem ospSubmodule_le_of_ospFrame_unit (hM : M = 2 * m + 1)
    {N : Submodule K (Matrix (Fin M ⊕ (Fin n ⊕ Fin n)) (Fin M ⊕ (Fin n ⊕ Fin n)) K)}
    (h : ∀ ix iy x y,
      x ∈ (ospFrame I M m n hI hm).vecs ix ∪ {x | x = ospLast M m n ∧ ix = 0} →
      y ∈ (ospFrame I M m n hI hm).vecs iy ∪ {y | y = ospLast M m n ∧ iy = 0} →
      wedge (ospForm K M n) ix iy x y ∈ N) :
    ospSubmodule K M n ≤ N := by
  refine ospSubmodule_le_of_wedge_mem
    (S := fun i => (ospFrame I M m n hI hm).vecs i ∪ {x | x = ospLast M m n ∧ i = 0}) hI hm
    (by omega) (fun k hk => ?_) (fun j hj => ?_) (fun _ => Or.inr ⟨rfl, rfl⟩)
    fun i j x hx y hy => h i j x y hx hy
  · exact ⟨Or.inl ⟨k, by omega, if_pos hk, Or.inl (by rw [ospFrame_P, ospFrameP, if_pos hk])⟩,
      Or.inl ⟨k, by omega, if_pos hk, Or.inr (by rw [ospFrame_Q, ospFrameQ, if_pos hk])⟩⟩
  · exact ⟨Or.inl ⟨n + j, by omega, if_neg (by omega), Or.inl (by
        rw [ospFrame_P, ospFrameP, if_neg (by omega), if_pos (by omega),
          Nat.add_sub_cancel_left])⟩,
      Or.inl ⟨n + j, by omega, if_neg (by omega), Or.inr (by
        rw [ospFrame_Q, ospFrameQ, if_neg (by omega), if_pos (by omega),
          Nat.add_sub_cancel_left])⟩⟩

end Final

end LieSuper
