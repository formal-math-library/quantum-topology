import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Special unitary matrices

Two families of special unitary matrices of any size, diagonal ones and signed transpositions,
and what follows from them: a matrix commuting with all special unitary matrices is scalar, a
subspace stable under all of them is zero or everything once the size is at least two, and
there are then infinitely many of them.
-/

namespace JonesRep

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The diagonal matrix with the entry `z` at `i`, its conjugate at `j` and `1` elsewhere. -/
noncomputable def suDiag (i j : n) (z : ℂ) : Matrix n n ℂ :=
  Matrix.diagonal fun k => if k = i then z else if k = j then star z else 1

/-- The matrix `suDiag i j z` multiplies the coordinate `i` by `z`, the coordinate `j ≠ i` by
the conjugate of `z`, and leaves the others. -/
theorem suDiag_mulVec (i j : n) (z : ℂ) (w : n → ℂ) (k : n) :
    (suDiag i j z *ᵥ w) k = (if k = i then z else if k = j then star z else 1) * w k := by
  rw [suDiag, Matrix.mulVec_diagonal]

/-- For `i ≠ j` and `z` of modulus one, the matrix `suDiag i j z` lies in the special unitary
group. -/
theorem suDiag_mem {i j : n} (hij : i ≠ j) {z : ℂ} (hz : star z * z = 1) :
    suDiag i j z ∈ specialUnitaryGroup n ℂ := by
  have hz1 : (starRingEnd ℂ) z * z = 1 := hz
  have hz' : z * (starRingEnd ℂ) z = 1 := by rw [mul_comm]; exact hz
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff']
  constructor
  · rw [suDiag, star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext k
    by_cases hi : k = i
    · simp [hi, hz1]
    · by_cases hj : k = j
      · simp [hj, hij.symm, hz']
      · simp [hi, hj]
  · rw [suDiag, Matrix.det_diagonal, Fintype.prod_eq_mul i j hij]
    · simp [hij.symm, hz']
    · intro k hk
      simp [hk.1, hk.2]

/-- The signed transposition matrix of `i` and `j`: the permutation matrix of the transposition
with one sign changed, so that its determinant is one. -/
noncomputable def suSwap (i j : n) : Matrix n n ℂ :=
  (Equiv.swap i j).permMatrix ℂ * Matrix.diagonal fun k => if k = i then -1 else 1

/-- The entries of the signed transposition matrix: the entry at `(k, l)` is zero unless the
transposition sends `k` to `l`, and then it is `-1` if `l = i` and `1` otherwise. -/
theorem suSwap_apply (i j k l : n) :
    suSwap i j k l = if Equiv.swap i j k = l then (if l = i then -1 else 1) else 0 := by
  rw [suSwap, Matrix.mul_diagonal]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq]
  split_ifs <;> simp

/-- For `i ≠ j`, the signed transposition matrix lies in the special unitary group. -/
theorem suSwap_mem {i j : n} (hij : i ≠ j) : suSwap i j ∈ specialUnitaryGroup n ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff']
  constructor
  · rw [suSwap, star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
      Matrix.conjTranspose_permMatrix, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((Equiv.swap i j)⁻¹.permMatrix ℂ), ← Matrix.permMatrix_mul,
      mul_inv_cancel, Matrix.permMatrix_one, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext k
    by_cases hi : k = i <;> simp [hi]
  · rw [suSwap, Matrix.det_mul, Matrix.det_permutation, Equiv.Perm.sign_swap hij,
      Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ i fun _ => (-1 : ℂ)]
    simp

/-- A matrix that commutes with every special unitary matrix is a scalar matrix. -/
theorem eq_smul_one_of_commute_specialUnitary (S : Matrix n n ℂ)
    (h : ∀ u ∈ specialUnitaryGroup n ℂ, u * S = S * u) : ∃ c : ℂ, S = c • (1 : Matrix n n ℂ) := by
  have hoff : ∀ k l : n, k ≠ l → S k l = 0 := by
    intro k l hkl
    have hI : star Complex.I * Complex.I = 1 := by simp
    have e := congrFun (congrFun (h _ (suDiag_mem hkl hI)) k) l
    rw [suDiag, Matrix.diagonal_mul, Matrix.mul_diagonal] at e
    simp only [if_true, if_neg hkl.symm] at e
    have e' : (2 * Complex.I) * S k l = 0 := by
      have : star Complex.I = -Complex.I := by simp
      rw [this] at e
      linear_combination e
    rcases mul_eq_zero.1 e' with h0 | h0
    · exact absurd h0 (by simp)
    · exact h0
  have hdiag : ∀ k l : n, k ≠ l → S k k = S l l := by
    intro k l hkl
    have e := congrFun (congrFun (h _ (suSwap_mem hkl)) l) k
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single k, Finset.sum_eq_single l] at e
    · rw [suSwap_apply] at e
      simp only [Equiv.swap_apply_right, if_true] at e
      linear_combination -e
    · intro m _ hm
      rw [hoff l m hm.symm, zero_mul]
    · intro hl
      exact absurd (Finset.mem_univ l) hl
    · intro m _ hm
      rw [hoff m k hm, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rcases isEmpty_or_nonempty n with hn | ⟨⟨k₀⟩⟩
  · exact ⟨0, Matrix.ext fun a => hn.elim a⟩
  · refine ⟨S k₀ k₀, Matrix.ext fun a b => ?_⟩
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = k₀
      · simp [ha]
      · simp [hdiag a k₀ ha]
    · simp [hoff a b hab, hab]

/-- A subspace of `ℂ^n`, `n ≥ 2`, that is stable under every special unitary matrix is zero or
everything. -/
theorem eq_bot_or_eq_top_of_specialUnitary_mulVec_mem (hn : ∀ i : n, ∃ j, j ≠ i)
    (W : Submodule ℂ (n → ℂ))
    (h : ∀ u ∈ specialUnitaryGroup n ℂ, ∀ w ∈ W, u *ᵥ w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 hW
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra hc
    exact hw0 (funext fun k => not_not.1 fun hk => hc ⟨k, hk⟩)
  obtain ⟨j, hji⟩ := hn i
  have hij : i ≠ j := hji.symm
  have hI : star Complex.I * Complex.I = 1 := by simp
  have hm1 : star (-1 : ℂ) * (-1) = 1 := by simp
  have h1 := h _ (suDiag_mem hij hI) w hw
  have h2 := h _ (suDiag_mem hij hm1) w hw
  have hv : (2 : ℂ) • (suDiag i j Complex.I *ᵥ w - w) +
      (Complex.I + 1) • (w - suDiag i j (-1) *ᵥ w) ∈ W :=
    W.add_mem (W.smul_mem _ (W.sub_mem h1 hw)) (W.smul_mem _ (W.sub_mem hw h2))
  have hv' : (2 : ℂ) • (suDiag i j Complex.I *ᵥ w - w) +
      (Complex.I + 1) • (w - suDiag i j (-1) *ᵥ w) = (4 * Complex.I * w i) • Pi.single i 1 := by
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, suDiag_mulVec, smul_eq_mul]
    by_cases hki : k = i
    · subst hki
      simp
      ring
    · by_cases hkj : k = j
      · subst hkj
        simp [hki]
        ring
      · simp [hki, hkj]
  rw [hv'] at hv
  have hei : (Pi.single i 1 : n → ℂ) ∈ W := by
    have h4 : (4 * Complex.I * w i) ≠ 0 := by simp [hi]
    have := W.smul_mem (4 * Complex.I * w i)⁻¹ hv
    rwa [smul_smul, inv_mul_cancel₀ h4, one_smul] at this
  have he : ∀ k : n, (Pi.single k 1 : n → ℂ) ∈ W := by
    intro k
    by_cases hki : k = i
    · rw [hki]; exact hei
    · have h3 := h _ (suSwap_mem (Ne.symm hki)) _ hei
      have h4 : suSwap i k *ᵥ (Pi.single i 1 : n → ℂ) = (-1 : ℂ) • Pi.single k 1 := by
        funext l
        rw [Matrix.mulVec_single_one]
        simp only [Matrix.col_apply, suSwap_apply, Pi.smul_apply, smul_eq_mul, if_true]
        by_cases hl : l = k
        · subst hl
          simp
        · have hne : Equiv.swap i k l ≠ i := by
            intro e
            have e' := congrArg (Equiv.swap i k) e
            rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at e'
            exact hl e'
          simp [hne, hl]
      rw [h4] at h3
      have := W.smul_mem (-1 : ℂ) h3
      rwa [smul_smul, neg_one_mul, neg_neg, one_smul] at this
  refine Submodule.eq_top_iff'.2 fun v => ?_
  have hv : v = ∑ k, v k • (Pi.single k 1 : n → ℂ) := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  exact W.sum_mem fun k _ => W.smul_mem _ (he k)

/-- The special unitary group of size at least two is infinite. -/
theorem infinite_specialUnitary {i j : n} (hij : i ≠ j) :
    (specialUnitaryGroup n ℂ : Set (Matrix n n ℂ)).Infinite := by
  have hinf : (Set.Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite one_pos
  refine Set.infinite_of_injOn_mapsTo (f := fun t : ℝ => suDiag i j (Complex.exp (t * Complex.I)))
    ?_ ?_ hinf
  · intro s hs t ht hst
    have h1 := congrFun (congrFun hst i) i
    simp only [suDiag, Matrix.diagonal_apply_eq, if_true] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at h2
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    exact Real.injOn_cos ⟨hs.1, hs.2.trans hpi⟩ ⟨ht.1, ht.2.trans hpi⟩ h2
  · intro t _
    refine suDiag_mem hij ?_
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp

end JonesRep
