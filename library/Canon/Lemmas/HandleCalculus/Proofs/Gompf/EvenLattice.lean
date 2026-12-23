import Canon.Lemmas.QuadraticForm.SignedCountDeterminant
import Canon.Lemmas.QuadraticForm.SymmetricBorder

/-!
# Integer matrices with even diagonal that are symplectic modulo `2`

Let `A` be a symmetric integer matrix with even diagonal that is modulo `2` the Gram matrix of a
symplectic basis. Half of it is a quadratic form over `ZMod 2`, whose Arf invariant is the sum of
the products of the halves of the diagonal entries. The signed count of the form depends on the
determinant of `A` only, so the Arf invariant vanishes if the determinant is a square up to sign.

## Main result

* `QuadraticForm.even_sum_mul_of_isSquare_det`
-/

open Matrix Module QuadraticMap

namespace QuadraticForm

/-- A symmetric integer matrix with even diagonal is the sum of a matrix and its transpose. -/
theorem exists_add_transpose_eq {ι : Type*} (A : Matrix ι ι ℤ) (hA : A.IsSymm) (k : ι → ℤ)
    (hk : ∀ i, A i i = 2 * k i) : ∃ S : Matrix ι ι ℤ, S + Sᵀ = A ∧ ∀ i, S i i = k i := by
  classical
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  refine ⟨Matrix.of fun i j => if i = j then k i else if i < j then A i j else 0, ?_,
    fun i => if_pos rfl⟩
  ext i j
  rw [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h.ne, h.ne', h, h.not_gt]
  · simp [hk, two_mul]
  · simp [h.ne, h.ne', h, h.not_gt, hA.apply i j]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The character `χ₈` is `1` at an odd integer that is a square up to sign. -/
theorem χ₈_eq_one_of_isSquare_abs {d : ℤ} (hd : Odd d) (h : IsSquare |d|) :
    ZMod.χ₈ ((d : ℤ) : ZMod 8) = 1 := by
  obtain ⟨r, hr⟩ := h
  have hr' : Odd r := by
    have h1 : Odd (r * r) := hr ▸ odd_abs.2 hd
    exact (Int.odd_mul.1 h1).1
  have h8 : ZMod.χ₈ ((r * r : ℤ) : ZMod 8) = 1 := by
    rw [Int.cast_mul, map_mul]
    exact χ₈_mul_self_of_odd _ (by
      rw [castHom_intCast_zmod_eight]; exact ZMod.intCast_eq_one_iff_odd.2 hr')
  rcases abs_choice d with h1 | h1
  · rw [← h1, hr, h8]
  · have h2 : d = -(r * r) := by rw [← hr, h1, neg_neg]
    have hneg : ∀ u : ZMod 8, ZMod.χ₈ (-u) = ZMod.χ₈ u := by decide
    rw [h2, Int.cast_neg, hneg, h8]

omit [Fintype ι] in
/-- A symmetric integer matrix that is modulo `2` the Gram matrix of a symplectic basis is modulo
`2` a block matrix. -/
theorem map_intCast_eq_fromBlocks {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} (hA : A.IsSymm)
    (haa : ∀ i j, Even (A (.inl i) (.inl j))) (hbb : ∀ i j, Even (A (.inr i) (.inr j)))
    (hab : ∀ i j, Odd (A (.inl i) (.inr j)) ↔ i = j) :
    A.map (Int.cast : ℤ → ZMod 2) = Matrix.fromBlocks 0 1 1 0 := by
  have h1 : ∀ i j, (A (.inl i) (.inr j) : ZMod 2) = (1 : Matrix ι ι (ZMod 2)) i j := fun i j => by
    rw [Matrix.one_apply]
    split_ifs with hij
    · exact ZMod.intCast_eq_one_iff_odd.2 ((hab i j).2 hij)
    · exact ZMod.intCast_eq_zero_iff_even.2 (Int.not_odd_iff_even.1 (mt (hab i j).1 hij))
  ext (i | i) (j | j)
  · exact ZMod.intCast_eq_zero_iff_even.2 (haa i j)
  · exact h1 i j
  · rw [Matrix.map_apply, ← hA.apply, h1, Matrix.fromBlocks_apply₂₁, Matrix.one_apply,
      Matrix.one_apply]
    simp only [eq_comm]
  · exact ZMod.intCast_eq_zero_iff_even.2 (hbb i j)

/-- A symmetric integer matrix that is modulo `2` the Gram matrix of a symplectic basis has odd
determinant. -/
theorem odd_det_of_symplectic {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} (hA : A.IsSymm)
    (haa : ∀ i j, Even (A (.inl i) (.inl j))) (hbb : ∀ i j, Even (A (.inr i) (.inr j)))
    (hab : ∀ i j, Odd (A (.inl i) (.inr j)) ↔ i = j) : Odd A.det := by
  have h1 : ((A.det : ℤ) : ZMod 2) = (A.map (Int.cast : ℤ → ZMod 2)).det :=
    (Int.castRingHom (ZMod 2)).map_det A
  rw [← Int.not_even_iff_odd, ← ZMod.intCast_eq_zero_iff_even, h1,
    map_intCast_eq_fromBlocks hA haa hbb hab]
  have h2 : (Matrix.fromBlocks 0 1 1 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod 2)) *
      Matrix.fromBlocks 0 1 1 0 = 1 := by
    simp [Matrix.fromBlocks_multiply]
  have h3 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_one] at h3
  exact left_ne_zero_of_mul (h3.trans_ne one_ne_zero)

/-- **Theorem** (for handle systems). Let `A` be a symmetric integer matrix that is modulo `2` the
Gram matrix of a symplectic basis and has the diagonal entries `2 k i` and `2 l i`. If the
determinant of `A` is a square up to sign, then the sum of the products `k i * l i` is even. -/
theorem even_sum_mul_of_isSquare_det {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} (hA : A.IsSymm) {k l : ι → ℤ}
    (hk : ∀ i, A (.inl i) (.inl i) = 2 * k i) (hl : ∀ i, A (.inr i) (.inr i) = 2 * l i)
    (haa : ∀ i j, Even (A (.inl i) (.inl j))) (hbb : ∀ i j, Even (A (.inr i) (.inr j)))
    (hab : ∀ i j, Odd (A (.inl i) (.inr j)) ↔ i = j) (hsq : IsSquare |A.det|) :
    Even (∑ i, k i * l i) := by
  obtain ⟨S, hS, hSk⟩ := exists_add_transpose_eq A hA (Sum.elim k l)
    (by rintro (i | i); exacts [hk i, hl i])
  set q := Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))
  set g := Pi.basisFun (ZMod 2) (ι ⊕ ι)
  have hq : ∀ i, q (g i) = ((Sum.elim k l i : ℤ) : ZMod 2) := fun i => by
    rw [toQuadraticForm'_map_intCast_apply, ← hSk i]
    simp [g, Pi.single_apply]
  have hpol : ∀ i j, polar q (g i) (g j) = A.map (Int.cast : ℤ → ZMod 2) i j := fun i j => by
    rw [polar_toQuadraticForm'_map_intCast, ← hS]
    simp [g, Pi.single_apply]
  rw [map_intCast_eq_fromBlocks hA haa hbb hab] at hpol
  have hdet := odd_det_of_symplectic hA haa hbb hab
  have h1 := signedCount_of_symplecticBasis q g (fun i j => hpol _ _) (fun i j => hpol _ _)
    fun i j => (hpol _ _).trans (Matrix.one_apply ..)
  have h2 := signedCount_toQuadraticForm'_of_odd_det S (by rwa [hS])
  rw [hS, χ₈_eq_one_of_isSquare_abs hdet hsq, one_mul] at h2
  rw [← ZMod.intCast_eq_zero_iff_even, Int.cast_sum]
  have h3 : 0 < zmodTwoSign (∑ i, q (g (Sum.inl i)) * q (g (Sum.inr i))) := by
    refine (mul_pos_iff_of_pos_left (pow_pos two_pos (Fintype.card ι))).1 ?_
    rw [← h1]
    exact h2 ▸ pow_pos two_pos _
  simp only [hq, Sum.elim_inl, Sum.elim_inr, ← Int.cast_mul] at h3
  revert h3
  generalize ∑ i, ((k i * l i : ℤ) : ZMod 2) = c
  revert c
  decide

end QuadraticForm
