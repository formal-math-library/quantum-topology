/-
The rank two operators of the basis vectors span the orthosymplectic Lie superalgebra.
-/
import Canon.Lemmas.LieSuper.Kac.OspWedge

/-!
# The rank two operators span the orthosymplectic Lie superalgebra

For an invertible even supersymmetric form with Gram matrix `G` over a field in which `2 ≠ 0`,
every matrix `X` that preserves the form in the graded sense is a combination of the rank two
operators `e_a ∧ e_b` of the basis vectors: for homogeneous `X` the matrix `Y = X G⁻¹` is
antisymmetric in the graded sense, `Y b a = -(-1)^(|a||b|) Y a b`, and
`X = ½ ∑ a b, Y a b • e_a ∧ e_b`.

## Main statements

* `LieSuper.IsSuperForm.eq_sum_wedge_of_skew`: the formula for a homogeneous matrix.
* `LieSuper.IsSuperForm.mem_of_wedge_single_mem`: a subspace that contains the operators
  `e_a ∧ e_b` contains every matrix that preserves the form.
* `LieSuper.isSuperForm_ospForm`, `LieSuper.wedge_mem_ospSubmodule`,
  `LieSuper.ospSubmodule_le_of_wedge_single_mem`: the case of the matrix model of `osp(M|2n)`.
-/

open Matrix

namespace LieSuper

open LieSuperalgebraB

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ZMod 2}
  {G : Matrix ι ι K}

/-- The entries of the operator `e_a ∧ e_b` of two basis vectors. -/
theorem wedge_single_single_apply (G : Matrix ι ι K) (i j : ZMod 2) (a b p q : ι) :
    wedge G i j (Pi.single a 1) (Pi.single b 1) p q =
      (if p = a then G b q else 0) - exSign K i j * (if p = b then G a q else 0) := by
  rw [wedge, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, vecMulVec_apply,
    single_one_vecMul, single_one_vecMul, Pi.single_apply, Pi.single_apply, smul_eq_mul]
  simp only [ite_mul, one_mul, zero_mul, Matrix.row_apply]

namespace IsSuperForm

variable (hG : IsSuperForm ε G)

include hG

omit [Fintype ι] [DecidableEq ι] in
/-- The Gram matrix of an even supersymmetric form is even. -/
theorem mem_parityPart_zero : G ∈ parityPart (R := K) ε 0 := fun a b hab =>
  hG.even a b fun h => hab (by rw [h]; exact CharTwo.add_self_eq_zero _)

/-- The transpose of the Gram matrix of an even supersymmetric form is the Gram matrix with the
rows of the odd basis vectors negated. -/
theorem transpose_eq : Gᵀ = paritySign K ε 1 * G := by
  ext a b
  rw [transpose_apply, paritySign, diagonal_mul, hG.symm a b, ZMod.val_one, one_mul]
  by_cases hab : ε a = ε b
  · rw [exSign, ← hab]
    rcases ZMod.two_eq_zero_or_one (ε a) with h | h <;> simp [h, ZMod.val_one]
  · rw [hG.even a b hab, mul_zero, mul_zero]

/-- For a matrix `X` of degree `d` that is skew in the graded sense for an invertible even
supersymmetric form `G`, the matrix `X G⁻¹` is antisymmetric in the graded sense. -/
theorem mul_inv_apply_of_skew {G' : Matrix ι ι K} (hG' : ∀ a b, ε a ≠ ε b → G' a b = 0)
    (hGG' : G * G' = 1) {d : ZMod 2} {X : Matrix ι ι K} (hX : X ∈ parityPart ε d)
    (hXs : Xᵀ * G + paritySign K ε d * G * X = 0) (a b : ι) :
    (X * G') b a = -(exSign K (ε a) (ε b) * (X * G') a b) := by
  have hG0 := hG.mem_parityPart_zero
  have hG'0 : G' ∈ parityPart (R := K) ε 0 := fun a b hab => hG' a b fun h => hab (by
    rw [h]; exact CharTwo.add_self_eq_zero _)
  have hY : X * G' ∈ parityPart (R := K) ε d := by
    have := SetLike.mul_mem_graded hX hG'0
    rwa [add_zero] at this
  -- the matrix identity `Yᵀ = -P Y` with the sign matrix `P` of degree `d + 1`
  have h1 : Xᵀ = -(paritySign K ε d * G * (X * G')) := by
    calc Xᵀ = Xᵀ * G * G' := by rw [Matrix.mul_assoc, hGG', Matrix.mul_one]
      _ = -(paritySign K ε d * G * (X * G')) := by
        rw [eq_neg_of_add_eq_zero_left hXs, Matrix.neg_mul, Matrix.mul_assoc (_ * G)]
  have h2 : G'ᵀ * (paritySign K ε d * G) = paritySign K ε (d + 1) := by
    have hg : G = paritySign K ε 1 * Gᵀ := by
      rw [hG.transpose_eq, ← Matrix.mul_assoc, paritySign_mul]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, paritySign]
      simp
    have hc := transpose_mul_paritySign ε hG0 (d + 1)
    rw [ZMod.val_zero, mul_zero, pow_zero, one_smul] at hc
    calc G'ᵀ * (paritySign K ε d * G) = G'ᵀ * (paritySign K ε (d + 1) * Gᵀ) := by
          conv_lhs => rw [hg, ← Matrix.mul_assoc (paritySign K ε d), paritySign_mul]
      _ = G'ᵀ * Gᵀ * paritySign K ε (d + 1) := by rw [← hc, Matrix.mul_assoc]
      _ = paritySign K ε (d + 1) := by
        rw [← transpose_mul, hGG', transpose_one, Matrix.one_mul]
  have h3 : (X * G')ᵀ = -(paritySign K ε (d + 1) * (X * G')) := by
    rw [transpose_mul, h1, Matrix.mul_neg, ← Matrix.mul_assoc G'ᵀ, h2]
  have h4 := congrFun (congrFun h3 a) b
  rw [transpose_apply, Matrix.neg_apply, paritySign, diagonal_mul] at h4
  rw [h4]
  by_cases hab : ε a + ε b = d
  · subst hab
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases ZMod.two_eq_zero_or_one (ε a) with ha | ha <;>
      rcases ZMod.two_eq_zero_or_one (ε b) with hb | hb <;>
      simp [exSign, ha, hb, h11, ZMod.val_one]
  · rw [hY a b hab, mul_zero, mul_zero]

/-- **The operators of the basis vectors span.**  Over a field in which `2 ≠ 0`, a homogeneous
matrix `X` that is skew in the graded sense for an invertible even supersymmetric form is a
combination of the operators `e_a ∧ e_b` of the basis vectors; the coefficients are the halves
of the entries of `X G⁻¹`. -/
theorem eq_sum_wedge_of_skew [NeZero (2 : K)] {G' : Matrix ι ι K}
    (hG' : ∀ a b, ε a ≠ ε b → G' a b = 0) (hGG' : G * G' = 1) {d : ZMod 2}
    {X : Matrix ι ι K} (hX : X ∈ parityPart ε d)
    (hXs : Xᵀ * G + paritySign K ε d * G * X = 0) :
    X = (2 : K)⁻¹ • ∑ a, ∑ b,
      (X * G') a b • wedge G (ε a) (ε b) (Pi.single a 1) (Pi.single b 1) := by
  have hS := hG.mul_inv_apply_of_skew hG' hGG' hX hXs
  have hX' : X = X * G' * G := by
    rw [Matrix.mul_assoc, mul_eq_one_comm.1 hGG', Matrix.mul_one]
  ext p q
  rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ two_ne_zero]
  have e1 : ∀ a, (∑ b, (X * G') a b • wedge G (ε a) (ε b) (Pi.single a 1) (Pi.single b 1)) p q =
      (if p = a then X p q else 0) + (X * G') p a * G a q := by
    intro a
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, wedge_single_single_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
    have s1 : ∑ b, (X * G') a b * (if p = a then G b q else 0) = if p = a then X p q else 0 := by
      by_cases hpa : p = a
      · subst hpa
        simp only [if_true]
        conv_rhs => rw [hX', Matrix.mul_apply]
      · simp [hpa]
    have s2 : ∑ b, (X * G') a b * (exSign K (ε a) (ε b) * (if p = b then G a q else 0)) =
        (X * G') a p * (exSign K (ε a) (ε p) * G a q) := by
      rw [Finset.sum_eq_single p]
      · rw [if_pos rfl]
      · intro b _ hb
        rw [if_neg (Ne.symm hb), mul_zero, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ p) h
    rw [s1, s2, hS a p]
    ring
  simp only [e1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  conv_lhs => rw [two_mul]
  congr 1
  conv_lhs => rw [hX', Matrix.mul_apply]

/-- A subspace that contains the operators `e_a ∧ e_b` of the basis vectors contains every
matrix that preserves, in the graded sense, an invertible even supersymmetric form over a field
in which `2 ≠ 0`. -/
theorem mem_of_wedge_single_mem [NeZero (2 : K)] {G' : Matrix ι ι K}
    (hG' : ∀ a b, ε a ≠ ε b → G' a b = 0) (hGG' : G * G' = 1)
    {N : Submodule K (Matrix ι ι K)}
    (h : ∀ a b, wedge G (ε a) (ε b) (Pi.single a 1) (Pi.single b 1) ∈ N) {X : Matrix ι ι K}
    (hX : ∀ a b, (Xᵀ * G) a b + (-1 : K) ^ ((ε a + ε b).val * (ε a).val) * (G * X) a b = 0) :
    X ∈ N := by
  have hom : ∀ i : ZMod 2, parityComponent ε i X ∈ N := by
    intro i
    have hm := parityComponent_mem (R := K) ε i X
    rw [hG.eq_sum_wedge_of_skew hG' hGG' hm
      ((superSkew_iff ε hG.even hm).1 (superSkew_parityComponent ε hG.even hX i))]
    exact N.smul_mem _ (N.sum_mem fun a _ => N.sum_mem fun b _ => N.smul_mem _ (h a b))
  rw [← parityComponent_zero_add_one ε X]
  exact N.add_mem (hom 0) (hom 1)

end IsSuperForm

/-! ### The matrix model of `osp(M|2n)` -/

section Osp

variable (K) (M n : ℕ)

/-- The form of the matrix model of `osp(M|2n)` is even and supersymmetric. -/
theorem isSuperForm_ospForm :
    IsSuperForm (K := K) (blockParity (Fin M) (Fin n ⊕ Fin n)) (ospForm K M n) where
  even := ospForm_apply_of_ne K M n
  symm := by
    rintro (a | a) (b | b)
    · simp [ospForm, blockParity, Matrix.one_apply, eq_comm]
    · simp [ospForm, blockParity]
    · simp [ospForm, blockParity]
    · have h := congrFun (congrFun (Matrix.J_transpose (Fin n) K) a) b
      rw [transpose_apply, Matrix.neg_apply] at h
      simp [ospForm, blockParity, h]

/-- The inverse of the Gram matrix of the form of `osp(M|2n)`. -/
theorem ospForm_mul_fromBlocks :
    ospForm K M n * Matrix.fromBlocks 1 0 0 (-Matrix.J (Fin n) K) = 1 := by
  rw [ospForm, Matrix.fromBlocks_multiply]
  simp [Matrix.J_squared, Matrix.fromBlocks_one]

variable {K M n}

/-- The rank two operators of homogeneous vectors lie in the matrix model of `osp(M|2n)`. -/
theorem wedge_mem_ospSubmodule {i j : ZMod 2} {u v : Fin M ⊕ (Fin n ⊕ Fin n) → K}
    (hu : u ∈ homVec (blockParity (Fin M) (Fin n ⊕ Fin n)) i)
    (hv : v ∈ homVec (blockParity (Fin M) (Fin n ⊕ Fin n)) j) :
    wedge (ospForm K M n) i j u v ∈ ospSubmodule K M n :=
  (isSuperForm_ospForm K M n).wedge_skew hu hv

/-- **The rank two operators of the basis vectors span `osp(M|2n)`**: over a field in which
`2 ≠ 0`, a subspace that contains the operators `e_a ∧ e_b` of the basis vectors contains the
matrix model of `osp(M|2n)`. -/
theorem ospSubmodule_le_of_wedge_single_mem [NeZero (2 : K)]
    {N : Submodule K (Matrix (Fin M ⊕ (Fin n ⊕ Fin n)) (Fin M ⊕ (Fin n ⊕ Fin n)) K)}
    (h : ∀ a b, wedge (ospForm K M n) (blockParity (Fin M) (Fin n ⊕ Fin n) a)
      (blockParity (Fin M) (Fin n ⊕ Fin n) b) (Pi.single a 1) (Pi.single b 1) ∈ N) :
    ospSubmodule K M n ≤ N := by
  intro X hX
  refine (isSuperForm_ospForm K M n).mem_of_wedge_single_mem (G' :=
    Matrix.fromBlocks 1 0 0 (-Matrix.J (Fin n) K)) ?_ (ospForm_mul_fromBlocks K M n) h hX
  rintro (a | a) (b | b) hab
  · exact absurd rfl hab
  · rfl
  · rfl
  · exact absurd rfl hab

end Osp

end LieSuper
