import Canon.Lemmas.LieSuper.Casimir
import Canon.Lemmas.LieSuper.SuperMatrix
import Mathlib.Tactic.Module

/-!
# The rung operator of the general linear Lie superalgebra on tensors with four indices

Let `I` index a homogeneous basis of a super vector space `V`, with degrees `p : I → ZMod 2`. A
tensor in `gl(V) ⊗ gl(V)` is a family of coefficients with four indices `T i j k l`, the tensor
`x ⊗ y` of two matrices having the coefficients `x i j * y k l`. In these coordinates the rung
operator of `gl(V)` with its supertrace form is the sum of the two exchanges of a pair of indices
minus the two contractions,

`H T = flipL T + flipR T - contrL T - contrR T`,

each with its Koszul sign. This file computes `H` on the tensors that arise from a symmetric
tensor `x ⊗ y + (-1)^(|x| |y|) y ⊗ x` of two matrices of supertrace zero and proves the cubic
relation

`(H³ + δ H² - 4 H - 4 δ) (x ⊗ y ± y ⊗ x) = -8 str (x y) (δ Ω - 1 ⊗ 1)`,

where `δ` is the superdimension of `V` and `Ω` is the Casimir tensor of `gl(V)`.

## Main definitions

* `LieSuper.GlTensor.rungOp`: the operator `H` on tensors with four indices.
* `LieSuper.GlTensor.pureTen`, `LieSuper.GlTensor.swap`: the tensor `x ⊗ y` and the exchange of
  the two factors.

## Main results

* `LieSuper.GlTensor.rungOp_cubic`: the cubic relation.
-/

open LieSuper Matrix

namespace LieSuper.GlTensor

variable {K : Type*} [CommRing K] {I : Type*} [Fintype I] [DecidableEq I] (p : I → ZMod 2)

/-- The tensors with four indices: the coefficients of the elements of `gl(V) ⊗ gl(V)` in the
matrix units. -/
abbrev Ten (I K : Type*) : Type _ := I → I → I → I → K

/-- The exchange of the two row indices of a tensor with four indices, with its Koszul sign. -/
def flipL : Module.End K (Ten I K) where
  toFun T i j k l := sign K (p i * p j + p i * p k + p j * p k) * T k j i l
  map_add' T T' := by
    funext i j k l
    simp only [Pi.add_apply, mul_add]
  map_smul' c T := by
    funext i j k l
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The exchange of the two column indices of a tensor with four indices, with its Koszul
sign. -/
def flipR : Module.End K (Ten I K) where
  toFun T i j k l := sign K (p j * p k + p j * p l + p k * p l) * T i l k j
  map_add' T T' := by
    funext i j k l
    simp only [Pi.add_apply, mul_add]
  map_smul' c T := by
    funext i j k l
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The contraction of the first row index with the second column index of a tensor with four
indices, followed by the insertion of the invariant tensor at these places, with the Koszul
signs. -/
def contrL : Module.End K (Ten I K) where
  toFun T i j k l := if i = l then
    sign K (p i * p j + p i * p k) * ∑ b, sign K (p b + p b * p j + p b * p k) * T b j k b else 0
  map_add' T T' := by
    funext i j k l
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    split_ifs <;> simp
  map_smul' c T := by
    funext i j k l
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    · simp

/-- The contraction of the first column index with the second row index of a tensor with four
indices, followed by the insertion of the invariant tensor at these places. -/
def contrR : Module.End K (Ten I K) where
  toFun T i j k l := if j = k then sign K (p j) * ∑ a, T i a a l else 0
  map_add' T T' := by
    funext i j k l
    simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
    split_ifs <;> simp
  map_smul' c T := by
    funext i j k l
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rw [← Finset.mul_sum]
      ring
    · simp

/-- The exchange of the two factors of a tensor with four indices, with its Koszul sign. -/
def swap : Module.End K (Ten I K) where
  toFun T i j k l := sign K ((p i + p j) * (p k + p l)) * T k l i j
  map_add' T T' := by
    funext i j k l
    simp only [Pi.add_apply, mul_add]
  map_smul' c T := by
    funext i j k l
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The rung operator of the general linear Lie superalgebra with its supertrace form, on
tensors with four indices: the two exchanges minus the two contractions. -/
def rungOp : Module.End K (Ten I K) :=
  flipL p + flipR p - contrL p - contrR p

omit [Fintype I] [DecidableEq I] in
/-- The coefficients of the exchange of the row indices. -/
theorem flipL_apply (T : Ten I K) (i j k l : I) :
    flipL p T i j k l = sign K (p i * p j + p i * p k + p j * p k) * T k j i l :=
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The coefficients of the exchange of the column indices. -/
theorem flipR_apply (T : Ten I K) (i j k l : I) :
    flipR p T i j k l = sign K (p j * p k + p j * p l + p k * p l) * T i l k j :=
  rfl

/-- The coefficients of the first contraction. -/
theorem contrL_apply (T : Ten I K) (i j k l : I) :
    contrL p T i j k l = if i = l then
      sign K (p i * p j + p i * p k) * ∑ b, sign K (p b + p b * p j + p b * p k) * T b j k b
        else 0 :=
  rfl

/-- The coefficients of the second contraction. -/
theorem contrR_apply (T : Ten I K) (i j k l : I) :
    contrR p T i j k l = if j = k then sign K (p j) * ∑ a, T i a a l else 0 :=
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The coefficients of the exchange of the factors. -/
theorem swap_apply (T : Ten I K) (i j k l : I) :
    swap p T i j k l = sign K ((p i + p j) * (p k + p l)) * T k l i j :=
  rfl

/-- The rung operator on a tensor. -/
theorem rungOp_apply (T : Ten I K) :
    rungOp p T = flipL p T + flipR p T - contrL p T - contrR p T :=
  rfl

/-! ### Relations between the exchanges and the contractions -/

omit [Fintype I] [DecidableEq I] in
/-- The exchange of the row indices is an involution. -/
theorem flipL_flipL (T : Ten I K) : flipL p (flipL p T) = T := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  funext i j k l
  simp only [flipL_apply]
  rcases zmod_two_cases (p i) with hi | hi <;> rcases zmod_two_cases (p j) with hj | hj <;>
    rcases zmod_two_cases (p k) with hk | hk <;> simp [hi, hj, hk, h11]

omit [Fintype I] [DecidableEq I] in
/-- The exchange of the factors is an involution. -/
theorem swap_swap (T : Ten I K) : swap p (swap p T) = T := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  funext i j k l
  simp only [swap_apply]
  rcases zmod_two_cases (p i) with hi | hi <;> rcases zmod_two_cases (p j) with hj | hj <;>
    rcases zmod_two_cases (p k) with hk | hk <;> rcases zmod_two_cases (p l) with hl | hl <;>
    simp [hi, hj, hk, hl, h11]

omit [Fintype I] [DecidableEq I] in
/-- The two exchanges of indices compose to the exchange of the factors. -/
theorem flipR_flipL (T : Ten I K) : flipR p (flipL p T) = swap p T := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  funext i j k l
  simp only [flipL_apply, flipR_apply, swap_apply]
  rcases zmod_two_cases (p i) with hi | hi <;> rcases zmod_two_cases (p j) with hj | hj <;>
    rcases zmod_two_cases (p k) with hk | hk <;> rcases zmod_two_cases (p l) with hl | hl <;>
    simp [hi, hj, hk, hl, h11]

omit [Fintype I] [DecidableEq I] in
/-- The exchange of the column indices is the exchange of the factors followed by the exchange
of the row indices. -/
theorem flipL_swap (T : Ten I K) : flipL p (swap p T) = flipR p T := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  funext i j k l
  simp only [flipL_apply, flipR_apply, swap_apply]
  rcases zmod_two_cases (p i) with hi | hi <;> rcases zmod_two_cases (p j) with hj | hj <;>
    rcases zmod_two_cases (p k) with hk | hk <;> rcases zmod_two_cases (p l) with hl | hl <;>
    simp [hi, hj, hk, hl, h11]

/-! ### The tensors built from one matrix -/

/-- The tensor `z ⊗ 1` of a matrix `z`. -/
def leftTen : Matrix I I K →ₗ[K] Ten I K where
  toFun z i j k l := if k = l then z i j else 0
  map_add' z z' := by
    funext i j k l
    simp only [Pi.add_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c z := by
    funext i j k l
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- The tensor `1 ⊗ z` of a matrix `z`. -/
def rightTen : Matrix I I K →ₗ[K] Ten I K where
  toFun z i j k l := if i = j then z k l else 0
  map_add' z z' := by
    funext i j k l
    simp only [Pi.add_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c z := by
    funext i j k l
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- The tensor of a matrix `z` placed across the two factors, at the second row index and the
first column index: the exchange of the row indices of `z ⊗ 1`. -/
def crossL : Matrix I I K →ₗ[K] Ten I K where
  toFun z i j k l := if i = l then sign K (p i * p j + p i * p k + p j * p k) * z k j else 0
  map_add' z z' := by
    funext i j k l
    simp only [Pi.add_apply, Matrix.add_apply, mul_add]
    split_ifs <;> simp
  map_smul' c z := by
    funext i j k l
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · ring
    · simp

/-- The tensor of a matrix `z` placed across the two factors, at the first row index and the
second column index: the exchange of the row indices of `1 ⊗ z`. -/
def crossR : Matrix I I K →ₗ[K] Ten I K where
  toFun z i j k l := if j = k then sign K (p j) * z i l else 0
  map_add' z z' := by
    funext i j k l
    simp only [Pi.add_apply, Matrix.add_apply, mul_add]
    split_ifs <;> simp
  map_smul' c z := by
    funext i j k l
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · ring
    · simp

/-- The partial supertrace of a tensor with four indices over its first factor. -/
def trL (T : Ten I K) : Matrix I I K :=
  fun k l => ∑ a, sign K (p a) * T a a k l

/-- The partial supertrace of a tensor with four indices over its second factor. -/
def trR (T : Ten I K) : Matrix I I K :=
  fun i j => ∑ b, sign K (p b) * T i j b b

omit [Fintype I] in
/-- The coefficients of `z ⊗ 1`. -/
theorem leftTen_apply (z : Matrix I I K) (i j k l : I) :
    leftTen z i j k l = if k = l then z i j else 0 :=
  rfl

omit [Fintype I] in
/-- The coefficients of `1 ⊗ z`. -/
theorem rightTen_apply (z : Matrix I I K) (i j k l : I) :
    rightTen z i j k l = if i = j then z k l else 0 :=
  rfl

omit [Fintype I] in
/-- The coefficients of the first tensor across the factors. -/
theorem crossL_apply (z : Matrix I I K) (i j k l : I) :
    crossL p z i j k l =
      if i = l then sign K (p i * p j + p i * p k + p j * p k) * z k j else 0 :=
  rfl

omit [Fintype I] in
/-- The coefficients of the second tensor across the factors. -/
theorem crossR_apply (z : Matrix I I K) (i j k l : I) :
    crossR p z i j k l = if j = k then sign K (p j) * z i l else 0 :=
  rfl

/-- The first contraction after the exchange of the row indices is the partial supertrace over
the second factor, placed across the factors. -/
theorem contrL_flipL (T : Ten I K) : contrL p (flipL p T) = crossL p (trR p T) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  funext i j k l
  simp only [contrL_apply, flipL_apply, crossL_apply, trR]
  split_ifs with h
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases zmod_two_cases (p i) with hi | hi <;> rcases zmod_two_cases (p j) with hj | hj <;>
      rcases zmod_two_cases (p k) with hk | hk <;> rcases zmod_two_cases (p b) with hb | hb <;>
      simp [hi, hj, hk, hb, h11]
  · rfl

/-- The second contraction after the exchange of the row indices is the partial supertrace over
the first factor, placed across the factors. -/
theorem contrR_flipL (T : Ten I K) : contrR p (flipL p T) = crossR p (trL p T) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  funext i j k l
  simp only [contrR_apply, flipL_apply, crossR_apply, trL]
  split_ifs with h
  · congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases zmod_two_cases (p i) with hi | hi <;> rcases zmod_two_cases (p a) with ha | ha <;>
      simp [hi, ha, h11]
  · rfl

omit [Fintype I] in
/-- The exchange of the row indices of `z ⊗ 1`. -/
theorem flipL_leftTen (z : Matrix I I K) : flipL p (leftTen z) = crossL p z := by
  funext i j k l
  simp only [flipL_apply, leftTen_apply, crossL_apply, mul_ite, mul_zero]

omit [Fintype I] in
/-- The exchange of the row indices of `1 ⊗ z`. -/
theorem flipL_rightTen (z : Matrix I I K) : flipL p (rightTen z) = crossR p z := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  funext i j k l
  simp only [flipL_apply, rightTen_apply, crossR_apply, mul_ite, mul_zero]
  by_cases h : j = k
  · subst h
    rw [if_pos rfl, if_pos rfl]
    rcases zmod_two_cases (p i) with hi | hi <;> rcases zmod_two_cases (p j) with hj | hj <;>
      simp [hi, hj, h11]
  · rw [if_neg h, if_neg (Ne.symm h)]

omit [Fintype I] in
/-- The exchange of the factors of `z ⊗ 1`. -/
theorem swap_leftTen (z : Matrix I I K) : swap p (leftTen z) = rightTen z := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  funext i j k l
  simp only [swap_apply, leftTen_apply, rightTen_apply, mul_ite, mul_zero]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, if_pos rfl]
    rcases zmod_two_cases (p i) with hi | hi <;> simp [hi, h11]
  · rw [if_neg h, if_neg h]

omit [Fintype I] in
/-- The exchange of the factors of `1 ⊗ z`. -/
theorem swap_rightTen (z : Matrix I I K) : swap p (rightTen z) = leftTen z := by
  rw [← swap_leftTen p, swap_swap]

/-- The partial supertrace of `z ⊗ 1` over the second factor. -/
theorem trR_leftTen (z : Matrix I I K) :
    trR p (leftTen z) = Matrix.supertrace p (1 : Matrix I I K) • z := by
  funext i j
  simp only [trR, leftTen_apply, if_true, Matrix.smul_apply, smul_eq_mul,
    Matrix.supertrace_apply, Matrix.one_apply_eq, mul_one, Finset.sum_mul]
  rfl

/-- The partial supertrace of `z ⊗ 1` over the first factor. -/
theorem trL_leftTen (z : Matrix I I K) :
    trL p (leftTen z) = Matrix.supertrace p z • (1 : Matrix I I K) := by
  funext k l
  simp only [trL, leftTen_apply, Matrix.smul_apply, smul_eq_mul, Matrix.supertrace_apply,
    Matrix.one_apply]
  split_ifs
  · rw [mul_one]
    rfl
  · simp

/-- The partial supertrace of `1 ⊗ z` over the first factor. -/
theorem trL_rightTen (z : Matrix I I K) :
    trL p (rightTen z) = Matrix.supertrace p (1 : Matrix I I K) • z := by
  funext k l
  simp only [trL, rightTen_apply, if_true, Matrix.smul_apply, smul_eq_mul,
    Matrix.supertrace_apply, Matrix.one_apply_eq, mul_one, Finset.sum_mul]
  rfl

/-- The partial supertrace of `1 ⊗ z` over the second factor. -/
theorem trR_rightTen (z : Matrix I I K) :
    trR p (rightTen z) = Matrix.supertrace p z • (1 : Matrix I I K) := by
  funext i j
  simp only [trR, rightTen_apply, Matrix.smul_apply, smul_eq_mul, Matrix.supertrace_apply,
    Matrix.one_apply]
  split_ifs
  · rw [mul_one]
    rfl
  · simp

/-- The first contraction of `z ⊗ 1`. -/
theorem contrL_leftTen (z : Matrix I I K) : contrL p (leftTen z) = crossL p z := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  funext i j k l
  simp only [contrL_apply, leftTen_apply, crossL_apply, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  split_ifs with h
  · rcases zmod_two_cases (p i) with hi | hi <;> rcases zmod_two_cases (p j) with hj | hj <;>
      rcases zmod_two_cases (p k) with hk | hk <;> simp [hi, hj, hk, h11]
  · rfl

/-- The first contraction of `1 ⊗ z`. -/
theorem contrL_rightTen (z : Matrix I I K) : contrL p (rightTen z) = crossL p z := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  funext i j k l
  simp only [contrL_apply, rightTen_apply, crossL_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  split_ifs with h
  · rcases zmod_two_cases (p i) with hi | hi <;> rcases zmod_two_cases (p j) with hj | hj <;>
      rcases zmod_two_cases (p k) with hk | hk <;> simp [hi, hj, hk, h11]
  · rfl

/-- The second contraction of `z ⊗ 1`. -/
theorem contrR_leftTen (z : Matrix I I K) : contrR p (leftTen z) = crossR p z := by
  funext i j k l
  simp only [contrR_apply, leftTen_apply, crossR_apply, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

/-- The second contraction of `1 ⊗ z`. -/
theorem contrR_rightTen (z : Matrix I I K) : contrR p (rightTen z) = crossR p z := by
  funext i j k l
  simp only [contrR_apply, rightTen_apply, crossR_apply, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

/-- The rung operator kills the tensors `z ⊗ 1`. -/
theorem rungOp_leftTen (z : Matrix I I K) : rungOp p (leftTen z) = 0 := by
  rw [rungOp_apply, ← flipL_swap, swap_leftTen, flipL_leftTen, flipL_rightTen, contrL_leftTen,
    contrR_leftTen]
  abel

/-- The rung operator kills the tensors `1 ⊗ z`. -/
theorem rungOp_rightTen (z : Matrix I I K) : rungOp p (rightTen z) = 0 := by
  rw [rungOp_apply, ← flipL_swap, swap_rightTen, flipL_leftTen, flipL_rightTen, contrL_rightTen,
    contrR_rightTen]
  abel

omit [Fintype I] in
/-- The two tensors of the identity matrix across the factors agree: they are the Casimir tensor
of the general linear Lie superalgebra. -/
theorem crossL_one : crossL p (1 : Matrix I I K) = crossR p 1 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  funext i j k l
  simp only [crossL_apply, crossR_apply, Matrix.one_apply]
  by_cases hil : i = l <;> by_cases hjk : j = k
  · subst hjk
    rw [if_pos hil, if_pos rfl, if_pos rfl, if_pos hil]
    rcases zmod_two_cases (p i) with hi | hi <;> rcases zmod_two_cases (p j) with hj | hj <;>
      simp [hi, hj, h11]
  · rw [if_pos hil, if_neg (Ne.symm hjk), if_neg hjk, mul_zero]
  · rw [if_neg hil, if_pos hjk, if_neg hil, mul_zero]
  · rw [if_neg hil, if_neg hjk]

omit [Fintype I] in
/-- The tensors `1 ⊗ 1` built on the two sides agree. -/
theorem leftTen_one : leftTen (1 : Matrix I I K) = rightTen 1 := by
  funext i j k l
  simp only [leftTen_apply, rightTen_apply, Matrix.one_apply]
  split_ifs <;> rfl

/-- The rung operator on the first tensor of a matrix across the factors. -/
theorem rungOp_crossL (z : Matrix I I K) :
    rungOp p (crossL p z) = leftTen z + rightTen z -
      Matrix.supertrace p (1 : Matrix I I K) • crossL p z -
      Matrix.supertrace p z • crossR p 1 := by
  rw [rungOp_apply, ← flipL_leftTen, flipL_flipL, flipR_flipL, swap_leftTen, contrL_flipL,
    contrR_flipL, trR_leftTen, trL_leftTen, map_smul, map_smul, flipL_leftTen]

/-- The rung operator on the second tensor of a matrix across the factors. -/
theorem rungOp_crossR (z : Matrix I I K) :
    rungOp p (crossR p z) = leftTen z + rightTen z -
      Matrix.supertrace p (1 : Matrix I I K) • crossR p z -
      Matrix.supertrace p z • crossR p 1 := by
  rw [rungOp_apply, ← flipL_rightTen, flipL_flipL, flipR_flipL, swap_rightTen, contrL_flipL,
    contrR_flipL, trR_rightTen, trL_rightTen, map_smul, map_smul, crossL_one, flipL_rightTen]
  abel

/-! ### The symmetric tensor of two matrices -/

/-- The tensor `x ⊗ y` of two matrices. -/
def pureTen (x y : Matrix I I K) : Ten I K :=
  fun i j k l => x i j * y k l

/-- The product `y x` of two matrices with the Koszul signs of the exchange of `x` and `y`: for
homogeneous matrices it is `(-1)^(|x| |y|) y x`. -/
def twist (y x : Matrix I I K) : Matrix I I K :=
  fun i l => ∑ a, sign K ((p i + p a) * (p a + p l)) * (y i a * x a l)

/-- The symmetric tensor `x ⊗ y + (-1)^(|x| |y|) y ⊗ x` of two matrices. -/
def symTen (x y : Matrix I I K) : Ten I K :=
  pureTen x y + swap p (pureTen x y)

omit [Fintype I] [DecidableEq I] in
/-- The coefficients of `x ⊗ y`. -/
theorem pureTen_apply (x y : Matrix I I K) (i j k l : I) : pureTen x y i j k l = x i j * y k l :=
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The symmetric tensor is fixed by the exchange of the factors. -/
theorem swap_symTen (x y : Matrix I I K) : swap p (symTen p x y) = symTen p x y := by
  rw [symTen, map_add, swap_swap, add_comm]

omit [Fintype I] [DecidableEq I] in
/-- On a symmetric tensor the two exchanges of indices agree. -/
theorem flipR_symTen (x y : Matrix I I K) : flipR p (symTen p x y) = flipL p (symTen p x y) := by
  rw [← flipL_swap, swap_symTen]

/-- The second contraction of `x ⊗ y` is the product `x y` across the factors. -/
theorem contrR_pureTen (x y : Matrix I I K) : contrR p (pureTen x y) = crossR p (x * y) := by
  funext i j k l
  simp only [contrR_apply, pureTen_apply, crossR_apply, Matrix.mul_apply]

/-- The second contraction of the exchanged tensor `± y ⊗ x` is the twisted product across the
factors. -/
theorem contrR_swap_pureTen (x y : Matrix I I K) :
    contrR p (swap p (pureTen x y)) = crossR p (twist p y x) := by
  funext i j k l
  simp only [contrR_apply, swap_apply, pureTen_apply, crossR_apply, twist]
  split_ifs with h
  · congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  · rfl

/-- The first contraction of `x ⊗ y` is the twisted product across the factors. -/
theorem contrL_pureTen (x y : Matrix I I K) :
    contrL p (pureTen x y) = crossL p (twist p y x) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  funext i j k l
  simp only [contrL_apply, pureTen_apply, crossL_apply, twist]
  split_ifs with h
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases zmod_two_cases (p i) with hi | hi <;> rcases zmod_two_cases (p j) with hj | hj <;>
      rcases zmod_two_cases (p k) with hk | hk <;> rcases zmod_two_cases (p b) with hb | hb <;>
      simp [hi, hj, hk, hb, h11, mul_comm]
  · rfl

/-- The first contraction of the exchanged tensor `± y ⊗ x` is the product `x y` across the
factors. -/
theorem contrL_swap_pureTen (x y : Matrix I I K) :
    contrL p (swap p (pureTen x y)) = crossL p (x * y) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  funext i j k l
  simp only [contrL_apply, swap_apply, pureTen_apply, crossL_apply, Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases zmod_two_cases (p i) with hi | hi <;> rcases zmod_two_cases (p j) with hj | hj <;>
      rcases zmod_two_cases (p k) with hk | hk <;> rcases zmod_two_cases (p b) with hb | hb <;>
      simp [hi, hj, hk, hb, h11, mul_comm]
  · rfl

omit [DecidableEq I] in
/-- The partial supertrace of `x ⊗ y` over the first factor. -/
theorem trL_pureTen (x y : Matrix I I K) : trL p (pureTen x y) = Matrix.supertrace p x • y := by
  funext k l
  simp only [trL, pureTen_apply, Matrix.smul_apply, smul_eq_mul, Matrix.supertrace_apply,
    Finset.sum_mul, mul_assoc]
  rfl

omit [DecidableEq I] in
/-- The partial supertrace of `x ⊗ y` over the second factor. -/
theorem trR_pureTen (x y : Matrix I I K) : trR p (pureTen x y) = Matrix.supertrace p y • x := by
  funext i j
  simp only [trR, pureTen_apply, Matrix.smul_apply, smul_eq_mul, Matrix.supertrace_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by rw [sign]; ring

omit [DecidableEq I] in
/-- The partial supertrace of the exchanged tensor `± y ⊗ x` over the first factor. -/
theorem trL_swap_pureTen (x y : Matrix I I K) :
    trL p (swap p (pureTen x y)) = Matrix.supertrace p y • x := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  funext k l
  simp only [trL, swap_apply, pureTen_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.supertrace_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases zmod_two_cases (p a) with ha | ha <;> simp [ha, h11, mul_comm, ZMod.val_one]

omit [DecidableEq I] in
/-- The partial supertrace of the exchanged tensor `± y ⊗ x` over the second factor. -/
theorem trR_swap_pureTen (x y : Matrix I I K) :
    trR p (swap p (pureTen x y)) = Matrix.supertrace p x • y := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  funext i j
  simp only [trR, swap_apply, pureTen_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.supertrace_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases zmod_two_cases (p b) with hb | hb <;> simp [hb, h11, ZMod.val_one]

omit [DecidableEq I] in
/-- The twisted product has the supertrace of the product. -/
theorem supertrace_twist (x y : Matrix I I K) :
    Matrix.supertrace p (twist p y x) = Matrix.supertrace p (x * y) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [Matrix.supertrace_apply, twist, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  rcases zmod_two_cases (p i) with hi | hi <;> rcases zmod_two_cases (p a) with ha | ha <;>
    simp [hi, ha, h11, mul_comm, ZMod.val_one]

/-- The rung operator on a symmetric tensor. -/
theorem rungOp_symTen (x y : Matrix I I K) :
    rungOp p (symTen p x y) = (2 : K) • flipL p (symTen p x y) -
      crossL p (x * y + twist p y x) - crossR p (x * y + twist p y x) := by
  rw [rungOp_apply, flipR_symTen]
  have h1 : contrL p (symTen p x y) = crossL p (x * y + twist p y x) := by
    rw [symTen, map_add, contrL_pureTen, contrL_swap_pureTen, map_add, add_comm]
  have h2 : contrR p (symTen p x y) = crossR p (x * y + twist p y x) := by
    rw [symTen, map_add, contrR_pureTen, contrR_swap_pureTen, map_add]
  rw [h1, h2, two_smul]

/-- The rung operator on the exchange of the row indices of a symmetric tensor of two matrices
of supertrace zero. -/
theorem rungOp_flipL_symTen {x y : Matrix I I K} (hx : Matrix.supertrace p x = 0)
    (hy : Matrix.supertrace p y = 0) :
    rungOp p (flipL p (symTen p x y)) = (2 : K) • symTen p x y := by
  have h1 : trR p (symTen p x y) = 0 := by
    funext i j
    have e1 := congrFun (congrFun (trR_pureTen p x y) i) j
    have e2 := congrFun (congrFun (trR_swap_pureTen p x y) i) j
    simp only [trR, symTen, Pi.add_apply, mul_add, Finset.sum_add_distrib] at e1 e2 ⊢
    rw [e1, e2, hx, hy]
    simp
  have h2 : trL p (symTen p x y) = 0 := by
    funext k l
    have e1 := congrFun (congrFun (trL_pureTen p x y) k) l
    have e2 := congrFun (congrFun (trL_swap_pureTen p x y) k) l
    simp only [trL, symTen, Pi.add_apply, mul_add, Finset.sum_add_distrib] at e1 e2 ⊢
    rw [e1, e2, hx, hy]
    simp
  rw [rungOp_apply, flipL_flipL, flipR_flipL, swap_symTen, contrL_flipL, contrR_flipL, h1, h2,
    map_zero, map_zero, two_smul, sub_zero, sub_zero]

/-- **The cubic relation for the rung operator of the general linear Lie superalgebra.** For two
matrices `x`, `y` of supertrace zero and the superdimension `δ = str 1`,
`(H³ + δ H² - 4 H - 4 δ) (x ⊗ y ± y ⊗ x) = -8 str (x y) (δ Ω - 1 ⊗ 1)`, where `Ω` is the Casimir
tensor, the identity matrix placed across the factors. -/
theorem rungOp_cubic {x y : Matrix I I K} (hx : Matrix.supertrace p x = 0)
    (hy : Matrix.supertrace p y = 0) :
    (rungOp p ^ 3 + Matrix.supertrace p (1 : Matrix I I K) • rungOp p ^ 2 - (4 : K) • rungOp p -
        (4 * Matrix.supertrace p (1 : Matrix I I K)) • 1 : Module.End K (Ten I K))
      (symTen p x y) =
    (-8 * Matrix.supertrace p (x * y)) •
      (Matrix.supertrace p (1 : Matrix I I K) • crossR p (1 : Matrix I I K) - leftTen 1) := by
  have h1 := rungOp_symTen p x y
  have h2 := rungOp_flipL_symTen p hx hy
  have hc : Matrix.supertrace p (x * y + twist p y x) = 2 * Matrix.supertrace p (x * y) := by
    rw [map_add, supertrace_twist, two_mul]
  have h3 := rungOp_crossL p (x * y + twist p y x)
  have h4 := rungOp_crossR p (x * y + twist p y x)
  have h5 := rungOp_leftTen p (x * y + twist p y x)
  have h6 := rungOp_rightTen p (x * y + twist p y x)
  have h7 := rungOp_crossR p (1 : Matrix I I K)
  rw [hc] at h3 h4
  rw [← leftTen_one] at h7
  generalize x * y + twist p y x = c at h1 h3 h4 h5 h6
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, pow_succ, pow_zero,
    one_mul, Module.End.mul_apply, Module.End.one_apply, h1, h2, h3, h4, h5, h6, h7,
    LinearMap.map_sub, LinearMap.map_add, LinearMap.map_smul, add_zero]
  module

end LieSuper.GlTensor
