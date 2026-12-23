/-
A weak quasi-Hopf algebra with a truncated tensor product on the product of a line and the
algebra of two by two matrices.
-/
import Canon.Hopf.QuasiRibbon
import Canon.Lemmas.Hopf.TensorSwap
import Canon.RingTheory.HopfAlgebra.QuasiHopf.Reassociator
import Mathlib.Data.Matrix.Basis

/-!
# A truncated tensor product on `k × M₂(k)`

Let `H` be the product of a line with unit `P` and the algebra of two by two matrices with
matrix units `E a b`. Its representations are sums of the one-dimensional representation `ε`
and the two-dimensional representation `V`. The coproduct

`Δ(ξ) = ε(ξ) (P ⊗ P + E₀₀ ⊗ E₁₁) + P ⊗ (1 - P) ξ + (1 - P) ξ ⊗ P`

is multiplicative and does not preserve the unit: `Δ(1)` acts on `V ⊗ V` as the projection to
the line of `e₀ ⊗ e₁`, on which `H` acts through `ε`. This file proves the laws of a weak
quasi-triangular quasi-Hopf algebra for `Δ` with the associator `truncAssoc`, the R-element
`truncR` and the antipode `(S, α, β)`, where `S` is the transposition and `α = β = P + E₀₁`:
`Hopf.IsTruncatedUnits.isReassociator`, `Hopf.IsTruncatedUnits.hexagon_fst`,
`Hopf.IsTruncatedUnits.hexagon_snd`. The Drinfel'd element is `1`
(`Hopf.IsTruncatedUnits.quasiDrinfeldElement_eq`).

The laws are proved for an algebra `H` with elements `P` and `E a b` which multiply as in
`k × M₂(k)` and span `H` (`Hopf.IsTruncatedUnits`); `Hopf.isTruncatedUnits_prod` gives
`k × M₂(k)` itself.
-/

open TensorProduct

namespace Hopf

universe u v

set_option linter.unusedSimpArgs false

section Units

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Algebra k H]

/-- `IsTruncatedUnits ε S P E` says that the algebra `H` is the product of a line with unit
`P` and an algebra of two by two matrices with matrix units `E a b`, that the character `ε`
is the projection to the line and that the anti-automorphism `S` fixes `P` and transposes the
matrices. -/
structure IsTruncatedUnits (ε : H →ₐ[k] k) (S : H →ₗ[k] H) (P : H) (E : Fin 2 → Fin 2 → H) :
    Prop where
  /-- `P` is an idempotent. -/
  one_mul_one : P * P = P
  /-- `P` annihilates the matrices from the left. -/
  one_mul_mat (a b : Fin 2) : P * E a b = 0
  /-- `P` annihilates the matrices from the right. -/
  mat_mul_one (a b : Fin 2) : E a b * P = 0
  /-- The `E a b` multiply as matrix units. -/
  mat_mul_mat (a b c d : Fin 2) : E a b * E c d = if b = c then E a d else 0
  /-- The unit of `H` is `P + E₀₀ + E₁₁`. -/
  one_add_mat : P + E 0 0 + E 1 1 = 1
  /-- `ε(P) = 1`. -/
  counit_one : ε P = 1
  /-- `ε` vanishes on the matrices. -/
  counit_mat (a b : Fin 2) : ε (E a b) = 0
  /-- `S(P) = P`. -/
  antipode_one : S P = P
  /-- `S` transposes the matrices. -/
  antipode_mat (a b : Fin 2) : S (E a b) = E b a
  /-- `S` reverses products. -/
  antipode_mul (x y : H) : S (x * y) = S y * S x
  /-- `S` is bijective. -/
  antipode_bijective : Function.Bijective S
  /-- `P` and the matrix units span `H`. -/
  induction {Q : H → Prop} : Q P → (∀ a b, Q (E a b)) → (∀ x y, Q x → Q y → Q (x + y)) →
    (∀ (c : k) x, Q x → Q (c • x)) → ∀ x, Q x

variable (ε : H →ₐ[k] k) (P : H) (E : Fin 2 → Fin 2 → H)

/-- The truncated coproduct as a linear map:
`Δ(ξ) = ε(ξ) (P ⊗ P + E₀₀ ⊗ E₁₁) + P ⊗ (1 - P) ξ + (1 - P) ξ ⊗ P`, where `1 - P` is
`E₀₀ + E₁₁`. -/
noncomputable def truncComulLin : H →ₗ[k] H ⊗[k] H :=
  ε.toLinearMap.smulRight (P ⊗ₜ[k] P + E 0 0 ⊗ₜ[k] E 1 1) +
    (TensorProduct.mk k H H P) ∘ₗ LinearMap.mulLeft k (E 0 0 + E 1 1) +
    ((TensorProduct.mk k H H).flip P) ∘ₗ LinearMap.mulLeft k (E 0 0 + E 1 1)

variable (k) in
/-- The R-element `P ⊗ 1 + (1 - P) ⊗ P + E₁₀ ⊗ E₀₁`, written in the basis. -/
def truncR : H ⊗[k] H :=
  P ⊗ₜ[k] P + P ⊗ₜ[k] E 0 0 + P ⊗ₜ[k] E 1 1 + E 0 0 ⊗ₜ[k] P + E 1 1 ⊗ₜ[k] P +
    E 1 0 ⊗ₜ[k] E 0 1

variable (k) in
/-- The quasi-inverse `P ⊗ 1 + (1 - P) ⊗ P + E₀₁ ⊗ E₁₀` of the R-element. -/
def truncRInv : H ⊗[k] H :=
  P ⊗ₜ[k] P + P ⊗ₜ[k] E 0 0 + P ⊗ₜ[k] E 1 1 + E 0 0 ⊗ₜ[k] P + E 1 1 ⊗ₜ[k] P +
    E 0 1 ⊗ₜ[k] E 1 0

variable (k) in
/-- The associator: the common part of `(Δ ⊗ id)Δ(1)` and `(id ⊗ Δ)Δ(1)`, and the element
`∑ₐ Eₐ₀ ⊗ E₀₁ ⊗ E₁ₐ` of the triple tensor power of the matrices. -/
def truncAssoc : (H ⊗[k] H) ⊗[k] H :=
  (P ⊗ₜ[k] P) ⊗ₜ[k] P + (P ⊗ₜ[k] P) ⊗ₜ[k] E 0 0 + (P ⊗ₜ[k] P) ⊗ₜ[k] E 1 1 +
    (P ⊗ₜ[k] E 0 0) ⊗ₜ[k] P + (P ⊗ₜ[k] E 1 1) ⊗ₜ[k] P + (E 0 0 ⊗ₜ[k] P) ⊗ₜ[k] P +
    (E 1 1 ⊗ₜ[k] P) ⊗ₜ[k] P + (P ⊗ₜ[k] E 0 0) ⊗ₜ[k] E 1 1 + (E 0 0 ⊗ₜ[k] P) ⊗ₜ[k] E 1 1 +
    (E 0 0 ⊗ₜ[k] E 1 1) ⊗ₜ[k] P + (E 0 0 ⊗ₜ[k] E 0 1) ⊗ₜ[k] E 1 0 +
    (E 1 0 ⊗ₜ[k] E 0 1) ⊗ₜ[k] E 1 1

variable (k) in
/-- The quasi-inverse of the associator, with `∑ₐ E₀ₐ ⊗ E₁₀ ⊗ Eₐ₁` in the triple tensor power
of the matrices. -/
def truncAssocInv : (H ⊗[k] H) ⊗[k] H :=
  (P ⊗ₜ[k] P) ⊗ₜ[k] P + (P ⊗ₜ[k] P) ⊗ₜ[k] E 0 0 + (P ⊗ₜ[k] P) ⊗ₜ[k] E 1 1 +
    (P ⊗ₜ[k] E 0 0) ⊗ₜ[k] P + (P ⊗ₜ[k] E 1 1) ⊗ₜ[k] P + (E 0 0 ⊗ₜ[k] P) ⊗ₜ[k] P +
    (E 1 1 ⊗ₜ[k] P) ⊗ₜ[k] P + (P ⊗ₜ[k] E 0 0) ⊗ₜ[k] E 1 1 + (E 0 0 ⊗ₜ[k] P) ⊗ₜ[k] E 1 1 +
    (E 0 0 ⊗ₜ[k] E 1 1) ⊗ₜ[k] P + (E 0 0 ⊗ₜ[k] E 1 0) ⊗ₜ[k] E 0 1 +
    (E 0 1 ⊗ₜ[k] E 1 0) ⊗ₜ[k] E 1 1

/-- The associator with its legs permuted cyclically, `φ₃₁₂`. -/
theorem truncAssoc_swap (P : H) (E : Fin 2 → Fin 2 → H) :
    swapLast k H (swapFirst k H (truncAssoc k P E)) =
      (P ⊗ₜ[k] P) ⊗ₜ[k] P + (P ⊗ₜ[k] E 0 0) ⊗ₜ[k] P + (P ⊗ₜ[k] E 1 1) ⊗ₜ[k] P +
      (E 0 0 ⊗ₜ[k] P) ⊗ₜ[k] P + (E 1 1 ⊗ₜ[k] P) ⊗ₜ[k] P + (P ⊗ₜ[k] P) ⊗ₜ[k] E 0 0 +
      (P ⊗ₜ[k] P) ⊗ₜ[k] E 1 1 + (E 0 0 ⊗ₜ[k] E 1 1) ⊗ₜ[k] P + (P ⊗ₜ[k] E 1 1) ⊗ₜ[k] E 0 0 +
      (E 1 1 ⊗ₜ[k] P) ⊗ₜ[k] E 0 0 + (E 0 1 ⊗ₜ[k] E 1 0) ⊗ₜ[k] E 0 0 +
      (E 0 1 ⊗ₜ[k] E 1 1) ⊗ₜ[k] E 1 0 := by
  simp only [truncAssoc, map_add, swapFirst_tmul, swapLast_tmul]

/-- The R-element in the first and third legs, `R₁₃`. -/
theorem truncR_fst_trd (P : H) (E : Fin 2 → Fin 2 → H) :
    Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
      (AlgHom.id k H) (truncR k P E) =
      (P ⊗ₜ[k] (1 : H)) ⊗ₜ[k] P + (P ⊗ₜ[k] (1 : H)) ⊗ₜ[k] E 0 0 + (P ⊗ₜ[k] (1 : H)) ⊗ₜ[k] E 1 1 +
      (E 0 0 ⊗ₜ[k] (1 : H)) ⊗ₜ[k] P + (E 1 1 ⊗ₜ[k] (1 : H)) ⊗ₜ[k] P +
      (E 1 0 ⊗ₜ[k] (1 : H)) ⊗ₜ[k] E 0 1 := by
  simp only [truncR, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.includeLeft_apply, AlgHom.coe_id, id_eq]

/-- The quasi-inverse of the associator with its last two legs exchanged, `ϕ₁₃₂`. -/
theorem truncAssocInv_swapLast (P : H) (E : Fin 2 → Fin 2 → H) :
    swapLast k H (truncAssocInv k P E) =
      (P ⊗ₜ[k] P) ⊗ₜ[k] P + (P ⊗ₜ[k] E 0 0) ⊗ₜ[k] P + (P ⊗ₜ[k] E 1 1) ⊗ₜ[k] P +
      (P ⊗ₜ[k] P) ⊗ₜ[k] E 0 0 + (P ⊗ₜ[k] P) ⊗ₜ[k] E 1 1 + (E 0 0 ⊗ₜ[k] P) ⊗ₜ[k] P +
      (E 1 1 ⊗ₜ[k] P) ⊗ₜ[k] P + (P ⊗ₜ[k] E 1 1) ⊗ₜ[k] E 0 0 + (E 0 0 ⊗ₜ[k] E 1 1) ⊗ₜ[k] P +
      (E 0 0 ⊗ₜ[k] P) ⊗ₜ[k] E 1 1 + (E 0 0 ⊗ₜ[k] E 0 1) ⊗ₜ[k] E 1 0 +
      (E 0 1 ⊗ₜ[k] E 1 1) ⊗ₜ[k] E 1 0 := by
  simp only [truncAssocInv, map_add, swapLast_tmul]

/-- The R-element in the last two legs, `R₂₃`. -/
theorem truncR_snd_trd (P : H) (E : Fin 2 → Fin 2 → H) :
    Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
      (AlgHom.id k H) (truncR k P E) =
      ((1 : H) ⊗ₜ[k] P) ⊗ₜ[k] P + ((1 : H) ⊗ₜ[k] P) ⊗ₜ[k] E 0 0 + ((1 : H) ⊗ₜ[k] P) ⊗ₜ[k] E 1 1 +
      ((1 : H) ⊗ₜ[k] E 0 0) ⊗ₜ[k] P + ((1 : H) ⊗ₜ[k] E 1 1) ⊗ₜ[k] P +
      ((1 : H) ⊗ₜ[k] E 1 0) ⊗ₜ[k] E 0 1 := by
  simp only [truncR, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.includeRight_apply, AlgHom.coe_id, id_eq]

/-- The quasi-inverse of the associator with its legs permuted cyclically, `ϕ₂₃₁`. -/
theorem truncAssocInv_swap (P : H) (E : Fin 2 → Fin 2 → H) :
    swapFirst k H (swapLast k H (truncAssocInv k P E)) =
      (P ⊗ₜ[k] P) ⊗ₜ[k] P + (E 0 0 ⊗ₜ[k] P) ⊗ₜ[k] P + (E 1 1 ⊗ₜ[k] P) ⊗ₜ[k] P +
      (P ⊗ₜ[k] P) ⊗ₜ[k] E 0 0 + (P ⊗ₜ[k] P) ⊗ₜ[k] E 1 1 + (P ⊗ₜ[k] E 0 0) ⊗ₜ[k] P +
      (P ⊗ₜ[k] E 1 1) ⊗ₜ[k] P + (E 1 1 ⊗ₜ[k] P) ⊗ₜ[k] E 0 0 + (E 1 1 ⊗ₜ[k] E 0 0) ⊗ₜ[k] P +
      (P ⊗ₜ[k] E 0 0) ⊗ₜ[k] E 1 1 + (E 0 1 ⊗ₜ[k] E 0 0) ⊗ₜ[k] E 1 0 +
      (E 1 1 ⊗ₜ[k] E 0 1) ⊗ₜ[k] E 1 0 := by
  simp only [truncAssocInv, map_add, swapFirst_tmul, swapLast_tmul]

/-- The associator with its first two legs exchanged, `φ₂₁₃`. -/
theorem truncAssoc_swapFirst (P : H) (E : Fin 2 → Fin 2 → H) :
    swapFirst k H (truncAssoc k P E) =
      (P ⊗ₜ[k] P) ⊗ₜ[k] P + (P ⊗ₜ[k] P) ⊗ₜ[k] E 0 0 + (P ⊗ₜ[k] P) ⊗ₜ[k] E 1 1 +
      (E 0 0 ⊗ₜ[k] P) ⊗ₜ[k] P + (E 1 1 ⊗ₜ[k] P) ⊗ₜ[k] P + (P ⊗ₜ[k] E 0 0) ⊗ₜ[k] P +
      (P ⊗ₜ[k] E 1 1) ⊗ₜ[k] P + (E 0 0 ⊗ₜ[k] P) ⊗ₜ[k] E 1 1 + (P ⊗ₜ[k] E 0 0) ⊗ₜ[k] E 1 1 +
      (E 1 1 ⊗ₜ[k] E 0 0) ⊗ₜ[k] P + (E 0 1 ⊗ₜ[k] E 0 0) ⊗ₜ[k] E 1 0 +
      (E 0 1 ⊗ₜ[k] E 1 0) ⊗ₜ[k] E 1 1 := by
  simp only [truncAssoc, map_add, swapFirst_tmul]

variable {ε P E} {S : H →ₗ[k] H}

/-- The unit of `H` in the basis. -/
theorem IsTruncatedUnits.one_eq (h : IsTruncatedUnits ε S P E) : (1 : H) = P + E 0 0 + E 1 1 :=
  h.one_add_mat.symm

/-- A property of `P` and the four matrix units which passes to sums and scalar multiples
holds for every element of `H`. -/
theorem IsTruncatedUnits.induction' (h : IsTruncatedUnits ε S P E) {Q : H → Prop} (hP : Q P)
    (h00 : Q (E 0 0)) (h01 : Q (E 0 1)) (h10 : Q (E 1 0)) (h11 : Q (E 1 1))
    (hadd : ∀ x y, Q x → Q y → Q (x + y)) (hsmul : ∀ (c : k) x, Q x → Q (c • x)) (x : H) :
    Q x :=
  h.induction hP (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨h00, h01⟩,
    Fin.forall_fin_two.2 ⟨h10, h11⟩⟩) hadd hsmul x

/-- `Δ(P) = P ⊗ P + E₀₀ ⊗ E₁₁`. -/
theorem IsTruncatedUnits.comulLin_one (h : IsTruncatedUnits ε S P E) :
    truncComulLin ε P E P = P ⊗ₜ[k] P + E 0 0 ⊗ₜ[k] E 1 1 := by
  simp [truncComulLin, h.counit_one, h.mat_mul_one, add_mul]

/-- `Δ(E a b) = P ⊗ E a b + E a b ⊗ P`. -/
theorem IsTruncatedUnits.comulLin_mat (h : IsTruncatedUnits ε S P E) (a b : Fin 2) :
    truncComulLin ε P E (E a b) = P ⊗ₜ[k] E a b + E a b ⊗ₜ[k] P := by
  fin_cases a <;> simp [truncComulLin, h.counit_mat, h.mat_mul_mat, add_mul]

/-- `Δ(1) = P ⊗ 1 + (1 - P) ⊗ P + E₀₀ ⊗ E₁₁`, written in the basis. -/
theorem IsTruncatedUnits.comulLin_unit (h : IsTruncatedUnits ε S P E) :
    truncComulLin ε P E 1 = P ⊗ₜ[k] P + P ⊗ₜ[k] E 0 0 + P ⊗ₜ[k] E 1 1 + E 0 0 ⊗ₜ[k] P +
      E 1 1 ⊗ₜ[k] P + E 0 0 ⊗ₜ[k] E 1 1 := by
  rw [h.one_eq, map_add, map_add, h.comulLin_one, h.comulLin_mat, h.comulLin_mat]
  abel

private theorem mul_add_four (a b c : H ⊗[k] (H ⊗[k] (H ⊗[k] H))) :
    a * (b + c) = a * b + a * c :=
  Distrib.left_distrib a b c

private theorem add_mul_four (a b c : H ⊗[k] (H ⊗[k] (H ⊗[k] H))) :
    (a + b) * c = a * c + b * c :=
  Distrib.right_distrib a b c

private theorem tmul_mul_tmul_four (a b : H) (x y : H ⊗[k] (H ⊗[k] H)) :
    a ⊗ₜ[k] x * b ⊗ₜ[k] y = (a * b) ⊗ₜ[k] (x * y) :=
  Algebra.TensorProduct.tmul_mul_tmul a b x y

/-- The truncated coproduct is multiplicative. -/
theorem IsTruncatedUnits.comulLin_mul (h : IsTruncatedUnits ε S P E) (x y : H) :
    truncComulLin ε P E (x * y) = truncComulLin ε P E x * truncComulLin ε P E y := by
  refine h.induction (Q := fun x => ∀ y, truncComulLin ε P E (x * y) =
    truncComulLin ε P E x * truncComulLin ε P E y) ?_ ?_ ?_ ?_ x y
  · refine h.induction ?_ ?_ ?_ ?_
    · simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
        h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
        truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
        Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
        TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero,
        zero_add, mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq,
        reduceIte, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
        TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul,
        mulInsertThree_tmul, LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one,
        LinearEquiv.coe_coe, one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul,
        AlgHom.toLinearMap_apply, LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply,
        mul_add_four, add_mul_four, tmul_mul_tmul_four]
    · intro a b
      simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
        h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
        truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
        Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
        TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero,
        zero_add, mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq,
        reduceIte, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
        TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul,
        mulInsertThree_tmul, LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one,
        LinearEquiv.coe_coe, one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul,
        AlgHom.toLinearMap_apply, LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply,
        mul_add_four, add_mul_four, tmul_mul_tmul_four]
    · intro x y hx hy
      rw [mul_add, map_add, map_add, hx, hy, mul_add]
    · intro c x hx
      rw [mul_smul_comm, map_smul, map_smul, hx, mul_smul_comm]
  · intro a b
    refine h.induction ?_ ?_ ?_ ?_
    · simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
        h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
        truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
        Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
        TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero,
        zero_add, mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq,
        reduceIte, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
        TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul,
        mulInsertThree_tmul, LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one,
        LinearEquiv.coe_coe, one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul,
        AlgHom.toLinearMap_apply, LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply,
        mul_add_four, add_mul_four, tmul_mul_tmul_four]
    · intro c d
      by_cases hbc : b = c
      · subst hbc
        simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
          h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
          truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
          Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
          TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero,
          zero_add, mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq,
          reduceIte, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
          TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul,
          mulInsertThree_tmul, LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero,
          zero_ne_one, LinearEquiv.coe_coe, one_smul, zero_smul, TensorProduct.lid_tmul,
          TensorProduct.rid_tmul, AlgHom.toLinearMap_apply, LinearMap.comp_apply,
          LinearMap.coe_comp, Function.comp_apply, mul_add_four, add_mul_four, tmul_mul_tmul_four]
      · simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
          h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
          truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
          Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
          TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero,
          zero_add, mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq,
          reduceIte, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
          TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul,
          mulInsertThree_tmul, LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero,
          zero_ne_one, LinearEquiv.coe_coe, one_smul, zero_smul, TensorProduct.lid_tmul,
          TensorProduct.rid_tmul, AlgHom.toLinearMap_apply, LinearMap.comp_apply,
          LinearMap.coe_comp, Function.comp_apply, mul_add_four, add_mul_four, tmul_mul_tmul_four]
        simp [hbc]
    · intro x y hx hy
      rw [mul_add, map_add, map_add, hx, hy, mul_add]
    · intro c x hx
      rw [mul_smul_comm, map_smul, map_smul, hx, mul_smul_comm]
  · intro x y hx hy z
    rw [add_mul, map_add, map_add, hx, hy, add_mul]
  · intro c x hx z
    rw [smul_mul_assoc, map_smul, map_smul, hx, smul_mul_assoc]

/-- The truncated coproduct: the multiplicative map
`Δ(ξ) = ε(ξ) (P ⊗ P + E₀₀ ⊗ E₁₁) + P ⊗ (1 - P) ξ + (1 - P) ξ ⊗ P`. -/
noncomputable def IsTruncatedUnits.comul (h : IsTruncatedUnits ε S P E) : H →ₙₐ[k] H ⊗[k] H where
  toFun := truncComulLin ε P E
  map_smul' := (truncComulLin ε P E).map_smul
  map_zero' := (truncComulLin ε P E).map_zero
  map_add' := (truncComulLin ε P E).map_add
  map_mul' := h.comulLin_mul

/-- The truncated coproduct is the linear map `truncComulLin` on elements. -/
theorem IsTruncatedUnits.comul_apply (h : IsTruncatedUnits ε S P E) (x : H) :
    h.comul x = truncComulLin ε P E x := rfl

/-- The truncated coproduct is the linear map `truncComulLin`. -/
theorem IsTruncatedUnits.comul_coe (h : IsTruncatedUnits ε S P E) :
    (h.comul : H →ₗ[k] H ⊗[k] H) = truncComulLin ε P E := rfl

/-- `R R⁻¹ = Δ'(1)`. -/
theorem IsTruncatedUnits.rMatrix_mul_rMatrixInv (h : IsTruncatedUnits ε S P E) :
    truncR k P E * truncRInv k P E = TensorProduct.comm k H H (h.comul 1) := by
  rw [h.comul_apply]
  simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
    h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
    truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
    TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
    TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul, mulInsertThree_tmul,
    LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one, LinearEquiv.coe_coe,
    one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
    LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply, mul_add_four, add_mul_four,
    tmul_mul_tmul_four]
  abel

/-- `R⁻¹ R = Δ(1)`. -/
theorem IsTruncatedUnits.rMatrixInv_mul_rMatrix (h : IsTruncatedUnits ε S P E) :
    truncRInv k P E * truncR k P E = h.comul 1 := by
  rw [h.comul_apply]
  simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
    h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
    truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
    TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
    TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul, mulInsertThree_tmul,
    LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one, LinearEquiv.coe_coe,
    one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
    LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply, mul_add_four, add_mul_four,
    tmul_mul_tmul_four]

/-- `ϕ φ ϕ = ϕ`. -/
theorem IsTruncatedUnits.assocInv_mul_assoc_mul (h : IsTruncatedUnits ε S P E) :
    truncAssocInv k P E * truncAssoc k P E * truncAssocInv k P E = truncAssocInv k P E := by
  simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
    h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
    truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
    TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
    TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul, mulInsertThree_tmul,
    LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one, LinearEquiv.coe_coe,
    one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
    LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply, mul_add_four, add_mul_four,
    tmul_mul_tmul_four]

/-- The pentagon relation for the associator. -/
theorem IsTruncatedUnits.pentagon (h : IsTruncatedUnits ε S P E) :
    ((h.comul : H →ₗ[k] H ⊗[k] H).lTensor H).lTensor H
          (TensorProduct.assoc k H H H (truncAssoc k P E)) *
        TensorProduct.assoc k H H (H ⊗[k] H) ((h.comul : H →ₗ[k] H ⊗[k] H).rTensor (H ⊗[k] H)
          (TensorProduct.assoc k H H H (truncAssoc k P E))) =
      (1 : H) ⊗ₜ[k] (TensorProduct.assoc k H H H (truncAssoc k P E)) *
          (TensorProduct.assoc k H H H).toLinearMap.lTensor H
            (((h.comul : H →ₗ[k] H ⊗[k] H).rTensor H).lTensor H
              (TensorProduct.assoc k H H H (truncAssoc k P E))) *
        (TensorProduct.assoc k H H H).toLinearMap.lTensor H
          (TensorProduct.assoc k H (H ⊗[k] H) H
            ((TensorProduct.assoc k H H H (truncAssoc k P E)) ⊗ₜ[k] (1 : H))) := by
  rw [h.comul_coe]
  simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
    h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
    truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
    TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
    TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul, mulInsertThree_tmul,
    LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one, LinearEquiv.coe_coe,
    one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
    LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply, mul_add_four, add_mul_four,
    tmul_mul_tmul_four]
  abel

/-- The associator is a re-associator for the truncated coproduct. -/
theorem IsTruncatedUnits.isReassociator (h : IsTruncatedUnits ε S P E) :
    h.comul.IsReassociator ε (TensorProduct.assoc k H H H (truncAssoc k P E))
      (TensorProduct.assoc k H H H (truncAssocInv k P E)) where
  counit_comul ξ := by
    rw [h.comul_apply]
    refine h.induction (Q := fun ξ => TensorProduct.lid k H
      (ε.toLinearMap.rTensor H (truncComulLin ε P E ξ)) = ξ) ?_ ?_ ?_ ?_ ξ
    · simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
        h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
        truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
        Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
        TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero,
        zero_add, mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq,
        reduceIte, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
        TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul,
        mulInsertThree_tmul, LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one,
        LinearEquiv.coe_coe, one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul,
        AlgHom.toLinearMap_apply, LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply,
        mul_add_four, add_mul_four, tmul_mul_tmul_four]
    · intro a b
      simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
        h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
        truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
        Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
        TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero,
        zero_add, mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq,
        reduceIte, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
        TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul,
        mulInsertThree_tmul, LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one,
        LinearEquiv.coe_coe, one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul,
        AlgHom.toLinearMap_apply, LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply,
        mul_add_four, add_mul_four, tmul_mul_tmul_four]
    · intro x y hx hy
      simp only [map_add, hx, hy]
    · intro c x hx
      simp only [map_smul, hx]
  comul_counit ξ := by
    rw [h.comul_apply]
    refine h.induction (Q := fun ξ => TensorProduct.rid k H
      (ε.toLinearMap.lTensor H (truncComulLin ε P E ξ)) = ξ) ?_ ?_ ?_ ?_ ξ
    · simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
        h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
        truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
        Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
        TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero,
        zero_add, mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq,
        reduceIte, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
        TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul,
        mulInsertThree_tmul, LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one,
        LinearEquiv.coe_coe, one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul,
        AlgHom.toLinearMap_apply, LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply,
        mul_add_four, add_mul_four, tmul_mul_tmul_four]
    · intro a b
      simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
        h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
        truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
        Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
        TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero,
        zero_add, mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq,
        reduceIte, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
        TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul,
        mulInsertThree_tmul, LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one,
        LinearEquiv.coe_coe, one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul,
        AlgHom.toLinearMap_apply, LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply,
        mul_add_four, add_mul_four, tmul_mul_tmul_four]
    · intro x y hx hy
      simp only [map_add, hx, hy]
    · intro c x hx
      simp only [map_smul, hx]
  mul_comul_comul ξ := by
    rw [h.comul_apply, h.comul_coe]
    refine h.induction' (Q := fun ξ => TensorProduct.assoc k H H H (truncAssoc k P E) *
      TensorProduct.assoc k H H H ((truncComulLin ε P E).rTensor H (truncComulLin ε P E ξ)) =
      (truncComulLin ε P E).lTensor H (truncComulLin ε P E ξ) *
        TensorProduct.assoc k H H H (truncAssoc k P E)) ?_ ?_ ?_ ?_ ?_
      (fun x y hx hy => by simp only [map_add, mul_add, add_mul, hx, hy])
      (fun c x hx => by simp only [map_smul, mul_smul_comm, smul_mul_assoc, hx]) ξ <;>
    simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
      h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
      truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
      Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
      TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
      mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
      TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul,
      mulInsertThree_tmul, LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one,
      LinearEquiv.coe_coe, one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul,
      AlgHom.toLinearMap_apply, LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply,
      mul_add_four, add_mul_four, tmul_mul_tmul_four] <;>
    abel
  counit_mid := by
    rw [h.comul_apply]
    simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
      h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
      truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
      Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
      TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
      mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
      TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul,
      mulInsertThree_tmul, LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one,
      LinearEquiv.coe_coe, one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul,
      AlgHom.toLinearMap_apply, LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply,
      mul_add_four, add_mul_four, tmul_mul_tmul_four]
  mul_quasiInv_mul := by
    simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
      h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
      truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
      Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
      TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
      mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
      TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul,
      mulInsertThree_tmul, LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one,
      LinearEquiv.coe_coe, one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul,
      AlgHom.toLinearMap_apply, LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply,
      mul_add_four, add_mul_four, tmul_mul_tmul_four]
  mul_quasiInv := by
    rw [h.comul_apply, h.comul_coe]
    simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
      h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
      truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
      Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
      TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
      mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
      TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul,
      mulInsertThree_tmul, LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one,
      LinearEquiv.coe_coe, one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul,
      AlgHom.toLinearMap_apply, LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply,
      mul_add_four, add_mul_four, tmul_mul_tmul_four]
    abel
  quasiInv_mul := by
    rw [h.comul_apply, h.comul_coe]
    simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
      h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
      truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
      Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
      TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
      mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
      TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul,
      mulInsertThree_tmul, LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one,
      LinearEquiv.coe_coe, one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul,
      AlgHom.toLinearMap_apply, LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply,
      mul_add_four, add_mul_four, tmul_mul_tmul_four]
    abel
  pentagon := h.pentagon

/-- `∑ S(ξ¹) α ξ² = ε(ξ) α` for `α = P + E₀₁`. -/
theorem IsTruncatedUnits.antipode_alpha (h : IsTruncatedUnits ε S P E) (ξ : H) :
    mulInsertTwo S (P + E 0 1) LinearMap.id (h.comul ξ) = ε ξ • (P + E 0 1) := by
  rw [h.comul_apply]
  refine h.induction' (Q := fun ξ => mulInsertTwo S (P + E 0 1) LinearMap.id
    (truncComulLin ε P E ξ) = ε ξ • (P + E 0 1)) ?_ ?_ ?_ ?_ ?_
    (fun x y hx hy => by simp only [map_add, add_smul, hx, hy])
    (fun c x hx => by simp only [map_smul, smul_eq_mul, mul_smul, hx]) ξ <;>
  simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
    h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
    truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
    TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
    TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul, mulInsertThree_tmul,
    LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one, LinearEquiv.coe_coe,
    one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
    LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply, mul_add_four, add_mul_four,
    tmul_mul_tmul_four]

/-- `∑ ξ¹ β S(ξ²) = ε(ξ) β` for `β = P + E₀₁`. -/
theorem IsTruncatedUnits.antipode_beta (h : IsTruncatedUnits ε S P E) (ξ : H) :
    mulInsertTwo LinearMap.id (P + E 0 1) S (h.comul ξ) = ε ξ • (P + E 0 1) := by
  rw [h.comul_apply]
  refine h.induction' (Q := fun ξ => mulInsertTwo LinearMap.id (P + E 0 1) S
    (truncComulLin ε P E ξ) = ε ξ • (P + E 0 1)) ?_ ?_ ?_ ?_ ?_
    (fun x y hx hy => by simp only [map_add, add_smul, hx, hy])
    (fun c x hx => by simp only [map_smul, smul_eq_mul, mul_smul, hx]) ξ <;>
  simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
    h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
    truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
    TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
    TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul, mulInsertThree_tmul,
    LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one, LinearEquiv.coe_coe,
    one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
    LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply, mul_add_four, add_mul_four,
    tmul_mul_tmul_four]

/-- `∑ φ¹ β S(φ²) α φ³ = 1`. -/
theorem IsTruncatedUnits.antipode_assoc (h : IsTruncatedUnits ε S P E) :
    mulInsertThree LinearMap.id (P + E 0 1) S (P + E 0 1) LinearMap.id (truncAssoc k P E) = 1 := by
  rw [h.one_eq]
  simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
    h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
    truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
    TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
    TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul, mulInsertThree_tmul,
    LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one, LinearEquiv.coe_coe,
    one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
    LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply, mul_add_four, add_mul_four,
    tmul_mul_tmul_four]

/-- `∑ S(ϕ¹) α ϕ² β S(ϕ³) = 1`. -/
theorem IsTruncatedUnits.antipode_assocInv (h : IsTruncatedUnits ε S P E) :
    mulInsertThree S (P + E 0 1) LinearMap.id (P + E 0 1) S (truncAssocInv k P E) = 1 := by
  rw [h.one_eq]
  simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
    h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
    truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
    TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
    TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul, mulInsertThree_tmul,
    LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one, LinearEquiv.coe_coe,
    one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
    LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply, mul_add_four, add_mul_four,
    tmul_mul_tmul_four]

/-- `Δ'(ξ) R = R Δ(ξ)`. -/
theorem IsTruncatedUnits.comul_flip_mul_rMatrix (h : IsTruncatedUnits ε S P E) (ξ : H) :
    TensorProduct.comm k H H (h.comul ξ) * truncR k P E = truncR k P E * h.comul ξ := by
  rw [h.comul_apply]
  refine h.induction' (Q := fun ξ => TensorProduct.comm k H H (truncComulLin ε P E ξ) *
    truncR k P E = truncR k P E * truncComulLin ε P E ξ) ?_ ?_ ?_ ?_ ?_
    (fun x y hx hy => by simp only [map_add, mul_add, add_mul, hx, hy])
    (fun c x hx => by simp only [map_smul, mul_smul_comm, smul_mul_assoc, hx]) ξ <;>
  simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
    h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
    truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
    TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
    TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul, mulInsertThree_tmul,
    LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one, LinearEquiv.coe_coe,
    one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
    LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply, mul_add_four, add_mul_four,
    tmul_mul_tmul_four]

/-- The product `φ₃₁₂ R₁₃ ϕ₁₃₂`, written in the basis. -/
theorem IsTruncatedUnits.assoc_mul_rMatrix_mul_assocInv (h : IsTruncatedUnits ε S P E) :
    swapLast k H (swapFirst k H (truncAssoc k P E)) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H) (truncR k P E) *
        swapLast k H (truncAssocInv k P E) =
      (P ⊗ₜ[k] P) ⊗ₜ[k] P + (P ⊗ₜ[k] E 0 0) ⊗ₜ[k] P + (P ⊗ₜ[k] E 1 1) ⊗ₜ[k] P +
      (P ⊗ₜ[k] P) ⊗ₜ[k] E 0 0 + (P ⊗ₜ[k] P) ⊗ₜ[k] E 1 1 + (E 0 0 ⊗ₜ[k] P) ⊗ₜ[k] P +
      (E 1 1 ⊗ₜ[k] P) ⊗ₜ[k] P + (P ⊗ₜ[k] E 1 1) ⊗ₜ[k] E 0 0 + (E 0 0 ⊗ₜ[k] E 1 1) ⊗ₜ[k] P +
      (E 1 0 ⊗ₜ[k] P) ⊗ₜ[k] E 0 1 + (E 0 0 ⊗ₜ[k] E 1 1) ⊗ₜ[k] E 0 0 +
      (E 0 1 ⊗ₜ[k] E 1 1) ⊗ₜ[k] E 1 0 := by
  rw [truncAssoc_swap, truncR_fst_trd, truncAssocInv_swapLast]
  simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
    h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
    truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
    TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
    TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul, mulInsertThree_tmul,
    LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one, LinearEquiv.coe_coe,
    one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
    LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply, mul_add_four, add_mul_four,
    tmul_mul_tmul_four]

/-- `(Δ ⊗ id)(R) = φ₃₁₂ R₁₃ ϕ₁₃₂ R₂₃ φ`. -/
theorem IsTruncatedUnits.hexagon_fst (h : IsTruncatedUnits ε S P E) :
    (h.comul : H →ₗ[k] H ⊗[k] H).rTensor H (truncR k P E) =
      swapLast k H (swapFirst k H (truncAssoc k P E)) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H) (truncR k P E) *
        swapLast k H (truncAssocInv k P E) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H) (truncR k P E) * truncAssoc k P E := by
  rw [h.comul_coe, h.assoc_mul_rMatrix_mul_assocInv, truncR_snd_trd]
  simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
    h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
    truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
    TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
    TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul, mulInsertThree_tmul,
    LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one, LinearEquiv.coe_coe,
    one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
    LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply, mul_add_four, add_mul_four,
    tmul_mul_tmul_four]
  abel

/-- The product `ϕ₂₃₁ R₁₃ φ₂₁₃`, written in the basis. -/
theorem IsTruncatedUnits.assocInv_mul_rMatrix_mul_assoc (h : IsTruncatedUnits ε S P E) :
    swapFirst k H (swapLast k H (truncAssocInv k P E)) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H) (truncR k P E) *
        swapFirst k H (truncAssoc k P E) =
      (P ⊗ₜ[k] P) ⊗ₜ[k] P + (P ⊗ₜ[k] P) ⊗ₜ[k] E 0 0 + (P ⊗ₜ[k] P) ⊗ₜ[k] E 1 1 +
      (E 0 0 ⊗ₜ[k] P) ⊗ₜ[k] P + (E 1 1 ⊗ₜ[k] P) ⊗ₜ[k] P + (P ⊗ₜ[k] E 0 0) ⊗ₜ[k] P +
      (P ⊗ₜ[k] E 1 1) ⊗ₜ[k] P + (E 1 0 ⊗ₜ[k] P) ⊗ₜ[k] E 0 1 + (P ⊗ₜ[k] E 0 0) ⊗ₜ[k] E 1 1 +
      (E 1 1 ⊗ₜ[k] E 0 0) ⊗ₜ[k] P + (E 0 1 ⊗ₜ[k] E 0 0) ⊗ₜ[k] E 1 0 +
      (E 1 1 ⊗ₜ[k] E 0 0) ⊗ₜ[k] E 1 1 := by
  rw [truncAssocInv_swap, truncR_fst_trd, truncAssoc_swapFirst]
  simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
    h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
    truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
    TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
    TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul, mulInsertThree_tmul,
    LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one, LinearEquiv.coe_coe,
    one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
    LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply, mul_add_four, add_mul_four,
    tmul_mul_tmul_four]

/-- `(id ⊗ Δ)(R) = ϕ₂₃₁ R₁₃ φ₂₁₃ R₁₂ ϕ`. -/
theorem IsTruncatedUnits.hexagon_snd (h : IsTruncatedUnits ε S P E) :
    (TensorProduct.assoc k H H H).symm
        ((h.comul : H →ₗ[k] H ⊗[k] H).lTensor H (truncR k P E)) =
      swapFirst k H (swapLast k H (truncAssocInv k P E)) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H) (truncR k P E) *
        swapFirst k H (truncAssoc k P E) * truncR k P E ⊗ₜ[k] (1 : H) * truncAssocInv k P E := by
  rw [h.comul_coe, h.assocInv_mul_rMatrix_mul_assoc]
  simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
    h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
    truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
    TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
    TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul, mulInsertThree_tmul,
    LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one, LinearEquiv.coe_coe,
    one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
    LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply, mul_add_four, add_mul_four,
    tmul_mul_tmul_four]
  abel

/-- The Drinfel'd element `∑ S(ϕ² β S(ϕ³)) S(r²) α r¹ ϕ¹` is `1`. -/
theorem IsTruncatedUnits.quasiDrinfeldElement_eq (h : IsTruncatedUnits ε S P E) :
    quasiDrinfeldElement S (P + E 0 1) (P + E 0 1) (truncAssocInv k P E) (truncR k P E) = 1 := by
  rw [quasiDrinfeldElement, h.one_eq]
  simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
    h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
    truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
    TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
    TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul, mulInsertThree_tmul,
    LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one, LinearEquiv.coe_coe,
    one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
    LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply, mul_add_four, add_mul_four,
    tmul_mul_tmul_four]

/-- `S(1) = 1`. -/
theorem IsTruncatedUnits.antipode_unit (h : IsTruncatedUnits ε S P E) : S 1 = 1 := by
  rw [h.one_eq]
  simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
    h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
    truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
    TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
    TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul, mulInsertThree_tmul,
    LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one, LinearEquiv.coe_coe,
    one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
    LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply, mul_add_four, add_mul_four,
    tmul_mul_tmul_four]

/-- `Δ(1) = R⁻¹ (R⁻¹)' (1 ⊗ 1)`: the unit satisfies the coproduct law of a ribbon element. -/
theorem IsTruncatedUnits.comul_unit (h : IsTruncatedUnits ε S P E) :
    h.comul 1 = truncRInv k P E * TensorProduct.comm k H H (truncRInv k P E) *
      (1 : H) ⊗ₜ[k] (1 : H) := by
  rw [h.comul_apply]
  simp only [h.comulLin_unit, h.comulLin_one, h.comulLin_mat, h.one_mul_one, h.one_mul_mat,
    h.mat_mul_one, h.mat_mul_mat, h.counit_one, h.counit_mat, h.antipode_one, h.antipode_mat,
    truncR, truncRInv, truncAssoc, truncAssocInv, one_mul, mul_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_add, add_mul, map_add, TensorProduct.tmul_add,
    TensorProduct.add_tmul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, zero_add,
    mul_zero, zero_mul, map_zero, if_true, if_false, Fin.isValue, Fin.reduceEq, reduceIte,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
    TensorProduct.assoc_symm_tmul, TensorProduct.comm_tmul, mulInsertTwo_tmul, mulInsertThree_tmul,
    LinearMap.id_coe, id_eq, LinearMap.add_apply, one_ne_zero, zero_ne_one, LinearEquiv.coe_coe,
    one_smul, zero_smul, TensorProduct.lid_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
    LinearMap.comp_apply, LinearMap.coe_comp, Function.comp_apply, mul_add_four, add_mul_four,
    tmul_mul_tmul_four]
  abel

end Units

section Prod

variable (k : Type u) [Field k]

/-- The unit `(1, 0)` of the first factor of `k × M₂(k)`. -/
def truncOne : k × Matrix (Fin 2) (Fin 2) k := (1, 0)

/-- The matrix unit `(0, E a b)` in the second factor of `k × M₂(k)`. -/
def truncMat (a b : Fin 2) : k × Matrix (Fin 2) (Fin 2) k := (0, Matrix.single a b 1)

/-- The transposition in the second factor of `k × M₂(k)`. -/
def truncAntipode : k × Matrix (Fin 2) (Fin 2) k →ₗ[k] k × Matrix (Fin 2) (Fin 2) k :=
  LinearMap.prodMap LinearMap.id (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) k k).toLinearMap

/-- The entry `(a, b)` of the second component, as a linear functional on `k × M₂(k)`. -/
def truncEntry (a b : Fin 2) : k × Matrix (Fin 2) (Fin 2) k →ₗ[k] k :=
  Matrix.entryLinearMap k k a b ∘ₗ LinearMap.snd k k (Matrix (Fin 2) (Fin 2) k)

/-- The algebra `k × M₂(k)` with the first projection, the transposition, the unit `(1, 0)` of
the line and the matrix units of the second factor. -/
theorem isTruncatedUnits_prod : IsTruncatedUnits (AlgHom.fst k k (Matrix (Fin 2) (Fin 2) k))
    (truncAntipode k) (truncOne k) (truncMat k) where
  one_mul_one := by simp [truncOne]
  one_mul_mat a b := by simp [truncOne, truncMat]
  mat_mul_one a b := by simp [truncOne, truncMat]
  mat_mul_mat a b c d := by
    by_cases h : b = c
    · subst h
      simp [truncMat]
    · simp [truncMat, h, Matrix.single_mul_single_of_ne]
  one_add_mat := by
    refine Prod.ext (by simp [truncOne, truncMat]) ?_
    ext a b
    fin_cases a <;> fin_cases b <;> simp [truncOne, truncMat, Matrix.single]
  counit_one := by simp [truncOne]
  counit_mat a b := by simp [truncMat]
  antipode_one := by simp [truncAntipode, truncOne]
  antipode_mat a b := by simp [truncAntipode, truncMat]
  antipode_mul x y := by
    refine Prod.ext ?_ ?_
    · simp [truncAntipode, mul_comm]
    · simp [truncAntipode, Matrix.transpose_mul]
  antipode_bijective :=
    Function.Involutive.bijective fun x => by simp [truncAntipode]
  induction := by
    intro Q hP hE hadd hsmul x
    obtain ⟨c, A⟩ := x
    have h1 : ((c, A) : k × Matrix (Fin 2) (Fin 2) k) = c • truncOne k + (0, A) := by
      simp [truncOne]
    rw [h1]
    refine hadd _ _ (hsmul _ _ hP) ?_
    clear h1
    induction A using Matrix.induction_on' with
    | h_zero =>
      have h0 := hsmul 0 _ hP
      rwa [zero_smul] at h0
    | h_add p q hp hq =>
      have h2 : ((0, p + q) : k × Matrix (Fin 2) (Fin 2) k) = (0, p) + (0, q) := by simp
      rw [h2]
      exact hadd _ _ hp hq
    | h_std_basis i j x =>
      have h2 : ((0, Matrix.single i j x) : k × Matrix (Fin 2) (Fin 2) k) =
          x • truncMat k i j := by
        simp [truncMat, Matrix.smul_single]
      rw [h2]
      exact hsmul _ _ (hE i j)

/-- The unit `(0, 1)` of the second factor of `k × M₂(k)` is `E₀₀ + E₁₁`. -/
theorem truncMat_add_truncMat :
    truncMat k 0 0 + truncMat k 1 1 = ((0, 1) : k × Matrix (Fin 2) (Fin 2) k) := by
  refine Prod.ext (by simp [truncMat]) ?_
  ext a b
  fin_cases a <;> fin_cases b <;> simp [truncMat, Matrix.single]

/-- In `k × M₂(k)` the truncated coproduct of the unit of the line is
`(1, 0) ⊗ (1, 0) + E₀₀ ⊗ E₁₁`. -/
theorem truncComulLin_inl :
    truncComulLin (AlgHom.fst k k (Matrix (Fin 2) (Fin 2) k)) (truncOne k) (truncMat k) (1, 0) =
      (1, 0) ⊗ₜ[k] (1, 0) + (0, Matrix.single 0 0 1) ⊗ₜ[k] (0, Matrix.single 1 1 1) :=
  (isTruncatedUnits_prod k).comulLin_one

/-- In `k × M₂(k)` the truncated coproduct of a matrix `A` is `(1, 0) ⊗ A + A ⊗ (1, 0)`. -/
theorem truncComulLin_inr (A : Matrix (Fin 2) (Fin 2) k) :
    truncComulLin (AlgHom.fst k k (Matrix (Fin 2) (Fin 2) k)) (truncOne k) (truncMat k) (0, A) =
      (1, 0) ⊗ₜ[k] (0, A) + (0, A) ⊗ₜ[k] (1, 0) := by
  have h1 : (truncMat k 0 0 + truncMat k 1 1) * ((0, A) : k × Matrix (Fin 2) (Fin 2) k) =
      (0, A) := by
    rw [truncMat_add_truncMat]
    simp
  simp [truncComulLin, h1, truncOne]

/-- The R-element of `k × M₂(k)` is `(1, 0) ⊗ 1 + (0, 1) ⊗ (1, 0) + E₁₀ ⊗ E₀₁`. -/
theorem truncR_prod : truncR k (truncOne k) (truncMat k) =
    (1, 0) ⊗ₜ[k] 1 + (0, 1) ⊗ₜ[k] (1, 0) +
      (0, Matrix.single 1 0 1) ⊗ₜ[k] (0, Matrix.single 0 1 1) := by
  rw [← truncMat_add_truncMat, ← (isTruncatedUnits_prod k).one_add_mat]
  simp only [truncR, truncOne, truncMat, TensorProduct.tmul_add, TensorProduct.add_tmul]
  abel

/-- The quasi-inverse of the R-element of `k × M₂(k)` is
`(1, 0) ⊗ 1 + (0, 1) ⊗ (1, 0) + E₀₁ ⊗ E₁₀`. -/
theorem truncRInv_prod : truncRInv k (truncOne k) (truncMat k) =
    (1, 0) ⊗ₜ[k] 1 + (0, 1) ⊗ₜ[k] (1, 0) +
      (0, Matrix.single 0 1 1) ⊗ₜ[k] (0, Matrix.single 1 0 1) := by
  rw [← truncMat_add_truncMat, ← (isTruncatedUnits_prod k).one_add_mat]
  simp only [truncRInv, truncOne, truncMat, TensorProduct.tmul_add, TensorProduct.add_tmul]
  abel

/-- In `k × M₂(k)` the truncated coproduct of the unit is not symmetric: it contains
`E₀₀ ⊗ E₁₁` and not `E₁₁ ⊗ E₀₀`. -/
theorem comm_truncComulLin_one_ne :
    TensorProduct.comm k _ _ (truncComulLin (AlgHom.fst k k (Matrix (Fin 2) (Fin 2) k))
      (truncOne k) (truncMat k) 1) ≠
      truncComulLin (AlgHom.fst k k (Matrix (Fin 2) (Fin 2) k)) (truncOne k) (truncMat k) 1 := by
  intro h
  have h1 := congrArg (LinearMap.mul' k k ∘ₗ
    TensorProduct.map (truncEntry k 0 0) (truncEntry k 1 1)) h
  rw [(isTruncatedUnits_prod k).comulLin_unit] at h1
  simp [truncEntry, truncOne, truncMat] at h1

/-- In `k × M₂(k)` the truncated coproduct does not preserve the unit. -/
theorem truncComulLin_one_ne :
    truncComulLin (AlgHom.fst k k (Matrix (Fin 2) (Fin 2) k)) (truncOne k) (truncMat k) 1 ≠
      1 ⊗ₜ[k] 1 := by
  intro h
  have h1 := congrArg (LinearMap.mul' k k ∘ₗ
    TensorProduct.map (truncEntry k 1 1) (truncEntry k 1 1)) h
  rw [(isTruncatedUnits_prod k).comulLin_unit] at h1
  simp [truncEntry, truncOne, truncMat] at h1

end Prod

end Hopf
