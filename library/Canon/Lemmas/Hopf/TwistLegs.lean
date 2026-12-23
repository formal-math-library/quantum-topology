import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Group

/-!
# Leg maps on the triple tensor power of a bialgebra, and twisting by a cocycle

For a bialgebra `A` over `k`, with coproduct `Δ₀`, this file writes the leg notation on
`(A ⊗ A) ⊗ A` with algebra maps: `i12`, `i13`, `i23` place a two-tensor on two of the three
legs, `d1` and `d2` are `Δ₀ ⊗ id` and `id ⊗ Δ₀`, `τ` flips a two-tensor, and `σ12`, `σ23`
exchange two neighbouring legs.

For a unit `φ` of `A ⊗ A`, `twistComul φ` is the map `a ↦ φ Δ₀(a) φ⁻¹` and `twistR φ` is the
element `φ₂₁ φ⁻¹`. The cocycle condition is `i12 φ * d1 φ = i23 φ * d2 φ`. Under it,
`twistComul φ` is coassociative (`twistComul_coassoc`) and counital
(`rTensor_counit_twistComul`, `lTensor_counit_twistComul`), and, for cocommutative `A`, the
element `twistR φ` satisfies the two hexagon identities (`rTensor_twistComul_twistR`,
`lTensor_twistComul_twistR`). Without the cocycle condition `twistComul φ` is multiplicative,
`twistR φ` has inverse its flip, and it conjugates `twistComul φ` to its opposite when `A` is
cocommutative (`τ_twistComul_mul`).

The coboundary `(u ⊗ u) Δ₀(u)⁻¹` of a unit `u` of `A` satisfies the cocycle condition
(`coboundary_cocycle`), and so does every scalar (`algebraMap_cocycle`).
-/

open TensorProduct

namespace Hopf.TwistLegs

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Bialgebra k A]

variable (k A) in
/-- `x ↦ x ⊗ 1`: legs `1, 2` of the triple tensor product. -/
def i12 : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A := Algebra.TensorProduct.includeLeft

variable (k A) in
/-- `a ⊗ b ↦ (a ⊗ 1) ⊗ b`: legs `1, 3`. -/
def i13 : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeLeft (AlgHom.id k A)

variable (k A) in
/-- `a ⊗ b ↦ (1 ⊗ a) ⊗ b`: legs `2, 3`. -/
def i23 : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id k A)

variable (k A) in
/-- `a ⊗ b ↦ Δ a ⊗ b`. -/
def d1 : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
  Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (AlgHom.id k A)

variable (k A) in
/-- `a ⊗ b ↦ a ⊗ Δ b`, rebracketed to the left. -/
def d2 : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
  (Algebra.TensorProduct.assoc k k k A A A).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.comulAlgHom k A))

variable (k A) in
/-- The flip of the two legs. -/
def τ : A ⊗[k] A →ₐ[k] A ⊗[k] A := (Algebra.TensorProduct.comm k A A).toAlgHom

variable (k A) in
/-- `(a ⊗ b) ⊗ c ↦ (b ⊗ a) ⊗ c`. -/
def σ12 : (A ⊗[k] A) ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
  Algebra.TensorProduct.map (τ k A) (AlgHom.id k A)

variable (k A) in
/-- `(a ⊗ b) ⊗ c ↦ (a ⊗ c) ⊗ b`. -/
def σ23 : (A ⊗[k] A) ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
  (Algebra.TensorProduct.assoc k k k A A A).symm.toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id k A) (τ k A)).comp
      (Algebra.TensorProduct.assoc k k k A A A).toAlgHom)

/-- The map `i12` sends a pure tensor `a ⊗ₜ b` to `(a ⊗ₜ b) ⊗ₜ 1`. -/
@[simp] theorem i12_tmul (a b : A) : i12 k A (a ⊗ₜ b) = (a ⊗ₜ b) ⊗ₜ 1 := rfl
/-- The map `i13` sends a pure tensor `a ⊗ₜ b` to `(a ⊗ₜ 1) ⊗ₜ b`. -/
@[simp] theorem i13_tmul (a b : A) : i13 k A (a ⊗ₜ b) = (a ⊗ₜ 1) ⊗ₜ b := rfl
/-- The map `i23` sends a pure tensor `a ⊗ₜ b` to `(1 ⊗ₜ a) ⊗ₜ b`. -/
@[simp] theorem i23_tmul (a b : A) : i23 k A (a ⊗ₜ b) = (1 ⊗ₜ a) ⊗ₜ b := rfl
/-- The map `d1` sends a pure tensor `a ⊗ₜ b` to `Δ a ⊗ₜ b`, with `Δ` the coproduct. -/
@[simp] theorem d1_tmul (a b : A) : d1 k A (a ⊗ₜ b) = Coalgebra.comul a ⊗ₜ b := rfl
/-- The map `d2` sends a pure tensor `a ⊗ₜ b` to `a ⊗ₜ Δ b`, rebracketed to the left, with `Δ` the
coproduct. -/
@[simp] theorem d2_tmul (a b : A) :
    d2 k A (a ⊗ₜ b) = (TensorProduct.assoc k A A A).symm (a ⊗ₜ Coalgebra.comul b) := rfl
/-- The flip `τ` sends a pure tensor `a ⊗ₜ b` to `b ⊗ₜ a`. -/
@[simp] theorem τ_tmul (a b : A) : τ k A (a ⊗ₜ b) = b ⊗ₜ a := rfl
/-- The map `σ12` sends `(a ⊗ₜ b) ⊗ₜ c` to `(b ⊗ₜ a) ⊗ₜ c`. -/
@[simp] theorem σ12_tmul (a b c : A) : σ12 k A ((a ⊗ₜ b) ⊗ₜ c) = (b ⊗ₜ a) ⊗ₜ c := rfl
/-- The map `σ23` sends `(a ⊗ₜ b) ⊗ₜ c` to `(a ⊗ₜ c) ⊗ₜ b`. -/
@[simp] theorem σ23_tmul (a b c : A) : σ23 k A ((a ⊗ₜ b) ⊗ₜ c) = (a ⊗ₜ c) ⊗ₜ b := rfl

/-- The map `σ12` sends `y ⊗ₜ c`, for a two-tensor `y`, to `τ y ⊗ₜ c`. -/
theorem σ12_tmul' (y : A ⊗[k] A) (c : A) : σ12 k A (y ⊗ₜ c) = τ k A y ⊗ₜ c := rfl

/-- The flip `τ` agrees with the commutativity isomorphism `TensorProduct.comm k A A` on every
element. -/
theorem τ_apply (x : A ⊗[k] A) : τ k A x = TensorProduct.comm k A A x := rfl

/-- The exchange of legs `2` and `3` moves a two-tensor from legs `1, 2` to legs `1, 3`. -/
theorem σ23_i12 (x : A ⊗[k] A) : σ23 k A (i12 k A x) = i13 k A x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- The exchange of legs `2` and `3` moves a two-tensor from legs `1, 3` to legs `1, 2`. -/
theorem σ23_i13 (x : A ⊗[k] A) : σ23 k A (i13 k A x) = i12 k A x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- Exchanging legs `2` and `3` flips a two-tensor on legs `2, 3`. -/
theorem σ23_i23 (x : A ⊗[k] A) : σ23 k A (i23 k A x) = i23 k A (τ k A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- Exchanging legs `1` and `2` flips a two-tensor on legs `1, 2`. -/
theorem σ12_i12 (x : A ⊗[k] A) : σ12 k A (i12 k A x) = i12 k A (τ k A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- The exchange of legs `1` and `2` moves a two-tensor from legs `1, 3` to legs `2, 3`. -/
theorem σ12_i13 (x : A ⊗[k] A) : σ12 k A (i13 k A x) = i23 k A x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- The exchange of legs `1` and `2` moves a two-tensor from legs `2, 3` to legs `1, 3`. -/
theorem σ12_i23 (x : A ⊗[k] A) : σ12 k A (i23 k A x) = i13 k A x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- The map `σ23` sends the left-bracketed form of `a ⊗ₜ y`, for a two-tensor `y`, to the
left-bracketed form of `a ⊗ₜ τ y`. -/
theorem σ23_assoc_symm (a : A) (y : A ⊗[k] A) :
    σ23 k A ((TensorProduct.assoc k A A A).symm (a ⊗ₜ y)) =
      (TensorProduct.assoc k A A A).symm (a ⊗ₜ τ k A y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => simp
  | add x y hx hy => simp [tmul_add, hx, hy]

section Cocomm

variable [Coalgebra.IsCocomm k A]

/-- For a cocommutative bialgebra, exchanging legs `1` and `2` fixes every value of `d1`. -/
theorem σ12_d1 (x : A ⊗[k] A) : σ12 k A (d1 k A x) = d1 k A x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [d1_tmul, σ12_tmul', τ_apply, Coalgebra.comm_comul]
  | add x y hx hy => simp [hx, hy]

/-- For a cocommutative bialgebra, exchanging legs `2` and `3` fixes every value of `d2`. -/
theorem σ23_d2 (x : A ⊗[k] A) : σ23 k A (d2 k A x) = d2 k A x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [d2_tmul, σ23_assoc_symm, τ_apply, Coalgebra.comm_comul]
  | add x y hx hy => simp [hx, hy]

end Cocomm

/-- Exchanging legs `1, 2` and then legs `2, 3` sends the left-bracketed form of `a ⊗ₜ y`, for a
two-tensor `y`, to `y ⊗ₜ a`. -/
theorem σ23_σ12_assoc_symm (a : A) (y : A ⊗[k] A) :
    σ23 k A (σ12 k A ((TensorProduct.assoc k A A A).symm (a ⊗ₜ y))) = y ⊗ₜ a := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => simp
  | add x y hx hy => simp [tmul_add, add_tmul, hx, hy]

/-- Exchanging legs `1, 2` and then legs `2, 3` turns `d2 x` into `d1 (τ x)`. -/
theorem σ23_σ12_d2 (x : A ⊗[k] A) : σ23 k A (σ12 k A (d2 k A x)) = d1 k A (τ k A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [d2_tmul, σ23_σ12_assoc_symm, τ_tmul, d1_tmul]
  | add x y hx hy => simp [hx, hy]

/-- Exchanging legs `2, 3` and then legs `1, 2` sends `y ⊗ₜ b`, for a two-tensor `y`, to the
left-bracketed form of `b ⊗ₜ y`. -/
theorem σ12_σ23_tmul (y : A ⊗[k] A) (b : A) :
    σ12 k A (σ23 k A (y ⊗ₜ b)) = (TensorProduct.assoc k A A A).symm (b ⊗ₜ y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul c d => simp
  | add x y hx hy => simp [tmul_add, add_tmul, hx, hy]

/-- Exchanging legs `2, 3` and then legs `1, 2` turns `d1 x` into `d2 (τ x)`. -/
theorem σ12_σ23_d1 (x : A ⊗[k] A) : σ12 k A (σ23 k A (d1 k A x)) = d2 k A (τ k A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [d1_tmul, σ12_σ23_tmul, τ_tmul, d2_tmul]
  | add x y hx hy => simp [hx, hy]

/-- The map `i12` sends a two-tensor `x` to `x ⊗ₜ 1`. -/
theorem i12_apply (x : A ⊗[k] A) : i12 k A x = x ⊗ₜ 1 := rfl

/-- The inverse of the associativity isomorphism of algebras agrees with that of modules on every
element. -/
theorem assoc_symm_apply (x : A ⊗[k] (A ⊗[k] A)) :
    (Algebra.TensorProduct.assoc k k k A A A).symm x = (TensorProduct.assoc k A A A).symm x :=
  rfl

/-- The map `i23` sends a two-tensor `x` to the left-bracketed form of `1 ⊗ₜ x`. -/
theorem i23_apply (x : A ⊗[k] A) :
    i23 k A x = (TensorProduct.assoc k A A A).symm (1 ⊗ₜ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp [tmul_add, hx, hy]

/-- The map `d1` is the coproduct applied to the first leg. -/
theorem d1_eq_rTensor (x : A ⊗[k] A) : d1 k A x = Coalgebra.comul.rTensor A x := rfl

/-- The map `d2` is the coproduct applied to the second leg, rebracketed to the left. -/
theorem d2_eq_lTensor (x : A ⊗[k] A) :
    d2 k A x = (TensorProduct.assoc k A A A).symm (Coalgebra.comul.lTensor A x) := rfl

/-- The map `d2` unfolded: the coproduct, as an algebra map, on the second leg, rebracketed to the
left. -/
theorem d2_apply (x : A ⊗[k] A) :
    d2 k A x = (TensorProduct.assoc k A A A).symm
      (Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.comulAlgHom k A) x) := rfl

/-- The cocycle condition, with the right-hand side reassociated, in terms of the leg maps. -/
theorem cocycle_iff (x : A ⊗[k] A) :
    x ⊗ₜ[k] (1 : A) *
        Algebra.TensorProduct.map (Bialgebra.comulAlgHom k A) (AlgHom.id k A) x =
      (Algebra.TensorProduct.assoc k k k A A A).symm ((1 : A) ⊗ₜ[k] x *
        Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.comulAlgHom k A) x) ↔
    i12 k A x * d1 k A x = i23 k A x * d2 k A x := by
  rw [map_mul, assoc_symm_apply, assoc_symm_apply, ← i23_apply, ← d2_apply]
  rfl

/-- The image of a unit under an algebra map. -/
abbrev mapUnit {B C : Type*} [Semiring B] [Semiring C] [Algebra k B] [Algebra k C]
    (f : B →ₐ[k] C) (u : Bˣ) : Cˣ :=
  Units.map (f : B →* C) u

section Group

variable {G : Type*} [Group G]

/-- A group identity for the hexagon: if `p * d = q * e`, `i' * f = p * d'` and `i * f = j' * e`,
then `p * d' * d⁻¹ * p⁻¹ = i' * i⁻¹ * (j' * q⁻¹)`. -/
theorem hexagon_aux {p d d' q e i i' f j' : G} (hC : p * d = q * e) (hC' : i' * f = p * d')
    (hC'' : i * f = j' * e) : p * d' * d⁻¹ * p⁻¹ = i' * i⁻¹ * (j' * q⁻¹) := by
  obtain rfl : d' = p⁻¹ * i' * f := by rw [mul_assoc, hC']; group
  obtain rfl : d = p⁻¹ * q * e := by rw [mul_assoc, ← hC]; group
  obtain rfl : f = i⁻¹ * j' * e := by rw [mul_assoc, ← hC'']; group
  group

end Group

/-- In a monoid, an equation between two products of invertible elements can be inverted. -/
theorem inv_mul_eq_of_mul_eq {M : Type*} [Monoid M] {x y z w x' y' z' w' : M}
    (h : x * y = z * w) (hx : x' * x = 1) (hy : y' * y = 1) (hz : z * z' = 1)
    (hw : w * w' = 1) : y' * x' = w' * z' :=
  calc y' * x' = y' * x' * (z * w * (w' * z')) := by
        rw [mul_assoc z, ← mul_assoc w, hw, one_mul, hz, mul_one]
    _ = y' * (x' * x) * y * (w' * z') := by rw [← h]; simp only [mul_assoc]
    _ = w' * z' := by rw [hx, mul_one, hy, one_mul]


section Twist

variable (φ : (A ⊗[k] A)ˣ)

/-- The coproduct twisted by `φ`: it sends `a` to `φ Δ₀(a) φ⁻¹`. -/
def twistComul : A →ₗ[k] A ⊗[k] A :=
  LinearMap.mulLeft k (φ : A ⊗[k] A) ∘ₗ
    LinearMap.mulRight k ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) ∘ₗ Coalgebra.comul

/-- The twisted coproduct sends `a` to `φ * Δ a * φ⁻¹`, with `Δ` the coproduct. -/
theorem twistComul_apply (a : A) : twistComul φ a =
    (φ : A ⊗[k] A) * Coalgebra.comul a * ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) := by
  simp [twistComul, mul_assoc]

/-- The element `φ₂₁ φ⁻¹`. -/
def twistR : A ⊗[k] A := τ k A φ * ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A)

/-- The twisted coproduct sends `1` to `1`. -/
theorem twistComul_one : twistComul φ (1 : A) = 1 := by
  rw [twistComul_apply, Bialgebra.comul_one, mul_one, Units.mul_inv]

/-- The twisted coproduct is multiplicative. -/
theorem twistComul_mul (a b : A) :
    twistComul φ (a * b) = twistComul φ a * twistComul φ b := by
  simp only [twistComul_apply, Bialgebra.comul_mul]
  simp only [mul_assoc, Units.inv_mul_cancel_left]

/-- The twisted coproduct applied to the first leg of a two-tensor `x` is `φ₁₂ * d1 x * φ₁₂⁻¹`. -/
theorem rTensor_twistComul (x : A ⊗[k] A) : (twistComul φ).rTensor A x =
    i12 k A φ * d1 k A x * i12 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [twistComul_apply, i12_apply, Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp [hx, hy, mul_add, add_mul]

/-- The twisted coproduct applied to the second leg of a two-tensor `x`, rebracketed to the left, is
`φ₂₃ * d2 x * φ₂₃⁻¹`. -/
theorem lTensor_twistComul (x : A ⊗[k] A) :
    (TensorProduct.assoc k A A A).symm ((twistComul φ).lTensor A x) =
      i23 k A φ * d2 k A x * i23 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [LinearMap.lTensor_tmul, twistComul_apply, i23_apply, i23_apply, d2_tmul,
      ← assoc_symm_apply, ← assoc_symm_apply, ← assoc_symm_apply, ← assoc_symm_apply,
      ← map_mul, ← map_mul]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp [hx, hy, mul_add, add_mul]

/-- Coassociativity in leg notation: `d1` and `d2` agree on the coproduct of an element. -/
theorem d1_comul (a : A) : d1 k A (Coalgebra.comul a) = d2 k A (Coalgebra.comul a) := by
  have h := Coalgebra.coassoc_symm_apply (R := k) a
  exact h.symm

/-- The twisted coproduct is coassociative when `φ` satisfies the cocycle condition. -/
theorem twistComul_coassoc (hφ : i12 k A φ * d1 k A φ = i23 k A φ * d2 k A φ) (a : A) :
    (twistComul φ).rTensor A (twistComul φ a) =
      (TensorProduct.assoc k A A A).symm ((twistComul φ).lTensor A (twistComul φ a)) := by
  have hinv : d1 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) * i12 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) =
      d2 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) * i23 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) := by
    refine inv_mul_eq_of_mul_eq hφ ?_ ?_ ?_ ?_ <;> rw [← map_mul] <;> simp
  rw [rTensor_twistComul, lTensor_twistComul, twistComul_apply]
  simp only [map_mul, d1_comul]
  calc i12 k A φ * (d1 k A φ * d2 k A (Coalgebra.comul a) *
        d1 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A)) * i12 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A)
      = (i12 k A φ * d1 k A φ) * d2 k A (Coalgebra.comul a) *
        (d1 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) *
          i12 k A ((φ⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A)) := by simp only [mul_assoc]
    _ = _ := by rw [hφ, hinv]; simp only [mul_assoc]


/-- The flip `τ` is an involution. -/
theorem τ_τ (x : A ⊗[k] A) : τ k A (τ k A x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- The element `φ₂₁ φ⁻¹` times its flip is `1`. -/
theorem twistR_mul_τ : twistR φ * τ k A (twistR φ) = 1 := by
  rw [twistR, map_mul, τ_τ, mul_assoc, Units.inv_mul_cancel_left, ← map_mul, Units.mul_inv,
    map_one]

/-- The flip of `φ₂₁ φ⁻¹` times the element is `1`. -/
theorem τ_twistR_mul : τ k A (twistR φ) * twistR φ = 1 := by
  rw [twistR, map_mul, τ_τ, mul_assoc, ← mul_assoc (τ k A _), ← map_mul, Units.inv_mul,
    map_one, one_mul, Units.mul_inv]

section Cocomm

variable [Coalgebra.IsCocomm k A]

/-- The opposite of the twisted coproduct is its conjugate by `φ₂₁ φ⁻¹`. -/
theorem τ_twistComul_mul (a : A) :
    τ k A (twistComul φ a) * twistR φ = twistR φ * twistComul φ a := by
  rw [twistComul_apply, twistR, map_mul, map_mul, τ_apply (Coalgebra.comul a),
    Coalgebra.comm_comul]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc (τ k A _) (τ k A _), ← map_mul, Units.inv_mul, map_one, one_mul]

variable {φ}

/-- For a cocommutative bialgebra, the cocycle condition for `φ` gives, with legs `2` and `3`
exchanged, the identity `φ₁₃ * σ23 (d1 φ) = (τ φ)₂₃ * d2 φ`. -/
theorem cocycle_σ23 (hφ : i12 k A φ * d1 k A φ = i23 k A φ * d2 k A φ) :
    i13 k A φ * σ23 k A (d1 k A φ) = i23 k A (τ k A φ) * d2 k A φ := by
  have h := congrArg (σ23 k A) hφ
  rwa [map_mul, map_mul, σ23_i12, σ23_i23, σ23_d2] at h

/-- For a cocommutative bialgebra, the cocycle condition for `φ` gives, with legs `1` and `2`
exchanged, the identity `(τ φ)₁₂ * d1 φ = φ₁₃ * σ12 (d2 φ)`. -/
theorem cocycle_σ12 (hφ : i12 k A φ * d1 k A φ = i23 k A φ * d2 k A φ) :
    i12 k A (τ k A φ) * d1 k A φ = i13 k A φ * σ12 k A (d2 k A φ) := by
  have h := congrArg (σ12 k A) hφ
  rwa [map_mul, map_mul, σ12_i12, σ12_i23, σ12_d1] at h

/-- For a cocommutative bialgebra, the cocycle condition for `φ` gives, after exchanging legs `1, 2`
and then legs `2, 3`, the identity `(τ φ)₁₃ * σ23 (d1 φ) = φ₁₂ * d1 (τ φ)`. -/
theorem cocycle_σ23_σ12 (hφ : i12 k A φ * d1 k A φ = i23 k A φ * d2 k A φ) :
    i13 k A (τ k A φ) * σ23 k A (d1 k A φ) = i12 k A φ * d1 k A (τ k A φ) := by
  have h := congrArg (σ23 k A) (cocycle_σ12 hφ)
  rwa [map_mul, map_mul, σ23_i12, σ23_i13, σ23_σ12_d2] at h

/-- For a cocommutative bialgebra, the cocycle condition for `φ` gives, after exchanging legs `2, 3`
and then legs `1, 2`, the identity `φ₂₃ * d2 (τ φ) = (τ φ)₁₃ * σ12 (d2 φ)`. -/
theorem cocycle_σ12_σ23 (hφ : i12 k A φ * d1 k A φ = i23 k A φ * d2 k A φ) :
    i23 k A φ * d2 k A (τ k A φ) = i13 k A (τ k A φ) * σ12 k A (d2 k A φ) := by
  have h := congrArg (σ12 k A) (cocycle_σ23 hφ)
  rwa [map_mul, map_mul, σ12_i13, σ12_i23, σ12_σ23_d1] at h

/-- The first hexagon identity: `(Δ ⊗ id)(R) = R₁₃ R₂₃` for the twisted coproduct `Δ` and
`R = φ₂₁ φ⁻¹`. -/
theorem rTensor_twistComul_twistR (hφ : i12 k A φ * d1 k A φ = i23 k A φ * d2 k A φ) :
    (twistComul φ).rTensor A (twistR φ) = i13 k A (twistR φ) * i23 k A (twistR φ) := by
  let φ' : (A ⊗[k] A)ˣ := mapUnit (τ k A) φ
  have key := hexagon_aux
    (p := mapUnit (i12 k A) φ) (d := mapUnit (d1 k A) φ)
    (d' := mapUnit (d1 k A) φ') (q := mapUnit (i23 k A) φ)
    (e := mapUnit (d2 k A) φ) (i := mapUnit (i13 k A) φ)
    (i' := mapUnit (i13 k A) φ')
    (f := mapUnit ((σ23 k A).comp (d1 k A)) φ)
    (j' := mapUnit (i23 k A) φ')
    (Units.ext hφ) (Units.ext (by simpa [φ'] using cocycle_σ23_σ12 hφ))
    (Units.ext (by simpa [φ'] using cocycle_σ23 hφ))
  have key' := congrArg Units.val key
  rw [rTensor_twistComul, twistR]
  simpa [φ', mul_assoc] using key'

/-- The second hexagon identity: `(id ⊗ Δ)(R) = R₁₃ R₁₂` for the twisted coproduct `Δ` and
`R = φ₂₁ φ⁻¹`. -/
theorem lTensor_twistComul_twistR (hφ : i12 k A φ * d1 k A φ = i23 k A φ * d2 k A φ) :
    (TensorProduct.assoc k A A A).symm ((twistComul φ).lTensor A (twistR φ)) =
      i13 k A (twistR φ) * i12 k A (twistR φ) := by
  let φ' : (A ⊗[k] A)ˣ := mapUnit (τ k A) φ
  have key := hexagon_aux
    (p := mapUnit (i23 k A) φ) (d := mapUnit (d2 k A) φ)
    (d' := mapUnit (d2 k A) φ') (q := mapUnit (i12 k A) φ)
    (e := mapUnit (d1 k A) φ) (i := mapUnit (i13 k A) φ)
    (i' := mapUnit (i13 k A) φ')
    (f := mapUnit ((σ12 k A).comp (d2 k A)) φ)
    (j' := mapUnit (i12 k A) φ')
    (Units.ext hφ.symm) (Units.ext (by simpa [φ'] using (cocycle_σ12_σ23 hφ).symm))
    (Units.ext (by simpa [φ'] using (cocycle_σ12 hφ).symm))
  have key' := congrArg Units.val key
  rw [lTensor_twistComul, twistR]
  simpa [φ', mul_assoc] using key'

end Cocomm

end Twist

section Counit

variable (k A) in
/-- The map `ε ⊗ id`, followed by the identification of `k ⊗ A` with `A`. -/
def e1 : A ⊗[k] A →ₐ[k] A :=
  (Algebra.TensorProduct.lid k A).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A) (AlgHom.id k A))

variable (k A) in
/-- The map `id ⊗ ε`, followed by the identification of `A ⊗ k` with `A`. -/
def e2 : A ⊗[k] A →ₐ[k] A :=
  (Algebra.TensorProduct.rid k k A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.counitAlgHom k A))

variable (k A) in
/-- The map `id ⊗ ε ⊗ id` on the triple tensor product. -/
def m2 : (A ⊗[k] A) ⊗[k] A →ₐ[k] A ⊗[k] A :=
  Algebra.TensorProduct.map (e2 k A) (AlgHom.id k A)

/-- The map `e1` sends a pure tensor `a ⊗ₜ b` to `ε a • b`, with `ε` the counit. -/
@[simp] theorem e1_tmul (a b : A) : e1 k A (a ⊗ₜ b) = Coalgebra.counit (R := k) a • b := by
  simp [e1]

/-- The map `e2` sends a pure tensor `a ⊗ₜ b` to `ε b • a`, with `ε` the counit. -/
@[simp] theorem e2_tmul (a b : A) : e2 k A (a ⊗ₜ b) = Coalgebra.counit (R := k) b • a := by
  simp [e2]

/-- The map `m2` sends `x ⊗ₜ c`, for a two-tensor `x`, to `e2 x ⊗ₜ c`. -/
@[simp] theorem m2_tmul (x : A ⊗[k] A) (c : A) : m2 k A (x ⊗ₜ c) = e2 k A x ⊗ₜ c := rfl

/-- The map `e1` is the counit applied to the first leg, followed by the identification of `k ⊗ A`
with `A`. -/
theorem e1_apply (y : A ⊗[k] A) :
    e1 k A y = TensorProduct.lid k A (Coalgebra.counit.rTensor A y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- The map `e2` is the counit applied to the second leg, followed by the identification of `A ⊗ k`
with `A`. -/
theorem e2_apply (y : A ⊗[k] A) :
    e2 k A y = TensorProduct.rid k A (Coalgebra.counit.lTensor A y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- The left counit law in leg notation: `e1` sends the coproduct of `a` to `a`. -/
@[simp] theorem e1_comul (a : A) : e1 k A (Coalgebra.comul a) = a := by
  rw [e1_apply, Coalgebra.rTensor_counit_comul]; simp

/-- The right counit law in leg notation: `e2` sends the coproduct of `a` to `a`. -/
@[simp] theorem e2_comul (a : A) : e2 k A (Coalgebra.comul a) = a := by
  rw [e2_apply, Coalgebra.lTensor_counit_comul]; simp

/-- The map `m2` sends `i12 x` to `e2 x ⊗ₜ 1`. -/
theorem m2_i12 (x : A ⊗[k] A) : m2 k A (i12 k A x) = e2 k A x ⊗ₜ 1 := rfl

/-- The map `m2` undoes `d1`: the counit applied to the middle leg of `d1 x` gives back `x`. -/
theorem m2_d1 (x : A ⊗[k] A) : m2 k A (d1 k A x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp [hx, hy]

/-- The map `m2` sends `i23 x` to `1 ⊗ₜ e1 x`. -/
theorem m2_i23 (x : A ⊗[k] A) : m2 k A (i23 k A x) = 1 ⊗ₜ e1 k A x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [TensorProduct.smul_tmul]
  | add x y hx hy => simp [hx, hy, tmul_add]

/-- The map `m2` sends the left-bracketed form of `a ⊗ₜ y`, for a two-tensor `y`, to `a ⊗ₜ e1 y`. -/
theorem m2_assoc_symm (a : A) (y : A ⊗[k] A) :
    m2 k A ((TensorProduct.assoc k A A A).symm (a ⊗ₜ y)) = a ⊗ₜ e1 k A y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul c d => simp [TensorProduct.smul_tmul]
  | add x y hx hy => simp [hx, hy, tmul_add]

/-- The map `m2` undoes `d2`: the counit applied to the middle leg of `d2 x` gives back `x`. -/
theorem m2_d2 (x : A ⊗[k] A) : m2 k A (d2 k A x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [d2_tmul, m2_assoc_symm, e1_comul]
  | add x y hx hy => simp [hx, hy]

variable {φ : (A ⊗[k] A)ˣ}

/-- Applying the counit to the middle leg of the cocycle condition. -/
theorem e2_tmul_one_eq (hφ : i12 k A φ * d1 k A φ = i23 k A φ * d2 k A φ) :
    e2 k A φ ⊗ₜ[k] (1 : A) = (1 : A) ⊗ₜ[k] e1 k A φ := by
  have h := congrArg (m2 k A) hφ
  rw [map_mul, map_mul, m2_i12, m2_d1, m2_i23, m2_d2] at h
  exact (Units.mul_left_inj φ).1 h

/-- For a cocycle `φ`, the element `(ε ⊗ id)(φ)` is a scalar. -/
theorem e1_eq_algebraMap (hφ : i12 k A φ * d1 k A φ = i23 k A φ * d2 k A φ) :
    e1 k A φ = algebraMap k A (Coalgebra.counit (e2 k A φ)) := by
  have h := congrArg (e1 k A) (e2_tmul_one_eq hφ)
  simpa [Algebra.algebraMap_eq_smul_one] using h.symm

/-- For a cocycle `φ`, the element `(id ⊗ ε)(φ)` is a scalar. -/
theorem e2_eq_algebraMap (hφ : i12 k A φ * d1 k A φ = i23 k A φ * d2 k A φ) :
    e2 k A φ = algebraMap k A (Coalgebra.counit (e1 k A φ)) := by
  have h := congrArg (e2 k A) (e2_tmul_one_eq hφ)
  simpa [Algebra.algebraMap_eq_smul_one] using h

/-- The counit is a left counit for the twisted coproduct. -/
theorem rTensor_counit_twistComul (hφ : i12 k A φ * d1 k A φ = i23 k A φ * d2 k A φ) (a : A) :
    Coalgebra.counit.rTensor A (twistComul φ a) = 1 ⊗ₜ[k] a := by
  apply (TensorProduct.lid k A).injective
  rw [← e1_apply, twistComul_apply, map_mul, map_mul, e1_comul, e1_eq_algebraMap hφ,
    Algebra.commutes, mul_assoc, ← e1_eq_algebraMap hφ, ← map_mul, Units.mul_inv, map_one,
    mul_one]
  simp

/-- The counit is a right counit for the twisted coproduct. -/
theorem lTensor_counit_twistComul (hφ : i12 k A φ * d1 k A φ = i23 k A φ * d2 k A φ) (a : A) :
    Coalgebra.counit.lTensor A (twistComul φ a) = a ⊗ₜ[k] 1 := by
  apply (TensorProduct.rid k A).injective
  rw [← e2_apply, twistComul_apply, map_mul, map_mul, e2_comul, e2_eq_algebraMap hφ,
    Algebra.commutes, mul_assoc, ← e2_eq_algebraMap hφ, ← map_mul, Units.mul_inv, map_one,
    mul_one]
  simp

end Counit

section Coboundary

/-- A group identity used for the coboundary: if `w₁` commutes with `w₂`, `w₃` and `y`, then the
product `w₁ * w₂ * x⁻¹ * (x * w₃ * z⁻¹)` equals `w₂ * w₃ * y⁻¹ * (w₁ * y * z⁻¹)`. -/
theorem coboundary_aux {G : Type*} [Group G] {w₁ w₂ w₃ x y z : G} (h₁₂ : Commute w₁ w₂)
    (h₁₃ : Commute w₁ w₃) (h₁y : Commute w₁ y) :
    w₁ * w₂ * x⁻¹ * (x * w₃ * z⁻¹) = w₂ * w₃ * y⁻¹ * (w₁ * y * z⁻¹) := by
  have e₁ : y⁻¹ * (w₁ * y) = w₁ := by rw [h₁y.eq, inv_mul_cancel_left]
  have e₂ : w₂ * w₃ * w₁ = w₁ * w₂ * w₃ := by
    rw [mul_assoc, ← h₁₃.eq, ← mul_assoc, ← h₁₂.eq]
  calc w₁ * w₂ * x⁻¹ * (x * w₃ * z⁻¹) = w₁ * w₂ * w₃ * z⁻¹ := by group
    _ = w₂ * w₃ * w₁ * z⁻¹ := by rw [e₂]
    _ = w₂ * w₃ * (y⁻¹ * (w₁ * y)) * z⁻¹ := by rw [e₁]
    _ = _ := by group

/-- An element `a` on the first leg commutes with every two-tensor placed on legs `2, 3`. -/
theorem commute_tmul_one_i23 (a : A) (x : A ⊗[k] A) :
    Commute ((a ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A)) (i23 k A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simpa using hx.add_right hy

variable (k) in
/-- The coboundary of a unit `u` of `A`: the unit `(u ⊗ u) Δ₀(u)⁻¹` of `A ⊗ A`. -/
def coboundary (u : Aˣ) : (A ⊗[k] A)ˣ :=
  mapUnit (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) u *
    mapUnit (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) u *
      (mapUnit (Bialgebra.comulAlgHom k A) u)⁻¹

variable (u : Aˣ)

/-- The underlying element of the coboundary of a unit `u` is `(u ⊗ u) * Δ u⁻¹`, with `Δ` the
coproduct. -/
theorem coboundary_val : (coboundary k u : A ⊗[k] A) =
    (u : A) ⊗ₜ (u : A) * Coalgebra.comul ((u⁻¹ : Aˣ) : A) := by
  simp [coboundary, Algebra.TensorProduct.tmul_mul_tmul]

/-- The underlying element of the inverse of the coboundary of a unit `u` is `Δ u * (u⁻¹ ⊗ u⁻¹)`,
with `Δ` the coproduct. -/
theorem coboundary_inv_val : (((coboundary k u)⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) =
    Coalgebra.comul (R := k) (u : A) * ((u⁻¹ : Aˣ) : A) ⊗ₜ[k] ((u⁻¹ : Aˣ) : A) := by
  simp [coboundary, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]

/-- The coboundary of a unit satisfies the cocycle condition. -/
theorem coboundary_cocycle :
    i12 k A (coboundary k u) * d1 k A (coboundary k u) =
      i23 k A (coboundary k u) * d2 k A (coboundary k u) := by
  have e : ∀ f : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A, mapUnit f (coboundary k u) =
      mapUnit f (mapUnit (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) u) *
        mapUnit f (mapUnit (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) u) *
          (mapUnit f (mapUnit (Bialgebra.comulAlgHom k A) u))⁻¹ := fun f => by
    simp only [coboundary, mapUnit, map_mul, map_inv]
  have h1 : mapUnit (d1 k A) (mapUnit (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) u) =
      mapUnit (i12 k A) (mapUnit (Bialgebra.comulAlgHom k A) u) :=
    Units.ext (by simp [i12_apply])
  have h2 : mapUnit (i23 k A) (mapUnit (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) u) =
      mapUnit (i12 k A) (mapUnit (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) u) :=
    Units.ext (by simp [i12_apply])
  have h3 : mapUnit (i23 k A)
      (mapUnit (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) u) =
      mapUnit (d1 k A) (mapUnit (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) u) :=
    Units.ext (by simp [Algebra.TensorProduct.one_def])
  have h4 : mapUnit (d2 k A) (mapUnit (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) u) =
      mapUnit (i12 k A) (mapUnit (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) u) :=
    Units.ext (by simp [i12_apply, Algebra.TensorProduct.one_def])
  have h5 : mapUnit (d2 k A)
      (mapUnit (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) u) =
      mapUnit (i23 k A) (mapUnit (Bialgebra.comulAlgHom k A) u) :=
    Units.ext (by simp [i23_apply])
  have h6 : mapUnit (d2 k A) (mapUnit (Bialgebra.comulAlgHom k A) u) =
      mapUnit (d1 k A) (mapUnit (Bialgebra.comulAlgHom k A) u) :=
    Units.ext (d1_comul _).symm
  have c12 : Commute
      (mapUnit (i12 k A) (mapUnit (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) u))
      (mapUnit (i12 k A) (mapUnit (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) u)) :=
    Units.ext (by simp [i12_apply, Algebra.TensorProduct.tmul_mul_tmul])
  have c13 : Commute
      (mapUnit (i12 k A) (mapUnit (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) u))
      (mapUnit (d1 k A) (mapUnit (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A) u)) :=
    Units.ext (by simp [i12_apply, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.one_def])
  have c1y : Commute
      (mapUnit (i12 k A) (mapUnit (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A) u))
      (mapUnit (i23 k A) (mapUnit (Bialgebra.comulAlgHom k A) u)) :=
    Units.ext (by simpa [i12_apply] using (commute_tmul_one_i23 (u : A) _).eq)
  have key := coboundary_aux c12 c13 c1y (x := mapUnit (i12 k A)
    (mapUnit (Bialgebra.comulAlgHom k A) u)) (z := mapUnit (d1 k A)
    (mapUnit (Bialgebra.comulAlgHom k A) u))
  have hu : mapUnit (i12 k A) (coboundary k u) * mapUnit (d1 k A) (coboundary k u) =
      mapUnit (i23 k A) (coboundary k u) * mapUnit (d2 k A) (coboundary k u) := by
    rw [e, e, e, e, h1, h2, h3, h4, h5, h6]
    exact key
  exact congrArg Units.val hu

/-- The coproduct `a ↦ (u ⊗ u) Δ₀(u⁻¹ a u) (u ⊗ u)⁻¹`. -/
def coboundaryComul : A →ₗ[k] A ⊗[k] A :=
  LinearMap.mulLeft k ((u : A) ⊗ₜ[k] (u : A)) ∘ₗ
    LinearMap.mulRight k (((u⁻¹ : Aˣ) : A) ⊗ₜ[k] ((u⁻¹ : Aˣ) : A)) ∘ₗ Coalgebra.comul ∘ₗ
      LinearMap.mulLeft k ((u⁻¹ : Aˣ) : A) ∘ₗ LinearMap.mulRight k (u : A)

/-- The map `coboundaryComul u` sends `a` to `(u ⊗ u) * Δ (u⁻¹ * a * u) * (u⁻¹ ⊗ u⁻¹)`, with `Δ` the
coproduct. -/
theorem coboundaryComul_apply (a : A) : coboundaryComul (k := k) u a =
    (u : A) ⊗ₜ (u : A) * Coalgebra.comul (((u⁻¹ : Aˣ) : A) * a * u) *
      ((u⁻¹ : Aˣ) : A) ⊗ₜ ((u⁻¹ : Aˣ) : A) := by
  simp [coboundaryComul, mul_assoc]

/-- Twisting by the coboundary of `u` conjugates the coproduct. -/
theorem twistComul_coboundary : twistComul (coboundary k u) = coboundaryComul u := by
  ext a
  rw [twistComul_apply, coboundaryComul_apply, coboundary_val, coboundary_inv_val]
  simp only [Bialgebra.comul_mul, mul_assoc]

/-- For a cocommutative bialgebra, the coboundary of a unit is symmetric, so that the
element `φ₂₁ φ⁻¹` is `1`. -/
theorem twistR_coboundary [Coalgebra.IsCocomm k A] : twistR (coboundary k u) = 1 := by
  rw [twistR, coboundary_val, map_mul, τ_tmul, τ_apply, Coalgebra.comm_comul, ← coboundary_val,
    Units.mul_inv]

end Coboundary

section Central

variable (φ : (A ⊗[k] A)ˣ)

/-- Twisting by a unit that commutes with every coproduct does not change the coproduct. -/
theorem twistComul_eq_comul (h : ∀ a : A, Commute (φ : A ⊗[k] A) (Coalgebra.comul a)) :
    twistComul φ = Coalgebra.comul := by
  ext a
  rw [twistComul_apply, (h a).eq, mul_assoc, Units.mul_inv, mul_one]

/-- For a symmetric unit `φ` the element `φ₂₁ φ⁻¹` is `1`. -/
theorem twistR_eq_one (h : τ k A φ = φ) : twistR φ = 1 := by
  rw [twistR, h, Units.mul_inv]

/-- Every scalar satisfies the cocycle condition. -/
theorem algebraMap_cocycle (c : k) :
    i12 k A (algebraMap k (A ⊗[k] A) c) * d1 k A (algebraMap k (A ⊗[k] A) c) =
      i23 k A (algebraMap k (A ⊗[k] A) c) * d2 k A (algebraMap k (A ⊗[k] A) c) := by
  simp only [AlgHom.commutes]

end Central

end Hopf.TwistLegs
