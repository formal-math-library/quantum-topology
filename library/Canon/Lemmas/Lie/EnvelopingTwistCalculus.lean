import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic

/-!
# First-order calculus of a twist of `U(g)` by `x ⊗ y²`

Let `x`, `y` be elements of a Lie algebra `g` with `[y, x] = y`. Twisting the comultiplication of
`U(g)` by `1 + h x ⊗ y²` changes it, to first order in `h`, by the commutator with `x ⊗ y²`, and
makes it coassociative only up to an element whose term of index `1` is `2 x ⊗ y ⊗ y`. This file
holds the identities in `U(g)` and its tensor powers behind these statements, and what is needed
to apply them to the two by two matrices with `x = E₂₂`, `y = E₁₂`.

## Main results

* `UniversalEnvelopingAlgebra.tmul_mul_comul_sub`: `[x ⊗ y², Δ(x)] = 2 x ⊗ y²`.
* `UniversalEnvelopingAlgebra.smul_tmul_tmul_mul_comul_comul_sub`:
  `[c x ⊗ y ⊗ y, (id ⊗ Δ)(Δ(x))] = 2c x ⊗ y ⊗ y`.
* `UniversalEnvelopingAlgebra.map_comul_sub_assoc_map_comul`: if `D(1) = 0` and
  `D(x) = c x ⊗ y²`, the term of index `1` of `(id ⊗ Δ)Δ - (Δ ⊗ id)Δ` at `x`, for
  `Δ = Δ₀ + h D + ⋯`, is `2c x ⊗ y ⊗ y`.
* `UniversalEnvelopingAlgebra.smul_tmul_tmul_eq_zero`: for an associative algebra `B` with linear
  forms taking the value `1` at `a` and `b`, a multiple `c a ⊗ b ⊗ b` in the threefold tensor
  power of `U(B)` is zero only if `c = 0`.
* `Matrix.lie_single_zero_one_single_one_one`: `[E₁₂, E₂₂] = E₁₂` in the two by two matrices.
-/

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace UniversalEnvelopingAlgebra

attribute [-simp] UniversalEnvelopingAlgebra.ι_apply

section Twist

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g] {x y : g}

/-- `Δ(v) = v ⊗ 1 + 1 ⊗ v` for `v` in `g`. -/
theorem comul_ι_eq (v : g) : Coalgebra.comul (R := k) (ι k v) =
    ι k v ⊗ₜ[k] 1 + 1 ⊗ₜ[k] ι k v := by
  change comulAlgHom k g (ι k v) = _
  rw [comulAlgHom, lift_ι_apply]
  rfl

/-- If `[y, x] = y` in `g`, then `y x = x y + y` in `U(g)`. -/
theorem ι_mul_ι_of_lie_eq (h : ⁅y, x⁆ = y) : ι k y * ι k x = ι k x * ι k y + ι k y := by
  have h1 := (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).map_lie y x
  rw [h, Ring.lie_def, eq_sub_iff_add_eq'] at h1
  exact h1.symm

/-- If `[y, x] = y` in `g`, then `[y², x] = 2 y²` in `U(g)`. -/
theorem ι_mul_ι_mul_ι_sub (h : ⁅y, x⁆ = y) :
    ι k y * ι k y * ι k x - ι k x * (ι k y * ι k y) = (2 : k) • (ι k y * ι k y) := by
  have h1 := ι_mul_ι_of_lie_eq (k := k) h
  have h2 : ι k y * ι k y * ι k x = ι k x * (ι k y * ι k y) + ι k y * ι k y + ι k y * ι k y := by
    rw [mul_assoc, h1, mul_add, ← mul_assoc, h1, add_mul, mul_assoc]
  rw [h2, two_smul]
  abel

/-- `Δ(y²) = y² ⊗ 1 + 2 y ⊗ y + 1 ⊗ y²` for `y` in `g`. -/
theorem comul_ι_mul_self (y : g) : Coalgebra.comul (R := k) (ι k y * ι k y) =
    (ι k y * ι k y) ⊗ₜ[k] 1 + (2 : k) • (ι k y ⊗ₜ[k] ι k y) + 1 ⊗ₜ[k] (ι k y * ι k y) := by
  rw [Bialgebra.comul_mul, comul_ι_eq]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, two_smul]
  abel

/-- If `[y, x] = y` in `g`, then `[x ⊗ y², Δ(x)] = 2 x ⊗ y²` in `U(g) ⊗ U(g)`. -/
theorem tmul_mul_comul_sub (h : ⁅y, x⁆ = y) :
    (ι k x ⊗ₜ[k] (ι k y * ι k y)) * Coalgebra.comul (R := k) (ι k x) -
      Coalgebra.comul (R := k) (ι k x) * (ι k x ⊗ₜ[k] (ι k y * ι k y)) =
    (2 : k) • (ι k x ⊗ₜ[k] (ι k y * ι k y)) := by
  rw [comul_ι_eq, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, one_mul,
    add_sub_add_left_eq_sub, ← TensorProduct.tmul_sub, ι_mul_ι_mul_ι_sub h,
    TensorProduct.tmul_smul]

/-- `(id ⊗ Δ)(Δ(x)) = x ⊗ 1 ⊗ 1 + 1 ⊗ x ⊗ 1 + 1 ⊗ 1 ⊗ x` for `x` in `g`. -/
theorem map_comul_comul_ι (x : g) :
    TensorProduct.map LinearMap.id Coalgebra.comul (Coalgebra.comul (R := k) (ι k x)) =
      ι k x ⊗ₜ[k] (1 ⊗ₜ[k] 1) + 1 ⊗ₜ[k] (ι k x ⊗ₜ[k] 1) + 1 ⊗ₜ[k] (1 ⊗ₜ[k] ι k x) := by
  rw [comul_ι_eq, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, comul_ι_eq,
    Bialgebra.comul_one, LinearMap.id_apply, LinearMap.id_apply, TensorProduct.tmul_add,
    Algebra.TensorProduct.one_def, add_assoc]

/-- If `[y, x] = y` in `g`, then `[c x ⊗ y ⊗ y, (id ⊗ Δ)(Δ(x))] = 2c x ⊗ y ⊗ y` in the threefold
tensor power of `U(g)`. -/
theorem smul_tmul_tmul_mul_comul_comul_sub (h : ⁅y, x⁆ = y) (c : k) :
    (c • (ι k x ⊗ₜ[k] (ι k y ⊗ₜ[k] ι k y))) *
        TensorProduct.map LinearMap.id Coalgebra.comul (Coalgebra.comul (R := k) (ι k x)) -
      TensorProduct.map LinearMap.id Coalgebra.comul (Coalgebra.comul (R := k) (ι k x)) *
        (c • (ι k x ⊗ₜ[k] (ι k y ⊗ₜ[k] ι k y))) =
    (2 * c) • (ι k x ⊗ₜ[k] (ι k y ⊗ₜ[k] ι k y)) := by
  have h1 := ι_mul_ι_of_lie_eq (k := k) h
  rw [map_comul_comul_ι, smul_mul_assoc, mul_smul_comm, ← smul_sub, mul_comm 2 c, mul_smul]
  congr 1
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, h1,
    TensorProduct.tmul_add, TensorProduct.add_tmul, two_smul]
  abel

/-- The term of index `1` of `(id ⊗ Δ)Δ - (Δ ⊗ id)Δ` at `x`, for a comultiplication
`Δ = Δ₀ + h D + ⋯` on `U(g)` with `D(1) = 0` and `D(x) = c x ⊗ y²`: it is `2c x ⊗ y ⊗ y`. -/
theorem map_comul_sub_assoc_map_comul (x y : g)
    (D : UniversalEnvelopingAlgebra k g →ₗ[k]
      UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)
    (c : k) (hD : D 1 = 0)
    (hx : D (ι k x) = c • (ι k x ⊗ₜ[k] (ι k y * ι k y))) :
    TensorProduct.map LinearMap.id Coalgebra.comul (D (ι k x)) +
        TensorProduct.map LinearMap.id D (Coalgebra.comul (ι k x)) -
      TensorProduct.assoc k _ _ _
        (TensorProduct.map Coalgebra.comul LinearMap.id (D (ι k x)) +
          TensorProduct.map D LinearMap.id (Coalgebra.comul (ι k x))) =
    (2 * c) • (ι k x ⊗ₜ[k] (ι k y ⊗ₜ[k] ι k y)) := by
  rw [hx, comul_ι_eq]
  simp only [map_add, map_smul, TensorProduct.map_tmul, LinearMap.id_apply, hD, hx,
    comul_ι_mul_self, comul_ι_eq, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
    TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', TensorProduct.assoc_tmul, smul_add, add_zero, zero_add, mul_smul,
    two_smul]
  abel

end Twist

section OfAssociative

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]

/-- The algebra map `U(B) → B` that extends the identity of an associative algebra `B`, taken
as a Lie algebra with the commutator as bracket. -/
def ofAssociative : UniversalEnvelopingAlgebra k B →ₐ[k] B := lift k LieHom.id

/-- The map `ofAssociative` sends the image `ι k b` of an element `b` of `B` in the enveloping
algebra to `b`. -/
theorem ofAssociative_ι (b : B) : ofAssociative (ι k b) = b := by
  rw [ofAssociative, lift_ι_apply]
  rfl

/-- If `a` and `b` do not commute in `B`, their images do not commute in `U(B)`. -/
theorem ι_mul_ι_ne {a b : B} (h : a * b ≠ b * a) : ι k a * ι k b ≠ ι k b * ι k a := fun h1 =>
  h (by simpa only [map_mul, ofAssociative_ι] using congrArg (ofAssociative (k := k)) h1)

/-- If linear forms `φ`, `ψ` on `B` take the value `1` at `a`, `b`, then a multiple
`c a ⊗ b ⊗ b` in the threefold tensor power of `U(B)` is zero only if `c = 0`. -/
theorem smul_tmul_tmul_eq_zero (φ ψ : B →ₗ[k] k) {a b : B} (ha : φ a = 1) (hb : ψ b = 1) {c : k}
    (h : c • (ι k a ⊗ₜ[k] (ι k b ⊗ₜ[k] ι k b)) = 0) : c = 0 := by
  have h1 := congrArg (LinearMap.mul' k k ∘ₗ
    TensorProduct.map (φ ∘ₗ (ofAssociative (k := k) (B := B)).toLinearMap)
      (LinearMap.mul' k k ∘ₗ TensorProduct.map (ψ ∘ₗ (ofAssociative (k := k) (B := B)).toLinearMap)
        (ψ ∘ₗ (ofAssociative (k := k) (B := B)).toLinearMap))) h
  simpa [ofAssociative_ι, ha, hb] using h1

end OfAssociative

end UniversalEnvelopingAlgebra

/-- `[E₁₂, E₂₂] = E₁₂` in the two by two matrices over a ring. -/
theorem Matrix.lie_single_zero_one_single_one_one (R : Type*) [Ring R] :
    ⁅(Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) R),
      (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) R)⁆ = Matrix.single 0 1 1 := by
  rw [Ring.lie_def, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne (h := by decide), mul_one, sub_zero]
