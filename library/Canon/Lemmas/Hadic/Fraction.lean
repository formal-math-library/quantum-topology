/-
Extension of scalars of algebras over a power series ring to its field of fractions.
-/
import Canon.Lemmas.Hadic.TensorBasis
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Extension of scalars to the field of fractions of `k⟦X⟧`

Let `k` be a field and `K` the field of fractions of the power series ring `k⟦X⟧`.  For a
`k⟦X⟧`-algebra `A` the algebra `K ⊗ A` is an algebra over `K`, and `A` embeds into it as soon
as `A` has no `X`-torsion, for instance when `A` has a topological basis.  Identities between
elements of `A`, or of a completed tensor product `A ⊗̂ B`, can then be checked in an algebra
over a field.

This file gives the map `a ↦ 1 ⊗ a`, its injectivity, the functoriality of `K ⊗ A` in `A`,
and, for `K`-algebras `U₁`, `U₂` with comparison maps `ψ₁ : U₁ → K ⊗ A`, `ψ₂ : U₂ → K ⊗ B`,
the comparison map `U₁ ⊗ U₂ → K ⊗ (A ⊗̂ B)` from the algebraic tensor product over `K` to the
extension of scalars of the completed tensor product.

## Main definitions and results

* `Hadic.fracMk k A`: the map `a ↦ 1 ⊗ a`.
* `Hadic.fracMk_injective`, `Hadic.IsTopologicalBasis.fracMk_injective`: it is injective when
  `A` has no `X`-torsion, in particular when `A` has a topological basis.
* `Hadic.fracMap k f`: the map `K ⊗ A → K ⊗ B` induced by `f : A → B`.
* `Hadic.fracTensor k ψ₁ ψ₂`: the tensor product of two comparison maps.
-/

open PowerSeries TensorProduct

namespace Hadic

section Frac

variable (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k⟦X⟧ A]

/-- The map `a ↦ 1 ⊗ a` from a `k⟦X⟧`-algebra `A` to its extension of scalars to the field of
fractions of `k⟦X⟧`. -/
noncomputable def fracMk : A →ₐ[k⟦X⟧] FractionRing k⟦X⟧ ⊗[k⟦X⟧] A :=
  Algebra.TensorProduct.includeRight

variable {A}

/-- Scalars of `k⟦X⟧` act on `1 ⊗ a` through the field of fractions. -/
theorem algebraMap_smul_fracMk (r : k⟦X⟧) (a : A) :
    algebraMap k⟦X⟧ (FractionRing k⟦X⟧) r • fracMk k A a = fracMk k A (r • a) := by
  rw [map_smul, algebraMap_smul]

/-- An algebra over `k⟦X⟧` without `X`-torsion embeds into its extension of scalars to the field
of fractions. -/
theorem fracMk_injective (h : ∀ (n : ℕ) (x : A), (X ^ n : k⟦X⟧) • x = 0 → x = 0) :
    Function.Injective (fracMk k A) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hloc : IsLocalizedModule (nonZeroDivisors k⟦X⟧)
      (TensorProduct.mk k⟦X⟧ (FractionRing k⟦X⟧) A 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors k⟦X⟧) (FractionRing k⟦X⟧) _).mpr
      (TensorProduct.isBaseChange k⟦X⟧ A (FractionRing k⟦X⟧))
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors k⟦X⟧)
    (TensorProduct.mk k⟦X⟧ (FractionRing k⟦X⟧) A 1)).mp ha
  have hs0 : (s : k⟦X⟧) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have h1 : (s : k⟦X⟧) = X ^ (s : k⟦X⟧).order.toNat * divXPowOrder (s : k⟦X⟧) :=
    X_pow_order_mul_divXPowOrder.symm
  have h2 : IsUnit (divXPowOrder (s : k⟦X⟧)) := isUnit_divided_by_X_pow_order hs0
  have h3 : (X ^ (s : k⟦X⟧).order.toNat : k⟦X⟧) • (divXPowOrder (s : k⟦X⟧) • a) = 0 := by
    rw [smul_smul, ← h1]
    exact hs
  have h4 := h _ _ h3
  exact (h2.smul_eq_zero).mp h4

/-- An algebra over `k⟦X⟧` with a topological basis embeds into its extension of scalars to
the field of fractions. -/
theorem IsTopologicalBasis.fracMk_injective {ι : Type*} {e : ι → A}
    (he : IsTopologicalBasis k e) : Function.Injective (fracMk k A) :=
  Hadic.fracMk_injective k fun _ _ h => he.eq_zero_of_X_pow_smul_eq_zero h

variable {B D : Type*} [Ring B] [Algebra k⟦X⟧ B] [Ring D] [Algebra k⟦X⟧ D]

/-- The extension of scalars to the field of fractions of a map of `k⟦X⟧`-algebras. -/
noncomputable def fracMap (f : A →ₐ[k⟦X⟧] B) :
    FractionRing k⟦X⟧ ⊗[k⟦X⟧] A →ₐ[FractionRing k⟦X⟧] FractionRing k⟦X⟧ ⊗[k⟦X⟧] B :=
  Algebra.TensorProduct.map (AlgHom.id (FractionRing k⟦X⟧) (FractionRing k⟦X⟧)) f

/-- The induced map sends `c ⊗ a` to `c ⊗ f a`. -/
theorem fracMap_tmul (f : A →ₐ[k⟦X⟧] B) (c : FractionRing k⟦X⟧) (a : A) :
    fracMap k f (c ⊗ₜ[k⟦X⟧] a) = c ⊗ₜ[k⟦X⟧] f a := rfl

/-- The induced map sends `1 ⊗ a` to `1 ⊗ f a`. -/
theorem fracMap_fracMk (f : A →ₐ[k⟦X⟧] B) (a : A) :
    fracMap k f (fracMk k A a) = fracMk k B (f a) := rfl

/-- The images of the two factors in the extension of scalars of a completed tensor product
commute. -/
theorem commute_fracMap_inl_inr (x : FractionRing k⟦X⟧ ⊗[k⟦X⟧] A)
    (y : FractionRing k⟦X⟧ ⊗[k⟦X⟧] B) :
    Commute (fracMap k (inl k A B) x) (fracMap k (inr k A B) y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂
  | tmul c a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
    | tmul c' b =>
      rw [commute_iff_eq, fracMap_tmul, fracMap_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, inl_mul_inr, inr_mul_inl, mul_comm]

variable {U₁ U₂ U₁' U₂' : Type*} [Ring U₁] [Algebra (FractionRing k⟦X⟧) U₁] [Ring U₂]
  [Algebra (FractionRing k⟦X⟧) U₂] [Ring U₁'] [Algebra (FractionRing k⟦X⟧) U₁'] [Ring U₂']
  [Algebra (FractionRing k⟦X⟧) U₂']
  {A' B' : Type*} [Ring A'] [Algebra k⟦X⟧ A'] [Ring B'] [Algebra k⟦X⟧ B']

/-- The tensor product of two comparison maps: for algebras `U₁`, `U₂` over the field of
fractions `K` of `k⟦X⟧` with `K`-algebra maps `ψ₁ : U₁ → K ⊗ A`, `ψ₂ : U₂ → K ⊗ B`, the
`K`-algebra map `U₁ ⊗ U₂ → K ⊗ (A ⊗̂ B)` sending `x ⊗ y` to the product of the images of
`ψ₁ x` and `ψ₂ y` under the two inclusions. -/
noncomputable def fracTensor (ψ₁ : U₁ →ₐ[FractionRing k⟦X⟧] FractionRing k⟦X⟧ ⊗[k⟦X⟧] A)
    (ψ₂ : U₂ →ₐ[FractionRing k⟦X⟧] FractionRing k⟦X⟧ ⊗[k⟦X⟧] B) :
    U₁ ⊗[FractionRing k⟦X⟧] U₂ →ₐ[FractionRing k⟦X⟧]
      FractionRing k⟦X⟧ ⊗[k⟦X⟧] completedTensor k A B :=
  Algebra.TensorProduct.lift ((fracMap k (inl k A B)).comp ψ₁) ((fracMap k (inr k A B)).comp ψ₂)
    fun x y => commute_fracMap_inl_inr k (ψ₁ x) (ψ₂ y)

/-- The tensor product of two comparison maps on a pure tensor. -/
theorem fracTensor_tmul (ψ₁ : U₁ →ₐ[FractionRing k⟦X⟧] FractionRing k⟦X⟧ ⊗[k⟦X⟧] A)
    (ψ₂ : U₂ →ₐ[FractionRing k⟦X⟧] FractionRing k⟦X⟧ ⊗[k⟦X⟧] B) (x : U₁) (y : U₂) :
    fracTensor k ψ₁ ψ₂ (x ⊗ₜ[FractionRing k⟦X⟧] y) =
      fracMap k (inl k A B) (ψ₁ x) * fracMap k (inr k A B) (ψ₂ y) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- On a pure tensor of elements whose images are `1 ⊗ a` and `1 ⊗ b`, the tensor product of
two comparison maps is `1 ⊗ (a ⊗̂ b)`. -/
theorem fracTensor_tmul_of_eq (ψ₁ : U₁ →ₐ[FractionRing k⟦X⟧] FractionRing k⟦X⟧ ⊗[k⟦X⟧] A)
    (ψ₂ : U₂ →ₐ[FractionRing k⟦X⟧] FractionRing k⟦X⟧ ⊗[k⟦X⟧] B) {x : U₁} {y : U₂} {a : A}
    {b : B} (hx : ψ₁ x = fracMk k A a) (hy : ψ₂ y = fracMk k B b) :
    fracTensor k ψ₁ ψ₂ (x ⊗ₜ[FractionRing k⟦X⟧] y) = fracMk k _ (tmul k a b) := by
  rw [fracTensor_tmul, hx, hy, fracMap_fracMk, fracMap_fracMk, ← map_mul, inl_mul_inr]

end Frac

end Hadic
