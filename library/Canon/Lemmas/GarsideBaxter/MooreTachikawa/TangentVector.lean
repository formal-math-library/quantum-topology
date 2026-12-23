/-
Tangent vectors at the points of an algebra with values in a field.
-/
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Complex.Basic

/-!
# Tangent vectors

A tangent vector at a point `φ` with values in a field is a linear form that obeys the rule of
Leibniz at `φ`, or what is the same a point with values in the dual numbers over `φ`.  The
brackets with the elements of a Poisson algebra give tangent vectors at each point.

## Main definitions

* `GarsideBaxter.MooreTachikawa.IsTangentAt φ δ`: the property.
* `GarsideBaxter.MooreTachikawa.tangentSpace φ`: the space of these vectors.
* `GarsideBaxter.MooreTachikawa.dualPoint φ δ h`: the point with values in the dual numbers.

## Main results

* `GarsideBaxter.MooreTachikawa.IsTangentAt.eq_of_adjoin`: a vector is determined on generators.
* `GarsideBaxter.MooreTachikawa.isTangentAt_of_mem_span`: combinations of Hamiltonian vectors.
-/

noncomputable section

namespace GarsideBaxter.MooreTachikawa

variable {A : Type} [CommRing A] [Algebra ℂ A] {K : Type} [Field K] [Algebra ℂ K]
  {φ : A →ₐ[ℂ] K} {δ : A →ₗ[ℂ] K}

/-- A linear map to `K` that is a tangent vector at the point `φ` with values in `K`. -/
def IsTangentAt (φ : A →ₐ[ℂ] K) (δ : A →ₗ[ℂ] K) : Prop :=
  ∀ a b, δ (a * b) = φ a * δ b + δ a * φ b

/-- A tangent vector kills one. -/
theorem IsTangentAt.map_one_eq_zero (hδ : IsTangentAt φ δ) : δ 1 = 0 := by
  have h := hδ 1 1
  rwa [one_mul, map_one φ, one_mul, mul_one, left_eq_add] at h

/-- The tangent vectors at a point form a space over its field. -/
def tangentSpace (φ : A →ₐ[ℂ] K) : Submodule K (A →ₗ[ℂ] K) where
  carrier := {δ | IsTangentAt φ δ}
  add_mem' := fun {v w} hv hw a b ↦ by simp [hv a b, hw a b]; ring
  zero_mem' := fun a b ↦ by simp
  smul_mem' := fun t v hv a b ↦ by simp [hv a b]; ring

/-- A tangent vector is determined by its values at generators. -/
theorem IsTangentAt.eq_of_adjoin {δ' : A →ₗ[ℂ] K} (hδ : IsTangentAt φ δ) (hδ' : IsTangentAt φ δ')
    {s : Set A} (hs : Algebra.adjoin ℂ s = ⊤) (h : ∀ a ∈ s, δ a = δ' a) : δ = δ' := by
  refine LinearMap.ext fun a ↦ ?_
  induction hs.ge (Algebra.mem_top (x := a)) using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hδ.map_one_eq_zero,
      hδ'.map_one_eq_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [hδ, hδ', hx, hy]

/-- The bracket with an element gives a tangent vector at each point. -/
theorem isTangentAt_bracket {P : PoissonAlgebra ℂ A} (φ : A →ₐ[ℂ] K) (h : A) :
    IsTangentAt φ (φ.toLinearMap ∘ₗ P.bracket h) := fun a b ↦ by
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, P.leibniz, map_add, map_mul]
  ring

/-- Combinations of Hamiltonian vectors are tangent vectors. -/
theorem isTangentAt_of_mem_span {P : PoissonAlgebra ℂ A}
    (h : δ ∈ Submodule.span K (Set.range fun a ↦ φ.toLinearMap ∘ₗ P.bracket a)) :
    IsTangentAt φ δ :=
  Submodule.span_le (p := tangentSpace φ).2 (Set.range_subset_iff.2 (isTangentAt_bracket φ)) h

/-- The point with values in the dual numbers of a tangent vector. -/
def dualPoint (φ : A →ₐ[ℂ] K) (δ : A →ₗ[ℂ] K) (hδ : IsTangentAt φ δ) :
    A →ₐ[ℂ] DualNumber K :=
  AlgHom.ofLinearMap
    { toFun := fun a ↦ TrivSqZeroExt.inl (φ a) + TrivSqZeroExt.inr (δ a)
      map_add' := fun a b ↦ TrivSqZeroExt.ext (by simp) (by simp)
      map_smul' := fun c a ↦ TrivSqZeroExt.ext (by simp) (by simp) }
    (TrivSqZeroExt.ext (by simp) (by simp [hδ.map_one_eq_zero]))
    fun a b ↦ TrivSqZeroExt.ext (by simp) (by simp [hδ a b])

/-- The two components of the point of a tangent vector. -/
theorem dualPoint_apply (φ : A →ₐ[ℂ] K) (δ : A →ₗ[ℂ] K) (hδ : IsTangentAt φ δ) (a : A) :
    dualPoint φ δ hδ a = TrivSqZeroExt.inl (φ a) + TrivSqZeroExt.inr (δ a) :=
  rfl

end GarsideBaxter.MooreTachikawa
