import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Finite-dimensional star algebras with a positive definite functional

A finite-dimensional complex `*`-algebra with a positive definite functional acts faithfully on a
finite-dimensional Hilbert space, so it is a C*-algebra.  Hence `a* a` is bounded by a scalar in the
order of the algebra: a multiple of the unit is `a* a + d* d` for some `d`.
-/

namespace Published2.FiniteDimensionalStarAlgebra

open scoped ComplexOrder ComplexConjugate InnerProductSpace

/-- In a C*-algebra every `a* a` is bounded by a scalar. -/
theorem exists_add_eq_norm_sq_smul_one {B : Type*} [CStarAlgebra B] (a : B) :
    ∃ d : B, star a * a + star d * d = ((‖a‖ ^ 2 : ℝ) : ℂ) • 1 := by
  let _ := CStarAlgebra.spectralOrder B
  let _ := CStarAlgebra.spectralOrderedRing B
  obtain ⟨d, hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1
    (sub_nonneg.2 (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := a)))
  exact ⟨d, by rw [← hd, add_sub_cancel, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]⟩

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- The inner product of a positive definite functional. -/
@[instance_reducible]
private def core (φ : A →ₗ[ℂ] ℂ) (hs : ∀ a, φ (star a) = conj (φ a))
    (hφ : ∀ a, a ≠ 0 → 0 < φ (star a * a)) : InnerProductSpace.Core ℂ A where
  inner a b := φ (star a * b)
  conj_inner_symm a b := by rw [← hs, star_mul, star_star]
  re_inner_nonneg a := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (Complex.le_def.1 (hφ a ha).le).1
  add_left a b c := by rw [star_add, add_mul, map_add]
  smul_left a b r := by rw [star_smul, smul_mul_assoc, map_smul, smul_eq_mul, Complex.star_def]
  definite a h := by
    by_contra ha
    exact (hφ a ha).ne' h

/-- In a finite-dimensional `*`-algebra with a positive definite functional every `a* a` is bounded
by a scalar. -/
theorem exists_add_eq_smul_one [FiniteDimensional ℂ A] {φ : A →ₗ[ℂ] ℂ}
    (hs : ∀ a, φ (star a) = conj (φ a)) (hφ : ∀ a, a ≠ 0 → 0 < φ (star a * a)) (a : A) :
    ∃ (c : ℝ) (d : A), star a * a + star d * d = (c : ℂ) • 1 := by
  let _ : NormedAddCommGroup A := (core φ hs hφ).toNormedAddCommGroup
  let _ : InnerProductSpace ℂ A := .ofCore (core φ hs hφ).toCore
  have : CompleteSpace A := FiniteDimensional.complete ℂ A
  have hin (a b : A) : ⟪a, b⟫_ℂ = φ (star a * b) := rfl
  let L : A →⋆ₐ[ℂ] (A →L[ℂ] A) :=
    { toFun a := LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ a)
      map_one' := by ext; simp
      map_mul' a b := by ext; simp
      map_zero' := by ext; simp
      map_add' a b := by ext; simp [add_mul]
      commutes' r := by ext; simp [Algebra.algebraMap_eq_smul_one]
      map_star' a := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
        intro x y
        simp [hin, mul_assoc] }
  have hL (a : A) : L a 1 = a := mul_one a
  have : FiniteDimensional ℂ L.range := Module.Finite.range L.toAlgHom.toLinearMap
  have : IsClosed (L.range : Set (A →L[ℂ] A)) :=
    L.range.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  obtain ⟨⟨_, d, rfl⟩, hd⟩ := exists_add_eq_norm_sq_smul_one (⟨L a, a, rfl⟩ : L.range)
  refine ⟨‖L a‖ ^ 2, d, ?_⟩
  have h : L (star a * a + star d * d) = L (((‖L a‖ ^ 2 : ℝ) : ℂ) • 1) := by
    rw [map_add, map_mul, map_mul, map_star, map_star, map_smul, map_one]
    exact congrArg Subtype.val hd
  rw [← hL (star a * a + _), h, hL]

end Published2.FiniteDimensionalStarAlgebra
