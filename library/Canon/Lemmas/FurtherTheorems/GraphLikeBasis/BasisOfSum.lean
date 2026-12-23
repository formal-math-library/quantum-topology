/-
A basis of a module that is a sum of others.
-/
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.StdBasis

/-!
# Bases of direct sums given by maps in and out

Maps `t c` into a module and `r c` out of it, inverse to each other up to units, present it as the
direct sum of finitely many modules, and bases of these give a basis of it.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_basis_of_sum`.
-/

open Module

namespace FurtherTheorems.GraphLikeBasis

/-- The images of bases under maps that make a module a direct sum are a basis of it. -/
theorem exists_basis_of_sum {R : Type*} [CommRing R] {C : Type*} [Fintype C]
    {M : Type*} [AddCommGroup M] [Module R M] {N : C → Type*} [∀ c, AddCommGroup (N c)]
    [∀ c, Module R (N c)] (t : ∀ c, N c →ₗ[R] M) (r : ∀ c, M →ₗ[R] N c) (u : C → Rˣ)
    (hrt : ∀ c x, r c (t c x) = u c • x) (hrt' : ∀ c c', c ≠ c' → ∀ x, r c (t c' x) = 0)
    (htr : ∀ x, ∑ c, (u c)⁻¹ • t c (r c x) = x) {ι : C → Type*} (b : ∀ c, Basis (ι c) R (N c)) :
    ∃ b' : Basis (Σ c, ι c) R M, ∀ c i, b' ⟨c, i⟩ = t c (b c i) := by
  classical
  have key : ∀ c y, ∑ c', t c' (Pi.single c y c') = t c y := fun c y => by
    rw [Finset.sum_eq_single c (fun c' _ h => by rw [Pi.single_eq_of_ne h, map_zero])
      (fun h => absurd (Finset.mem_univ c) h), Pi.single_eq_same]
  let e : M ≃ₗ[R] ∀ c, N c :=
    LinearEquiv.ofLinearMap (LinearMap.pi fun c => (u c)⁻¹ • r c) (LinearMap.lsum R N R t)
      (by
        ext c x c'
        rcases eq_or_ne c' c with rfl | h
        · simp [key, hrt]
        · simp [key, hrt' _ _ h, h])
      (by
        ext x
        simpa using htr x)
  refine ⟨(Pi.basis b).map e.symm, fun c i => ?_⟩
  rw [Basis.map_apply, Pi.basis_apply]
  simp [e, key]

end FurtherTheorems.GraphLikeBasis
