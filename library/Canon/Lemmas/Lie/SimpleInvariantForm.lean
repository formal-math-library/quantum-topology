import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Invariant forms on simple Lie algebras

Over an algebraically closed field a simple Lie algebra with nondegenerate Killing form has,
up to a scalar, only one invariant bilinear form.

## Main results

* `LieAlgebra.IsSimple.exists_eq_mul_killingForm`: a nondegenerate invariant form is a nonzero
  multiple of the Killing form.
-/

noncomputable section

namespace LieAlgebra.IsSimple

open Module

variable {K g : Type*} [Field K] [IsAlgClosed K] [LieRing g] [LieAlgebra K g]
  [FiniteDimensional K g] [IsKilling K g] [IsSimple K g]

/-- A nondegenerate invariant bilinear form on a simple Lie algebra over an algebraically closed
field is a nonzero multiple of the Killing form. -/
theorem exists_eq_mul_killingForm {B : LinearMap.BilinForm K g} (hB : B.Nondegenerate)
    (hinv : B.lieInvariant g) :
    ∃ c : K, c ≠ 0 ∧ ∀ x y, B x y = c * killingForm K g x y := by
  have hκ : (killingForm K g).Nondegenerate := IsKilling.killingForm_nondegenerate K g
  have : Nontrivial g := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact IsSimple.non_abelian (R := K) (L := g) ⟨fun x y ↦ Subsingleton.elim _ _⟩
  let A : Module.End K g := ((killingForm K g).toDual hκ).symm.toLinearMap ∘ₗ B
  have hA : ∀ x y, killingForm K g (A x) y = B x y := fun x y ↦
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := hκ) (B x) y
  have hcomm : ∀ x y, A ⁅x, y⁆ = ⁅x, A y⁆ := fun x y ↦ by
    refine sub_eq_zero.mp (hκ.1 _ fun z ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, hA, hinv,
      LieModule.traceForm_lieInvariant K g g x (A y) z, hA, sub_self]
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue A
  let I : LieIdeal K g :=
    { A.eigenspace c with
      lie_mem := fun {x y} hy ↦ by
        change ⁅x, y⁆ ∈ A.eigenspace c
        change y ∈ A.eigenspace c at hy
        rw [Module.End.mem_eigenspace_iff] at hy ⊢
        rw [hcomm, hy, lie_smul] }
  have hI : I = ⊤ := by
    refine (IsSimple.eq_bot_or_eq_top I).resolve_left fun h ↦ hc ?_
    exact (LieSubmodule.toSubmodule_eq_bot I).mpr h
  have hall : ∀ x, A x = c • x := fun x ↦ by
    have hx : x ∈ I := by rw [hI]; exact LieSubmodule.mem_top x
    exact Module.End.mem_eigenspace_iff.mp hx
  have hBκ : ∀ x y, B x y = c * killingForm K g x y := fun x y ↦ by
    rw [← hA, hall, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨c, fun h0 ↦ ?_, hBκ⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : g)
  exact hx (hB.1 x fun y ↦ by rw [hBκ, h0, zero_mul])

end LieAlgebra.IsSimple
