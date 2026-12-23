/-
Functions on a group with vanishing derivatives along a subalgebra of the Lie algebra.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.AdjointExponential
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.WeylAction

/-!
# Functions that are constant along a connected subgroup

A function on `G = Spec H` killed by the invariant derivations of a subspace of `Lie G` differs
from its value at the unit by a function that vanishes on the subgroup which the subspace
generates.  So it is constant along the right translations by a torus if the derivations of the Lie
algebra of the torus kill it.

## Main results

* `FurtherTheory.sub_counit_mem_generatedIdeal`: the general statement.
* `FurtherTheory.apply_mul_torusPointHom_eq`: translations by a torus.
* `FurtherTheory.apply_mul_conj_eq`: translations by a conjugate of a torus.
-/

noncomputable section

open Coalgebra WithConv Module HopfAlgebra

universe u

namespace FurtherTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A function killed by the derivations of a subspace is constant modulo the functions that vanish
on the subgroup which it generates. -/
theorem sub_counit_mem_generatedIdeal {s : Submodule k (PointDerivation k H)} {f : H}
    (hf : ∀ ξ ∈ s, invariantDerivation k H ξ f = 0) :
    f - algebraMap k H (counit f) ∈ generatedIdeal s := by
  refine (mem_generatedIdeal s).2 fun φ hφ ↦ ?_
  have h : formTranslate k H φ f = φ.ofConv 1 • f := by
    induction hφ using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨ξ, hξ, rfl⟩ := hx
      rw [← invariantDerivation_apply, hf ξ hξ, ofConv_toConv, PointDerivation.toForm_one,
        zero_smul]
    | algebraMap r =>
      rw [AlgHom.commutes, Module.algebraMap_end_apply, Algebra.algebraMap_eq_smul_one]
      simp [LinearMap.convOne_apply]
    | add x y _ _ hx hy =>
      rw [map_add, LinearMap.add_apply, hx, hy, ← add_smul]
      rfl
    | mul x y _ _ hx hy =>
      rw [map_mul, Module.End.mul_apply, hy, map_smul, hx, smul_smul, LinearMap.convMul_apply,
        Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      simp [mul_comm]
  rw [map_sub, ← counit_formTranslate, h, map_smul, Algebra.algebraMap_eq_smul_one, map_smul,
    smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [IsAlgClosed k]
  [CharZero k] {φ : H →ₐc[k] AddMonoidAlgebra k X}

/-- A function killed by the derivations of the Lie algebra of a torus is constant along the right
translations by the torus. -/
theorem apply_mul_torusPointHom_eq {f : H}
    (hf : ∀ x, invariantDerivation k H (PointDerivation.map φ x) f = 0) (g : WithConv (H →ₐ[k] k))
    (t : WithConv (AddMonoidAlgebra k X →ₐ[k] k)) :
    (g * torusPointHom φ t).ofConv f = g.ofConv f := by
  have h := sub_counit_mem_generatedIdeal (f := leftShift g.ofConv f)
    (s := LinearMap.range (PointDerivation.map φ).toLinearMap) fun _ ⟨x, hx⟩ ↦ by
      rw [← hx, invariantDerivation_apply, formTranslate_leftShift, ← invariantDerivation_apply]
      exact (congrArg _ (hf x)).trans (map_zero _)
  rw [← ker_eq_generatedIdeal_range_map] at h
  have h1 : (torusPointHom φ t).ofConv (leftShift g.ofConv f -
      algebraMap k H (counit (leftShift g.ofConv f))) = 0 :=
    (congrArg t.ofConv h).trans (map_zero _)
  rw [map_sub, sub_eq_zero, AlgHom.commutes, apply_leftShift] at h1
  refine h1.trans ?_
  have h2 := apply_leftShift g.ofConv (1 : WithConv (H →ₐ[k] k)).ofConv f
  rw [toConv_ofConv, toConv_ofConv, mul_one] at h2
  exact h2

/-- A function killed by the derivations of the conjugate of the Lie algebra of a torus is constant
along the right translations by the conjugate torus. -/
theorem apply_mul_conj_eq {f : H} (a : WithConv (H →ₐ[k] k))
    (hf : ∀ x, invariantDerivation k H
      (PointDerivation.adjoint a.ofConv (PointDerivation.map φ x)) f = 0)
    (g : WithConv (H →ₐ[k] k)) (t : WithConv (AddMonoidAlgebra k X →ₐ[k] k)) :
    (g * (a * torusPointHom φ t * a⁻¹)).ofConv f = g.ofConv f := by
  have hr : rightShift a⁻¹.ofConv f =
      formTranslate k H (toConv (pointInv a.ofConv).toLinearMap) f := rfl
  have h := apply_mul_torusPointHom_eq (φ := φ) (f := rightShift a⁻¹.ofConv f) (fun x ↦ by
    have hx : toConv (PointDerivation.toForm k H (PointDerivation.map φ x)) *
        toConv (pointInv a.ofConv).toLinearMap = toConv (pointInv a.ofConv).toLinearMap *
          toConv (PointDerivation.toForm k H
            (PointDerivation.adjoint a.ofConv (PointDerivation.map φ x))) := by
      rw [PointDerivation.toConv_toForm_adjoint, ← mul_assoc, ← mul_assoc,
        toConv_pointInv_mul_toLinearMap, one_mul]
    rw [hr, invariantDerivation_apply, ← Module.End.mul_apply, ← map_mul, hx, map_mul,
      Module.End.mul_apply, ← invariantDerivation_apply, hf, map_zero]) (g * a) t
  rw [apply_rightShift, apply_rightShift] at h
  simpa [mul_assoc] using h

end FurtherTheory

end
