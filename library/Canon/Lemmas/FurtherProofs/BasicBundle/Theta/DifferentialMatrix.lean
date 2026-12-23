/-
The differential of a representation by matrices.
-/
import Canon.ClassicalLanglands.BasicLineBundle
import Canon.Lemmas.Comodule.RForm

/-!
# The differential of a representation by matrices

In a basis of a representation of an affine group the Lie algebra acts by the matrices with the
derivatives of the matrix coefficients as entries, and the trace form is that of these matrices.

## Main results

* `HopfAlgebra.PointDerivation.exists_matrix`
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The differential of a representation by matrices. -/
theorem PointDerivation.exists_matrix (V : FDComod.{u, u} k H) {n : ℕ}
    (b : Module.Basis (Fin n) k V) :
    ∃ τ : PointDerivation k H →ₗ⁅k⁆ Matrix (Fin n) (Fin n) k,
      (∀ x, τ x = Matrix.of fun a c => toForm k H x (FDComod.coeff V b a c)) ∧
      ∀ x y, (τ x * τ y).trace = V.traceForm x y := by
  let e : Module.End k V ≃ₐ[k] Matrix (Fin n) (Fin n) k := LinearMap.toMatrixAlgEquiv b
  refine ⟨(e.toAlgHom : Module.End k V →ₗ⁅k⁆ _).comp (differential V), fun x => ?_, fun x y => ?_⟩
  · ext a c
    have h : differential V x (b c) = ∑ i, toForm k H x (FDComod.coeff V b i c) • b i :=
      FDComod.act_basis _ V b c
    change e (differential V x) a c = _
    rw [LinearMap.toMatrixAlgEquiv_apply, h, map_sum, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  · change (e (differential V x) * e (differential V y)).trace = _
    rw [← map_mul]
    exact (LinearMap.trace_eq_matrix_trace k b (differential V x * differential V y)).symm

end HopfAlgebra
