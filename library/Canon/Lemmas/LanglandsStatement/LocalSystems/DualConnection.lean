import Canon.Lemmas.ClassicalLanglands.CurveField.Residue.Form
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The transpose of a connection under the residue pairing

On the generic fibre `V` of a bundle with connection `∇` on a curve with function field `K`, a
`K`-linear functional `s` gives the `Ω`-valued functional `v ↦ s (∇ v) - d (s v)`, minus the dual
connection applied to `s`, up to the usual sign. As exact forms have no residue it has at every
place the residues of `v ↦ s (∇ v)`. So the transpose of `∇` on first cohomology is the dual
connection, and the dual of the top de Rham cohomology consists of the horizontal functionals.

## Main results

* `CurveField.exists_dualConnection`: the functional is `K`-linear.
* `CurveField.residueForm_dualConnection`: it has the same residues.
* `CurveField.dualConnection_eq_zero_iff`: where residues detect functionals, a transpose killing
  everything means horizontality.
-/

open scoped TensorProduct
open KaehlerDifferential

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : Type*} [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V]

/-- A functional and a connection give an `Ω`-valued functional. -/
theorem exists_dualConnection (conn : V →ₗ[k] V ⊗[K] Ω[K⁄k])
    (hconn : ∀ (f : K) (v : V), conn (f • v) = f • conn v + v ⊗ₜ D k K f) (s : V →ₗ[K] K) :
    ∃ φ : V →ₗ[K] Ω[K⁄k],
      ∀ v, φ v = TensorProduct.lid K Ω[K⁄k] (s.rTensor Ω[K⁄k] (conn v)) - D k K (s v) := by
  refine ⟨{ toFun := fun v =>
              TensorProduct.lid K Ω[K⁄k] (s.rTensor Ω[K⁄k] (conn v)) - D k K (s v)
            map_add' := fun v w => by simp only [map_add]; abel
            map_smul' := fun f v => ?_ }, fun v => rfl⟩
  simp only [hconn, map_add, map_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_eq_mul,
    Derivation.leibniz, RingHom.id_apply, smul_sub]
  abel

variable {R : Type*} [AddCommGroup R] [Module k R] [Module K R] [IsScalarTower k K R]
  {A : Submodule k R}

/-- The transposed connection has the residues of the connection. -/
theorem residueForm_dualConnection (hA : IsNearlyStable K A) (conn : V →ₗ[k] V ⊗[K] Ω[K⁄k])
    (s : V →ₗ[K] K) {φ : V →ₗ[K] Ω[K⁄k]}
    (hφ : ∀ v, φ v = TensorProduct.lid K Ω[K⁄k] (s.rTensor Ω[K⁄k] (conn v)) - D k K (s v))
    (v : V) :
    residueForm hA (φ v) =
      residueForm hA (TensorProduct.lid K Ω[K⁄k] (s.rTensor Ω[K⁄k] (conn v))) := by
  rw [hφ, map_sub, residueForm_D, sub_zero]

/-- If the residue at one place is a nonzero functional, then all residues of `s (∇ v)` there
vanish exactly when `s` is horizontal. -/
theorem dualConnection_eq_zero_iff (hA : IsNearlyStable K A)
    (hne : ∀ w : Ω[K⁄k], w ≠ 0 → ∃ f : K, residueForm hA (f • w) ≠ 0)
    (conn : V →ₗ[k] V ⊗[K] Ω[K⁄k]) (s : V →ₗ[K] K) {φ : V →ₗ[K] Ω[K⁄k]}
    (hφ : ∀ v, φ v = TensorProduct.lid K Ω[K⁄k] (s.rTensor Ω[K⁄k] (conn v)) - D k K (s v)) :
    (∀ v, residueForm hA (TensorProduct.lid K Ω[K⁄k] (s.rTensor Ω[K⁄k] (conn v))) = 0) ↔
      ∀ v, TensorProduct.lid K Ω[K⁄k] (s.rTensor Ω[K⁄k] (conn v)) = D k K (s v) := by
  refine ⟨fun h v => sub_eq_zero.1 ((hφ v).symm.trans ?_), fun h v => by rw [h, residueForm_D]⟩
  by_contra hne'
  obtain ⟨f, hf⟩ := hne _ hne'
  exact hf (by rw [← map_smul, residueForm_dualConnection hA conn s hφ, h])

end CurveField
