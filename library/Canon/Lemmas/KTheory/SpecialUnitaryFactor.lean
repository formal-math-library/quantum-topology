/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.FreedHopkinsTeleman
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.LieAlgebra.Classification.ClassicalA
import Canon.Lemmas.LieSuper.SlTrace.Simple
import Canon.Lemmas.RootSystem.RootNormTable
import Canon.Lemmas.RootSystem.TypeAFinite
import Mathlib.Algebra.Lie.Basis.Base
import Mathlib.Algebra.Lie.CartanCriterion

/-!
# `SU(n)` and its simple factor

The special unitary group as a group of unitary matrices, with the Cartan subalgebra, the simple
roots and the coroots of its complexified Lie algebra.

## Main definitions

* `KTheory.SpecialUnitary.su n`: the group `SU(n)`.
* `KTheory.SpecialUnitary.incl n`: the inclusion of its complexified Lie algebra in the matrices.

## Main results

* `KTheory.SpecialUnitary.exists_isFactorDecomposition`: its simple factor has the Cartan datum of
  type `A`, and its coroots are in the Lie algebra of the group.
-/

noncomputable section

open LieAlgebra LieAlgebra.IsKilling LieAlgebra.SpecialLinear QuantumGroup
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace KTheory.SpecialUnitary

/-- `SU(n)` as a group of unitary matrices. -/
def su (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n) ℂ) :=
  ((Matrix.detMonoidHom (R := ℂ) (n := Fin n)).comp (Matrix.unitaryGroup (Fin n) ℂ).subtype).ker

/-- The matrices of `SU(n)`. -/
theorem map_subtype_su (n : ℕ) : (su n).toSubmonoid.map (Matrix.unitaryGroup (Fin n) ℂ).subtype =
    Matrix.specialUnitaryGroup (Fin n) ℂ := by
  ext A
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.2, hu⟩
  · rintro ⟨hA, hd⟩
    exact ⟨⟨A, hA⟩, hd, rfl⟩

/-- The inclusion of `sl(n)` in the matrices. -/
def incl (n : ℕ) : sl (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  (sl (Fin n) ℂ).toSubmodule.subtype

/-- The Lie algebra `sl(n + 2)` is simple. -/
instance isSimple (n : ℕ) : LieAlgebra.IsSimple ℂ (sl (Fin (n + 2)) ℂ) := SlTrace.isSimple_sl n

section Basis

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [IsKilling ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] (B : LieAlgebra.Basis ι H)

/-- The pairings of the simple roots are the entries of the Cartan matrix. -/
theorem pairing_baseSupportEquiv (i j : ι) : (rootSystem H).pairing (B.baseSupportEquiv i : H.root)
    (B.baseSupportEquiv j : H.root) = (B.A i j : ℂ) := by
  have h1 := congrFun (congrFun B.cartanMatrix_base_eq (B.baseSupportEquiv i))
    (B.baseSupportEquiv j)
  rw [RootPairing.Base.cartanMatrix] at h1
  refine (B.base.algebraMap_cartanMatrixIn_apply ℤ _ _).symm.trans ?_
  rw [h1]
  simp

end Basis

/-- **The simple factor of `SU(n + 2)`** is of type `A`. -/
theorem exists_isFactorDecomposition (n : ℕ) : ∃ (H : LieSubalgebra ℂ (sl (Fin (n + 2)) ℂ))
    (_ : H.IsCartanSubalgebra) (_ : LieModule.IsTriangularizable ℂ H (sl (Fin (n + 2)) ℂ))
    (b : (rootSystem H).Base) (e : (Σ _ : Unit, Fin (n + 1)) ≃ ↥b.support),
    ConjugationTwisting.IsFactorDecomposition H b (fun _ => CartanDatum.typeA (n + 1)) e ∧
      ∀ a ∈ b.support, (2 * Real.pi * Complex.I : ℂ) •
        incl (n + 2) ((rootSystem H).coroot a : H) ∈ Gauge.lieAlgebra
          ((su (n + 2)).toSubmonoid.map (Matrix.unitaryGroup (Fin (n + 2)) ℂ).subtype) := by
  obtain ⟨H, B, hA, hB⟩ := exists_basis_cartanMatrix_A_coe ℂ (n + 1)
  have hH := B.isCartanSubalgebra
  let e : (Σ _ : Unit, Fin (n + 1)) ≃ ↥B.base.support :=
    (Equiv.uniqueSigma fun _ : Unit => Fin (n + 1)).trans B.baseSupportEquiv
  refine ⟨H, hH, inferInstance, B.base, e, ⟨fun _ => CartanDatum.isFiniteType_typeA _,
    fun _ => CartanDatum.isIndecomposable_of_cartan_eq_A rfl, fun _ i i' => ?_,
    fun j j' _ _ h => (h (Subsingleton.elim j j')).elim⟩, fun a ha => ?_⟩
  · refine (pairing_baseSupportEquiv B i' i).trans ?_
    rw [hA]
    exact congrArg Int.cast ((CartanMatrix.A_isSymm (n + 1)).apply i i')
  · obtain ⟨i, hi⟩ := B.baseSupportEquiv.surjective ⟨a, ha⟩
    have h1 : (rootSystem H).coroot a = B.h' i := by
      rw [← B.coroot_eq_h' i, hi]
      rfl
    have h2 : incl (n + 2) (B.h' i : H) =
        Matrix.single i.castSucc i.castSucc 1 - Matrix.single i.succ i.succ 1 := (hB i).1
    rw [h1, map_subtype_su, Gauge.mem_lieAlgebra_specialUnitaryGroup_iff, h2]
    exact ⟨by simp [Matrix.conjTranspose_single, Complex.conj_ofReal], by simp⟩

end KTheory.SpecialUnitary

end
