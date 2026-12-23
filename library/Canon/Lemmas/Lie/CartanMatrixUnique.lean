import Canon.Lemmas.Lie.CartanConjugacy
import Canon.Lemmas.Lie.Split.SmallModel
import Canon.Lemmas.LieAlgebra.Classification.ExistsBasis
import Canon.Lemmas.RootSystem.BaseConjugate
import Mathlib.Algebra.Lie.Basis.Base

/-!
# The Cartan matrix of a complex semisimple Lie algebra

The roots of a complex semisimple Lie algebra depend on a Cartan subalgebra, and their Cartan matrix
on a base.  Any two Cartan subalgebras are conjugate, and any two bases are so under the Weyl group.
Hence the matrix is one of the Lie algebra, up to the numbering of its rows and columns.

## Main results

* `LieAlgebra.Basis.exists_equiv_cartanMatrix`: the matrix of Chevalley generators is the Cartan
  matrix of every base of the roots.
* `LieAlgebra.IsKilling.exists_equiv_cartanMatrix`: the Cartan matrices of two bases.
-/

namespace LieAlgebra

open IsKilling

/-- The matrix of a family of Chevalley generators is the Cartan matrix of every base of the roots
of its Cartan subalgebra, up to the numbering. -/
theorem Basis.exists_equiv_cartanMatrix {ι K L : Type*} [Finite ι] [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L}
    [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L] (B : Basis ι H)
    (b : (rootSystem H).Base) :
    ∃ e : ι ≃ b.support, ∀ i j, b.cartanMatrix (e i) (e j) = B.A i j := by
  have := Fintype.ofFinite ι
  obtain ⟨e, he⟩ := RootPairing.Base.exists_equiv_cartanMatrix b B.base
  refine ⟨B.baseSupportEquiv.trans e, fun i j => ?_⟩
  have h := congrFun₂ B.cartanMatrix_base_eq (B.baseSupportEquiv i) (B.baseSupportEquiv j)
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply] at h
  exact (he _ _).trans h

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  {H H' : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

/-- The matrix of a family of Chevalley generators of a complex semisimple Lie algebra is the Cartan
matrix of every base of the roots of every Cartan subalgebra, up to the numbering. -/
theorem Basis.exists_equiv_cartanMatrix_of_complex {ι : Type*} [Finite ι] (B' : Basis ι H')
    (b : (rootSystem H).Base) :
    ∃ e : ι ≃ b.support, ∀ i j, b.cartanMatrix (e i) (e j) = B'.A i j := by
  have := Fintype.ofFinite ι
  have := B'.isCartanSubalgebra
  obtain ⟨σ, hσ⟩ := exists_lieEquiv_map_cartan_eq H H'
  obtain ⟨H₁, B, hB, hh, -, -⟩ := B'.exists_basis_of_lieEquiv σ.symm
  have hspan : (H₁ : Submodule ℂ L) = (H : Submodule ℂ L) := by
    rw [B.coe_cartan_eq_span, ← hσ]
    change _ = (H' : Submodule ℂ L).map (σ : L →ₗ[ℂ] L)
    rw [B'.coe_cartan_eq_span, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext i
    exact (σ.symm_apply_eq.1 (hh i))
  obtain rfl : H₁ = H := LieSubalgebra.toSubmodule_injective hspan
  exact hB ▸ B.exists_equiv_cartanMatrix b

/-- **The Cartan matrix of a complex semisimple Lie algebra** does not depend on the Cartan
subalgebra or on the base of the roots, up to the numbering of the simple roots. -/
theorem IsKilling.exists_equiv_cartanMatrix [H'.IsCartanSubalgebra] (b : (rootSystem H).Base)
    (b' : (rootSystem H').Base) :
    ∃ e : b'.support ≃ b.support, ∀ i j, b.cartanMatrix (e i) (e j) = b'.cartanMatrix i j := by
  obtain ⟨B', hB'⟩ := exists_basis_cartanMatrix b'
  exact hB' ▸ B'.exists_equiv_cartanMatrix_of_complex b

end LieAlgebra
