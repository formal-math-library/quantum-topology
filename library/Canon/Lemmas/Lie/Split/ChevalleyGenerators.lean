import Canon.Lemmas.Lie.Split.SplitSemisimple
import Canon.Lemmas.LieAlgebra.Classification.ExistsBasis
import Canon.Lie.SplitSemisimple
import Mathlib.Algebra.Lie.CartanCriterion

/-!
# Split semisimple Lie algebras and Chevalley generators

Let `H` be a subalgebra of a finite-dimensional Lie algebra over a field of characteristic zero. It
has Chevalley generators with a given Cartan matrix exactly when the Lie algebra is semisimple, `H`
is a Cartan subalgebra that acts by triangularizable endomorphisms, and the matrix is that of a base
of the root system of `H`.

See more: Wikipedia, Split Lie algebra; Etingof, Lie groups and Lie algebras, arXiv:2201.09397.

## Main results

* `LieAlgebra.exists_isSplitSemisimpleWith_iff`
-/

namespace LieAlgebra

open QuantumGroup Set

/-- Chevalley generators, numbered in another way. -/
theorem Basis.exists_reindex {ι κ R L : Type*} [Finite ι] [Finite κ] [CommRing R] [LieRing L]
    [LieAlgebra R L] {H : LieSubalgebra R L} (b : Basis ι H) (e : κ ≃ ι) :
    ∃ b' : Basis κ H, b'.A = b.A.submatrix e e := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  exact ⟨{
    A := b.A.submatrix e e
    h := b.h ∘ e
    e := b.e ∘ e
    f := b.f ∘ e
    cartan_eq_lieSpan := by rw [e.surjective.range_comp]; exact b.cartan_eq_lieSpan
    span_ef := by rw [e.surjective.range_comp, e.surjective.range_comp]; exact b.span_ef
    linInd := b.linInd.comp e e.injective
    nondegen := Matrix.nondegenerate_iff_det_ne_zero.2
      ((Matrix.det_submatrix_equiv_self e b.A).trans_ne b.nondegen.det_ne_zero)
    sl2 := fun i => b.sl2 (e i)
    lie_h_h := fun i j => b.lie_h_h (e i) (e j)
    lie_h_e := fun i j => b.lie_h_e (e i) (e j)
    lie_h_f := fun i j => b.lie_h_f (e i) (e j)
    lie_e_f_ne := fun i j hij => b.lie_e_f_ne _ _ (e.injective.ne hij) }, rfl⟩

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  {H : LieSubalgebra K g} {ι : Type*} [Fintype ι] {C : CartanDatum ι}

/-- **Chevalley generators with the Cartan matrix of `C` exist exactly for the split semisimple Lie
algebras of this type**: `g` is semisimple, `H` is a Cartan subalgebra whose elements act by
triangularizable endomorphisms, and the matrix of `C` is the Cartan matrix of a base of the root
system of `H`, the entry `a i j` being the value of the root `α_j` at the coroot of `α_i`. -/
theorem exists_isSplitSemisimpleWith_iff :
    (∃ b : Basis ι H, IsSplitSemisimpleWith b C) ↔
      ∃ (_ : IsSemisimple K g) (_ : H.IsCartanSubalgebra) (_ : LieModule.IsTriangularizable K H g)
        (Δ : (IsKilling.rootSystem H).Base) (e : ι ≃ Δ.support),
        ∀ i j, C.cartan i j = Δ.cartanMatrix (e j) (e i) := by
  constructor
  · rintro ⟨b, hb⟩
    have := hb.isKilling
    have := hb.isCartanSubalgebra
    have := hb.isTriangularizable
    refine ⟨inferInstance, ‹_›, ‹_›, b.base, b.baseSupportEquiv, fun i j => ?_⟩
    rw [b.cartanMatrix_base_eq, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (b.A_eq_of_lie_h_e hb.lie_h_e j i).symm
  · rintro ⟨_, _, _, Δ, e, h⟩
    obtain ⟨B, hB⟩ := IsKilling.exists_basis_cartanMatrix Δ
    obtain ⟨b, hb⟩ := B.exists_reindex e
    refine ⟨b, inferInstance, ‹_›, ‹_›, fun i j => ?_⟩
    rw [b.lie_h_e, hb, hB, h]
    rfl

end LieAlgebra
