import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.TransferInstance
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# A model in the lowest universe of a rational Lie algebra with Chevalley generators

A family of Chevalley generators (`LieAlgebra.Basis`) is carried back along an isomorphism of
Lie algebras, and a Lie algebra of finite dimension over `ℚ` is isomorphic to one whose
underlying type is `Fin n → ℚ`.
-/

universe v

open Set LieSubalgebra

namespace LieAlgebra.Basis

/-- Chevalley generators are carried back along an isomorphism of Lie algebras: if `e` is an
isomorphism from `L'` onto `L` and `b` is a family of Chevalley generators of `L`, then the
preimages of the generators form such a family in `L'`, with the same matrix. -/
theorem exists_basis_of_lieEquiv {R L L' I : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] [Finite I] {H : LieSubalgebra R L} (b : LieAlgebra.Basis I H)
    (e : L' ≃ₗ⁅R⁆ L) :
    ∃ (H' : LieSubalgebra R L') (b' : LieAlgebra.Basis I H'),
      b'.A = b.A ∧ (∀ i, e (b'.h i) = b.h i) ∧ (∀ i, e (b'.e i) = b.e i) ∧
        ∀ i, e (b'.f i) = b.f i := by
  have key : ∀ x ∈ lieSpan R L (range b.e ∪ range b.f), e.symm x ∈
      lieSpan R L' (range (fun i => e.symm (b.e i)) ∪ range fun i => e.symm (b.f i)) := by
    intro x hx
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem u hu =>
      apply subset_lieSpan
      rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    | zero => simp
    | add u v _ _ hu hv => simpa using add_mem hu hv
    | smul t u _ hu => simpa using LieSubalgebra.smul_mem _ t hu
    | lie u v _ _ hu hv =>
      rw [LieEquiv.map_lie]
      exact LieSubalgebra.lie_mem _ hu hv
  refine ⟨lieSpan R L' (range fun i => e.symm (b.h i)),
    { A := b.A
      h := fun i => e.symm (b.h i)
      e := fun i => e.symm (b.e i)
      f := fun i => e.symm (b.f i)
      cartan_eq_lieSpan := rfl
      span_ef := ?_
      linInd := ?_
      nondegen := b.nondegen
      sl2 := fun i => ?_
      lie_h_h := fun i j => ?_
      lie_h_e := fun i j => ?_
      lie_h_f := fun i j => ?_
      lie_e_f_ne := fun i j hij => ?_ }, rfl, fun i => e.apply_symm_apply _,
    fun i => e.apply_symm_apply _, fun i => e.apply_symm_apply _⟩
  · rw [eq_top_iff]
    intro y _
    have hy : e y ∈ lieSpan R L (range b.e ∪ range b.f) := by
      rw [b.span_ef]
      exact LieSubalgebra.mem_top _
    simpa using key _ hy
  · exact b.linInd.map' (e.symm.toLinearEquiv : L →ₗ[R] L') (LinearEquiv.ker _)
  · exact
      { h_ne_zero := fun h0 => (b.sl2 i).h_ne_zero (by simpa using congrArg e h0)
        lie_e_f := by rw [← LieEquiv.map_lie, (b.sl2 i).lie_e_f]
        lie_h_e_nsmul := by rw [← LieEquiv.map_lie, (b.sl2 i).lie_h_e_nsmul, map_nsmul]
        lie_h_f_nsmul := by
          rw [← LieEquiv.map_lie, (b.sl2 i).lie_h_f_nsmul, map_neg, map_nsmul] }
  · rw [← LieEquiv.map_lie, b.lie_h_h, map_zero]
  · rw [← LieEquiv.map_lie, b.lie_h_e, map_zsmul]
  · rw [← LieEquiv.map_lie, b.lie_h_f, map_zsmul]
  · rw [← LieEquiv.map_lie, b.lie_e_f_ne i j hij, map_zero]

/-- PKG-SM: a Lie algebra of finite dimension over `ℚ` with Chevalley generators has a model in
the lowest universe. -/
theorem exists_lieEquiv_small {L : Type v} [LieRing L] [LieAlgebra ℚ L]
    [Module.Finite ℚ L] {I : Type*} [Finite I] {H : LieSubalgebra ℚ L}
    (b : LieAlgebra.Basis I H) :
    ∃ (L' : Type) (_ : LieRing L') (_ : LieAlgebra ℚ L') (e : L' ≃ₗ⁅ℚ⁆ L)
      (H' : LieSubalgebra ℚ L') (b' : LieAlgebra.Basis I H'),
      b'.A = b.A ∧ (∀ i, e (b'.h i) = b.h i) ∧ (∀ i, e (b'.e i) = b.e i) ∧
        ∀ i, e (b'.f i) = b.f i := by
  let e₀ : (Fin (Module.finrank ℚ L) → ℚ) ≃ L := (Module.finBasis ℚ L).equivFun.symm.toEquiv
  let _ : LieRing (Fin (Module.finrank ℚ L) → ℚ) := e₀.lieRing
  let _ : LieAlgebra ℚ (Fin (Module.finrank ℚ L) → ℚ) := e₀.lieAlgebra ℚ
  exact ⟨Fin (Module.finrank ℚ L) → ℚ, e₀.lieRing, e₀.lieAlgebra ℚ, e₀.lieEquiv ℚ,
    b.exists_basis_of_lieEquiv (e₀.lieEquiv ℚ)⟩

end LieAlgebra.Basis
