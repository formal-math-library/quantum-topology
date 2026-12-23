/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Lie.Basis.Base
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Direct sums of copies of a semisimple Lie algebra

## Main definition and results

* `LieAlgebra.Basis.pairing_baseSupportEquiv`: the pairings of the simple roots.
* `LieAlgebra.Basis.directSum`: Chevalley generators of a direct sum of copies of a Lie algebra.
* `LieAlgebra.hasTrivialRadical_directSum`: a direct sum of semisimple Lie algebras is semisimple.
-/

noncomputable section

open DirectSum LieModule

namespace LieAlgebra

/-- The pairings of the simple roots of Chevalley generators are the entries of their matrix. -/
theorem Basis.pairing_baseSupportEquiv {ι K L : Type*} [Fintype ι] [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] {H : LieSubalgebra K L}
    [H.IsCartanSubalgebra] [IsTriangularizable K H L] [IsKilling K L] (b : Basis ι H) (i j : ι) :
    (IsKilling.rootSystem H).pairing (b.baseSupportEquiv i : H.root)
      (b.baseSupportEquiv j : H.root) = (b.A i j : K) := by
  rw [← RootPairing.root_coroot_eq_pairing]
  simp [-Weight.coe_coe]

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (J : Type*)

/-- A direct sum of semisimple Lie algebras is semisimple. -/
theorem hasTrivialRadical_directSum [HasTrivialRadical R L] : HasTrivialRadical R (⨁ _ : J, L) := by
  classical
  refine (hasTrivialRadical_iff_no_abelian_ideals R _).2 fun I hI => ?_
  rw [LieSubmodule.eq_bot_iff]
  refine fun x hx => DFinsupp.ext fun j => ?_
  let p := lieAlgebraComponent R J (fun _ => L) j
  have hp : Function.Surjective p := fun y =>
    ⟨lof R J (fun _ => L) j y, component.lof_self (M := fun _ : J => L) R j y⟩
  have h1 : I.map p = ⊥ := (hasTrivialRadical_iff_no_abelian_ideals R L).1 inferInstance _
    ⟨fun ⟨y, hy⟩ ⟨z, hz⟩ => by
      obtain ⟨⟨y, hy'⟩, rfl⟩ := LieIdeal.mem_map_of_surjective hp hy
      obtain ⟨⟨z, hz'⟩, rfl⟩ := LieIdeal.mem_map_of_surjective hp hz
      refine Subtype.ext ?_
      have h2 : ⁅(⟨y, hy'⟩ : I), (⟨z, hz'⟩ : I)⁆ = 0 := hI.trivial _ _
      have h3 : ⁅y, z⁆ = 0 := congrArg Subtype.val h2
      change ⁅p y, p z⁆ = 0
      rw [← LieHom.map_lie, h3, map_zero]⟩
  exact (LieIdeal.map_eq_bot_iff.1 h1) hx

variable {J} [Finite J] [DecidableEq J] {ι : Type*} [Finite ι] {H : LieSubalgebra R L}

/-- **The generators of a direct sum** of copies of a Lie algebra with Chevalley generators. -/
def Basis.directSum (b : Basis ι H) : Basis (Σ _ : J, ι) (LieSubalgebra.lieSpan R (⨁ _ : J, L)
    (Set.range fun x : Σ _ : J, ι => of (fun _ : J => L) x.1 (b.h x.2))) where
  A := fun x y => if x.1 = y.1 then b.A x.2 y.2 else 0
  h x := of _ x.1 (b.h x.2)
  e x := of _ x.1 (b.e x.2)
  f x := of _ x.1 (b.f x.2)
  cartan_eq_lieSpan := rfl
  span_ef := by
    refine eq_top_iff.2 fun x _ => ?_
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | of j y =>
      have hy : y ∈ LieSubalgebra.lieSpan R L (Set.range b.e ∪ Set.range b.f) :=
        b.span_ef ▸ LieSubalgebra.mem_top y
      have h1 := (LieSubalgebra.mem_map (lieAlgebraOf R J (fun _ => L) j) _ _).2 ⟨y, hy, rfl⟩
      rw [LieSubalgebra.map_lieSpan] at h1
      refine LieSubalgebra.lieSpan_mono ?_ h1
      rintro _ ⟨_, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩
      exacts [Or.inl ⟨⟨j, i⟩, rfl⟩, Or.inr ⟨⟨j, i⟩, rfl⟩]
  linInd := DFinsupp.linearIndependent_single (fun _ : J => b.h) fun _ => b.linInd
  nondegen := by
    have := Fintype.ofFinite J
    have := Fintype.ofFinite ι
    classical
    let σ : (Σ _ : J, ι) ≃ ι × J := (Equiv.sigmaEquivProd J ι).trans (Equiv.prodComm J ι)
    have h : (fun x y => if x.1 = y.1 then b.A x.2 y.2 else 0 :
        Matrix (Σ _ : J, ι) (Σ _ : J, ι) ℤ) =
          (Matrix.blockDiagonal fun _ : J => b.A).submatrix σ σ :=
      Matrix.ext fun x y => (Matrix.blockDiagonal_apply (fun _ : J => b.A) (σ x) (σ y)).symm
    rw [h, Matrix.nondegenerate_iff_det_ne_zero, Matrix.det_submatrix_equiv_self,
      Matrix.det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.2 fun _ _ =>
      Matrix.nondegenerate_iff_det_ne_zero.1 b.nondegen
  sl2 x :=
    { h_ne_zero := fun h => (b.sl2 x.2).h_ne_zero (of_injective (β := fun _ : J => L) x.1
        (h.trans (map_zero _).symm))
      lie_e_f := by rw [lie_of_same, (b.sl2 x.2).lie_e_f]
      lie_h_e_nsmul := by rw [lie_of_same, (b.sl2 x.2).lie_h_e_nsmul, map_nsmul]
      lie_h_f_nsmul := by rw [lie_of_same, (b.sl2 x.2).lie_h_f_nsmul, map_neg, map_nsmul] }
  lie_h_h := by
    rintro ⟨j, i⟩ ⟨j', i'⟩
    rcases eq_or_ne j j' with rfl | hj
    · rw [lie_of_same, b.lie_h_h, map_zero]
    · exact lie_of_of_ne _ hj _ _
  lie_h_e := by
    rintro ⟨j, i⟩ ⟨j', i'⟩
    rcases eq_or_ne j j' with rfl | hj
    · rw [lie_of_same, b.lie_h_e, map_zsmul, if_pos rfl]
    · rw [lie_of_of_ne _ hj.symm, if_neg hj, zero_smul]
  lie_h_f := by
    rintro ⟨j, i⟩ ⟨j', i'⟩
    rcases eq_or_ne j j' with rfl | hj
    · rw [lie_of_same, b.lie_h_f, map_zsmul, if_pos rfl]
    · rw [lie_of_of_ne _ hj.symm, if_neg hj, neg_zero, zero_smul]
  lie_e_f_ne := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ h
    rcases eq_or_ne j j' with rfl | hj
    · rw [lie_of_same, b.lie_e_f_ne i i' fun hi => h (by rw [hi]), map_zero]
    · exact lie_of_of_ne _ hj _ _

end LieAlgebra
