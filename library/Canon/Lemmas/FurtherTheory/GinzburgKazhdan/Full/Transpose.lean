/-
Equivariant families of maps between dual representations and their transposes.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.CompleteReducibility
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Full.Points
import Mathlib.Algebra.Lie.Semisimple.Basic

/-!
# Families of maps between dual representations

The dual of an irreducible module over a Lie algebra is irreducible, and an equivariant family of
linear maps between the duals of two representations of a group transposes to an equivariant family
of maps between the representations.

## Main definitions

* `FurtherTheory.KostantSection.untranspose`: the linear map with a given transpose.

## Main results

* `FurtherTheory.KostantSection.isIrreducible_of_simple`: simple representations of a connected
  group are irreducible for the Lie algebra.
* `FurtherTheory.KostantSection.isIrreducible_dual`: duals of irreducible modules.
* `FurtherTheory.KostantSection.isEquivariantFamily_untranspose`: transposes of families.
-/

noncomputable section

universe u

open CategoryTheory FDComod HopfAlgebra Module

namespace FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The dual of an irreducible module of finite dimension is irreducible. -/
theorem isIrreducible_dual {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L] [AddCommGroup M]
    [Module K M] [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
    [LieModule.IsIrreducible K L M] : LieModule.IsIrreducible K L (Dual K M) := by
  have : Nontrivial M := LieModule.nontrivial_of_isIrreducible K L M
  refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
  let N' : LieSubmodule K L M :=
    { N.toSubmodule.dualCoannihilator with
      lie_mem := fun {x m} hm ↦ (Submodule.mem_dualCoannihilator _).2 fun f hf ↦ by
        have h := (Submodule.mem_dualCoannihilator _).1 hm _ (N.lie_mem (x := x) hf)
        simpa using h }
  have hN' : N'.toSubmodule.dualAnnihilator = N.toSubmodule :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  rcases eq_bot_or_eq_top N' with h | h
  · rw [← LieSubmodule.toSubmodule_eq_top, ← hN', h, LieSubmodule.bot_toSubmodule,
      Submodule.dualAnnihilator_bot]
  · refine absurd ?_ hN
    rw [← LieSubmodule.toSubmodule_eq_bot, ← hN', h, LieSubmodule.top_toSubmodule,
      Submodule.dualAnnihilator_top]

section Transpose

variable {K V M : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M]

/-- The linear map with a given transpose. -/
def untranspose : (Dual K M →ₗ[K] Dual K V) →ₗ[K] (V →ₗ[K] M) :=
  (LinearMap.compRight K (evalEquiv K M).symm.toLinearMap) ∘ₗ LinearMap.lflip.toLinearMap

theorem apply_untranspose (g : Dual K M →ₗ[K] Dual K V) (u : Dual K M) (v : V) :
    u (untranspose g v) = g u v :=
  LinearMap.congr_fun ((evalEquiv K M).apply_symm_apply (LinearMap.flip g v)) u

end Transpose

attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The transposes of a family of maps of the duals, equivariant for the Lie algebra, are an
equivariant family. -/
theorem isEquivariantFamily_untranspose {V M : FDComod k H} {n : ℕ}
    {Φ : MultilinearMap k (fun _ : Fin n ↦ PointDerivation k H) (Dual k M →ₗ[k] Dual k V)}
    (hΦ : ∀ (y : PointDerivation k H) x u,
      ⁅y, Φ x u⁆ = ∑ i, Φ (Function.update x i ⁅y, x i⁆) u + Φ x ⁅y, u⁆) :
    IsEquivariantFamily (untranspose.compMultilinearMap Φ) := fun x y v ↦ by
  refine (evalEquiv k M).injective (LinearMap.ext fun u ↦ ?_)
  have h := LinearMap.congr_fun (hΦ y x u) v
  have h1 : ⁅y, Φ x u⁆ v = -Φ x u (V.lieAction y v) := rfl
  have h2 : (⁅y, u⁆ : Dual k M) (untranspose (Φ x) v) =
      -u (M.lieAction y (untranspose (Φ x) v)) := rfl
  rw [apply_untranspose] at h2
  rw [h1, LinearMap.add_apply, h2, LinearMap.sum_apply] at h
  change u _ = u _
  rw [map_add, map_sum]
  simp only [LinearMap.compMultilinearMap_apply, apply_untranspose]
  linear_combination h

/-- A simple representation of a connected group is irreducible for the Lie algebra. -/
theorem isIrreducible_of_simple [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (M : FDComod k H) [Simple M] :
    LieModule.IsIrreducible k (PointDerivation k H) M := by
  have : Nontrivial M :=
    Module.nontrivial_of_finrank_pos (R := k) (Nat.pos_of_ne_zero (finrank_ne_zero_of_simple M))
  refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
  rcases eq_bot_or_eq_top_of_simple M N.toSubmodule (fun φ w hw ↦ act_mem_of_forall_lieAction
    (W := N.toSubmodule) (fun ξ x hx ↦ N.lie_mem (x := ξ) hx) φ hw) with h | h
  · exact absurd ((LieSubmodule.toSubmodule_eq_bot N).1 h) hN
  · exact (LieSubmodule.toSubmodule_eq_top N).1 h

end FurtherTheory.KostantSection
