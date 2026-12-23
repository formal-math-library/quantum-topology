/-
The module of formal series of vectors is the completion of the base change to the power series
ring.
-/
import Canon.Lemmas.FormalHom.SeriesCompletedTensor
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# `V[[ℏ]]` is the completion of `k⟦X⟧ ⊗ V`

For a module `V` over `k`, the module `k⟦X⟧ ⊗ V` over `k⟦X⟧` maps to the module `V[[ℏ]]` of
formal series of vectors, a tensor `r ⊗ v` going to `r` times the constant series `v`.  The
extension of this map to the `h`-adic completion of `k⟦X⟧ ⊗ V` is bijective.

## Main results

* `FormalHom.Series.baseChangeLift`: the map `k⟦X⟧ ⊗ V → V[[ℏ]]`.
* `FormalHom.Series.moduleCompletionLift_baseChangeLift_bijective`: its extension to the
  completion is bijective.
-/

open PowerSeries
open scoped TensorProduct

namespace FormalHom

namespace Series

variable (k : Type*) [CommRing k] (V : Type*) [AddCommGroup V] [Module k V]

/-- The linear map over `k⟦X⟧` from `k⟦X⟧ ⊗ V` to the module `V[[ℏ]]` of formal series of
vectors that sends `r ⊗ v` to `r` times the constant series `v`. -/
noncomputable def baseChangeLift : k⟦X⟧ ⊗[k] V →ₗ[k⟦X⟧] Series V :=
  letI : Module k (Series V) := Module.compHom (Series V) (C : k →+* k⟦X⟧)
  haveI : IsScalarTower k k⟦X⟧ (Series V) :=
    ⟨fun c r v => by
      change (c • r) • v = (C c : k⟦X⟧) • r • v
      rw [smul_eq_C_mul, mul_smul]⟩
  LinearMap.liftBaseChange k⟦X⟧
    ({ toFun := fun v => mk (Pi.single 0 v)
       map_add' := fun v w => by rw [Pi.single_add]; rfl
       map_smul' := fun c v => mk_single_smul k c v } : V →ₗ[k] Series V)

variable {V}

theorem baseChangeLift_tmul (r : k⟦X⟧) (v : V) :
    baseChangeLift k V (r ⊗ₜ[k] v) = r • mk (Pi.single 0 v) :=
  rfl

/-- Every element of `k⟦X⟧ ⊗ V` is a tensor `1 ⊗ v` up to a multiple of `X`; the vector `v` is
the constant term of its image in `V[[ℏ]]`. -/
theorem exists_eq_one_tmul_add_X_smul (m : k⟦X⟧ ⊗[k] V) :
    ∃ m' : k⟦X⟧ ⊗[k] V,
      m = (1 : k⟦X⟧) ⊗ₜ[k] (baseChangeLift k V m).coeff 0 + (X : k⟦X⟧) • m' := by
  induction m using TensorProduct.induction_on with
  | zero =>
    exact ⟨0, by rw [map_zero, coeff_zero, Pi.zero_apply, TensorProduct.tmul_zero, smul_zero,
      add_zero]⟩
  | tmul r v =>
    refine ⟨(PowerSeries.mk fun p => PowerSeries.coeff (p + 1) r) ⊗ₜ[k] v, ?_⟩
    have h0 : (baseChangeLift k V (r ⊗ₜ[k] v)).coeff 0 = constantCoeff r • v := by
      rw [baseChangeLift_tmul, coeff_smul_apply, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, coeff_mk, Pi.single_eq_same,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [h0, TensorProduct.smul_tmul', smul_eq_mul, ← TensorProduct.smul_tmul, smul_eq_C_mul,
      mul_one, ← TensorProduct.add_tmul, add_comm, ← eq_X_mul_shift_add_const]
  | add x y hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    refine ⟨x' + y', ?_⟩
    rw [map_add, coeff_add, Pi.add_apply, TensorProduct.tmul_add, smul_add]
    nth_rewrite 1 [hx', hy']
    abel

variable (V)

/-- The module `V[[ℏ]]` is the `h`-adic completion of `k⟦X⟧ ⊗ V`: the extension to the
completion of the map that sends `r ⊗ v` to `r` times the constant series `v` is bijective. -/
theorem moduleCompletionLift_baseChangeLift_bijective :
    Function.Bijective (Hadic.moduleCompletionLift k (baseChangeLift k V)) := by
  refine Hadic.moduleCompletionLift_bijective k (baseChangeLift k V)
    (fun b hb => eq_zero_of_X_smul_eq_zero k hb) (fun b => ?_) fun m hm => ?_
  · obtain ⟨b', hb'⟩ := exists_eq_mk_single_add_X_smul k b
    exact ⟨(1 : k⟦X⟧) ⊗ₜ[k] b.coeff 0, b', by rw [baseChangeLift_tmul, one_smul]; exact hb'⟩
  · obtain ⟨b, hb⟩ := hm
    obtain ⟨m', hm'⟩ := exists_eq_one_tmul_add_X_smul k m
    have h0 : (baseChangeLift k V m).coeff 0 = 0 := by
      rw [hb, coeff_X_smul, shift_zero]
    rw [h0, TensorProduct.tmul_zero, zero_add] at hm'
    exact ⟨m', hm'⟩

end Series

end FormalHom
