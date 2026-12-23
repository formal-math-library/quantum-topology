/-
Invariant germs of functions at the unit of a torus.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ReflectionInvariants
import Canon.Lemmas.StatementNotions.GenusOne.TorusExpansion
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Localization.Submodule

/-!
# Invariant germs

The germs of functions at the unit of a torus are a finite module over the germs that are invariant
under a finite group of automorphisms of the characters.  The invariant germs are a Noetherian local
ring with the ground field as residue field.

## Main results

* `FurtherNotions.TorusCentre.finite_fixedPoints`: finiteness.
* `FurtherNotions.TorusCentre.isNoetherianRing_fixedPoints`: the invariant germs are Noetherian.
-/

noncomputable section

open IsLocalRing StatementNotions.GenusOne

namespace FurtherNotions.TorusCentre

variable {k M : Type*} [Field k] [AddCommGroup M]

instance [Module.Finite ℤ M] : IsNoetherianRing (torusGerm k M) := by
  have : Algebra.FiniteType k (AddMonoidAlgebra k M) := AddMonoidAlgebra.finiteType_iff_group_fg.2
    (Module.Finite.iff_addGroup_fg.1 inferInstance)
  have : IsNoetherianRing (AddMonoidAlgebra k M) := Algebra.FiniteType.isNoetherianRing k _
  exact IsLocalization.isNoetherianRing (unitIdeal k M).primeCompl _ inferInstance

theorem isDomain_addMonoidAlgebra [Module.Free ℤ M] : IsDomain (AddMonoidAlgebra k M) := by
  have : UniqueSums M :=
    (Module.Free.chooseBasis ℤ _).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  exact NoZeroDivisors.to_isDomain _

instance [Module.Free ℤ M] : IsDomain (torusGerm k M) :=
  have := isDomain_addMonoidAlgebra (k := k) (M := M)
  IsLocalization.isDomain_of_atPrime _ (unitIdeal k M)

/-- Germs are constants up to the maximal ideal. -/
theorem exists_sub_algebraMap_mem_maximalIdeal (y : torusGerm k M) :
    ∃ c : k, y - algebraMap k _ c ∈ maximalIdeal (torusGerm k M) := by
  have hmem (f : AddMonoidAlgebra k M) : ∃ c : k, algebraMap _ (torusGerm k M) f -
      algebraMap k _ c ∈ maximalIdeal (torusGerm k M) := by
    refine ⟨Bialgebra.counitAlgHom k _ f, ?_⟩
    rw [IsScalarTower.algebraMap_apply k (AddMonoidAlgebra k M) (torusGerm k M), ← map_sub]
    refine (IsLocalization.AtPrime.to_map_mem_maximal_iff (torusGerm k M) (unitIdeal k M) _).2 ?_
    simp [RingHom.mem_ker]
  obtain ⟨f, g, hy⟩ := IsLocalization.exists_mk'_eq (unitIdeal k M).primeCompl y
  have h := IsLocalization.mk'_spec (torusGerm k M) f g
  rw [hy] at h
  obtain ⟨a, ha⟩ := hmem f
  obtain ⟨b, hb⟩ := hmem g
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero] at hb
    exact hb (IsLocalization.map_units (torusGerm k M) g)
  have hu : algebraMap k (torusGerm k M) b * algebraMap k (torusGerm k M) b⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hb0, map_one]
  refine ⟨a * b⁻¹, ?_⟩
  have e : y - algebraMap k (torusGerm k M) (a * b⁻¹) = algebraMap k (torusGerm k M) b⁻¹ *
      ((algebraMap _ (torusGerm k M) f - algebraMap k (torusGerm k M) a) -
        y * (algebraMap _ (torusGerm k M) (g : AddMonoidAlgebra k M) -
          algebraMap k (torusGerm k M) b)) := by
    rw [map_mul]
    linear_combination (-y) * hu + algebraMap k (torusGerm k M) b⁻¹ * h
  rw [e]
  exact Ideal.mul_mem_left _ _ (sub_mem ha (Ideal.mul_mem_left _ _ hb))

theorem char_injective [Module.Free ℤ M] : Function.Injective (torusGerm.char k M) := by
  have := isDomain_addMonoidAlgebra (k := k) (M := M)
  exact (IsLocalization.injective (torusGerm k M)
    (unitIdeal k M).primeCompl_le_nonZeroDivisors).comp AddMonoidAlgebra.of_injective

section Fixed

variable (W : Subgroup (M ≃ₗ[ℤ] M))

instance : Algebra.IsInvariant (FixedPoints.subalgebra k (torusGerm k M) W) (torusGerm k M) W :=
  ⟨fun x h => ⟨⟨x, h⟩, rfl⟩⟩

instance [Module.Free ℤ M] :
    IsGaloisGroup W (FixedPoints.subalgebra k (torusGerm k M) W) (torusGerm k M) where
  faithful := ⟨fun {v w} h => Subtype.ext <| LinearEquiv.ext fun x => by
    have := h (torusGerm.char k M (.ofAdd x))
    rw [Subgroup.smul_def, Subgroup.smul_def, torusGerm.smul_char, torusGerm.smul_char] at this
    exact Multiplicative.ofAdd.injective (char_injective this)⟩
  commutes := inferInstance
  isInvariant := inferInstance

variable [Finite W]

instance :
    IsLocalHom (algebraMap (FixedPoints.subalgebra k (torusGerm k M) W) (torusGerm k M)) :=
  have := Algebra.IsInvariant.isIntegral (FixedPoints.subalgebra k (torusGerm k M) W)
    (torusGerm k M) W
  RingHom.IsIntegral.isLocalHom this.1 Subtype.val_injective

instance : IsLocalRing (FixedPoints.subalgebra k (torusGerm k M) W) :=
  RingHom.domain_isLocalRing (algebraMap _ (torusGerm k M))

/-- The constants are the residue field of the invariant germs. -/
theorem exists_sub_algebraMap_mem_maximalIdeal_fixedPoints
    (y : FixedPoints.subalgebra k (torusGerm k M) W) :
    ∃ c : k, y - algebraMap k _ c ∈ maximalIdeal (FixedPoints.subalgebra k (torusGerm k M) W) := by
  obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem_maximalIdeal (y : torusGerm k M)
  exact ⟨c, fun h => hc (h.map (algebraMap _ (torusGerm k M)))⟩

/-- **The germs are a finite module over the invariant ones.** -/
theorem finite_fixedPoints [Module.Finite ℤ M] :
    Module.Finite (FixedPoints.subalgebra k (torusGerm k M) W) (torusGerm k M) := by
  have := Fintype.ofFinite W
  set A := FixedPoints.subalgebra k (torusGerm k M) W
  have : Algebra.IsIntegral A (torusGerm k M) := Algebra.IsInvariant.isIntegral A _ W
  obtain ⟨t, ht⟩ := AddMonoidAlgebra.finiteType_iff_group_fg (R := k) (G := M) |>.2
    (Module.Finite.iff_addGroup_fg.1 inferInstance)
  suffices Algebra.FiniteType A (torusGerm k M) from Algebra.IsIntegral.finite
  classical
  refine ⟨t.image (algebraMap _ (torusGerm k M)), eq_top_iff.2 fun y _ => ?_⟩
  set C := Algebra.adjoin A (t.image (algebraMap _ (torusGerm k M)) : Set (torusGerm k M))
  have hC (f : AddMonoidAlgebra k M) : algebraMap _ (torusGerm k M) f ∈ C := by
    have hf : f ∈ Algebra.adjoin k (t : Set (AddMonoidAlgebra k M)) := ht ▸ trivial
    induction hf using Algebra.adjoin_induction with
    | mem f hf => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hf))
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k A]
      exact C.algebraMap_mem _
    | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
    | mul f g _ _ hf hg => rw [map_mul]; exact mul_mem hf hg
  obtain ⟨f, g, rfl⟩ := IsLocalization.exists_mk'_eq (unitIdeal k M).primeCompl y
  set z := IsLocalization.mk' (torusGerm k M) f g
  have hz : z * algebraMap _ _ (g : AddMonoidAlgebra k M) = algebraMap _ _ f :=
    IsLocalization.mk'_spec _ f g
  -- the norm of the denominator
  let N : A := ⟨∏ w : W, w • algebraMap _ (torusGerm k M) (g : AddMonoidAlgebra k M), fun v => by
    rw [Finset.smul_prod']
    exact Fintype.prod_equiv (Equiv.mulLeft v) _ _ fun w => (mul_smul v w _).symm⟩
  have hN : IsUnit N := isUnit_of_map_unit (algebraMap A (torusGerm k M)) N <|
    IsUnit.prod_univ_iff.2 fun w => (IsLocalization.map_units (torusGerm k M) g).map
      (MulSemiringAction.toRingHom W _ w)
  have hzN : N • z ∈ C := by
    have h1 : N • z = algebraMap _ _ f * ∏ w ∈ Finset.univ.erase (1 : W),
        w • algebraMap _ (torusGerm k M) (g : AddMonoidAlgebra k M) := by
      rw [← hz, mul_assoc]
      have h2 := Finset.mul_prod_erase (Finset.univ : Finset W)
        (fun w => w • algebraMap _ (torusGerm k M) (g : AddMonoidAlgebra k M)) (Finset.mem_univ 1)
      rw [one_smul] at h2
      rw [h2, mul_comm]
      rfl
    rw [h1]
    refine mul_mem (hC f) (prod_mem fun w _ => ?_)
    rw [Subgroup.smul_def, torusGerm.smul_algebraMap]
    exact hC _
  obtain ⟨u, hu⟩ := hN
  rw [← hu] at hzN
  have := C.smul_mem hzN (↑u⁻¹ : A)
  rwa [smul_smul, Units.inv_mul, one_smul] at this

variable (k) in
theorem isUnit_natCard [CharZero k] {A : Type*} [CommRing A] [Algebra k A] :
    IsUnit (Nat.card W : A) := by
  have h := (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 Nat.card_pos.ne' :
    (Nat.card W : k) ≠ 0)).map (algebraMap k A)
  rwa [map_natCast] at h

/-- **The invariant germs are Noetherian.** -/
instance isNoetherianRing_fixedPoints [CharZero k] [Module.Free ℤ M] [Module.Finite ℤ M] :
    IsNoetherianRing (FixedPoints.subalgebra k (torusGerm k M) W) := by
  refine isNoetherian_iff'.2 (StrictMono.wellFoundedGT (β := Ideal (torusGerm k M))
    (f := Ideal.map (algebraMap _ _)) fun I J h => ?_)
  refine lt_of_le_of_ne (Ideal.map_mono h.le) fun h' => h.not_ge fun a ha => ?_
  exact mem_of_algebraMap_mem_map (W := W) (isUnit_natCard k W)
    (h' ▸ Ideal.mem_map_of_mem (algebraMap _ (torusGerm k M)) ha)

end Fixed

end FurtherNotions.TorusCentre
