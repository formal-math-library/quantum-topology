import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Lemmas.StandardForms.CentralCharge.GaloisLabel
import Canon.Other.Proofs.Lemmas.Category.Modular.GaloisAction

/-!
# The Galois permutation of the simple objects of a modular category

Some proofs use the class `Canon.galoisIndex` whose character, the row of the S-matrix divided by
the dimension, is the conjugate of the character of a given class. The official notion
`StandardForms.CentralCharge.IsGaloisPermutation` says of a permutation of the classes that it
sends each class to the one with the conjugate character. In a complex modular category there is
exactly one such permutation, and it sends every class to the class of the proofs.

## Main results

* `Published3.Links.GaloisPermutation.isGaloisPermutation_iff_galoisIndex`: the Galois permutation.
* `Published3.Links.GaloisPermutation.isGaloisPermutation_galoisPerm`: it exists.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Published3.Links.GaloisPermutation

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [Canon.IsFusionCategory ℂ C] [Finite (Canon.SimpleClass C)]

/-- **The Galois permutation.** Let `C` be a complex modular category, with invertible S-matrix, and
`σ` an automorphism of the algebraic numbers. A permutation of the classes of simple objects is the
official Galois permutation of `σ` exactly when it sends every class to its image under
`Canon.galoisIndex`. -/
theorem isGaloisPermutation_iff_galoisIndex (hS : IsUnit (Canon.sMatrix ℂ C))
    (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) (π : Equiv.Perm (TensorCat.SimpleClass C)) :
    haveI := TensorCat.IsFusion.of_otherFusionCategory ℂ C
    StandardForms.CentralCharge.IsGaloisPermutation (TensorCat.otherTwist C) σ π ↔
      ∀ X : Canon.SimpleClass C, π (TensorCat.otherSimpleClassEquiv X) =
        TensorCat.otherSimpleClassEquiv (Canon.galoisIndex hS σ X) := by
  have := TensorCat.IsFusion.of_otherFusionCategory ℂ C
  have : Canon.IsModularCategory ℂ C := ⟨hS⟩
  have hmod := TensorCat.isModular_of_otherModular ℂ (C := C)
  let e : Canon.SimpleClass C ≃ TensorCat.SimpleClass C := TensorCat.otherSimpleClassEquiv
  have hSS (X Y : Canon.SimpleClass C) :
      TensorCat.sMatrix ℂ (TensorCat.otherTwist C) (e X) (e Y) = Canon.sMatrix ℂ C X Y := by
    have := TensorCat.otherSMatrix_eq ℂ (TensorCat.isRibbon_otherTwist C)
    rw [TensorCat.toOtherRibbonCategory_otherTwist] at this
    exact (congrFun (congrFun this X) Y).symm
  have hu : TensorCat.SimpleClass.unit ℂ C = e (Canon.unitClass ℂ C) := rfl
  -- the official character of a class is the character of the proofs
  have hchar (Y X : Canon.SimpleClass C) :
      TensorCat.dualSMatrix ℂ (TensorCat.otherTwist C) (TensorCat.SimpleClass.dual ℂ (e Y)) (e X) /
          TensorCat.dualSMatrix ℂ (TensorCat.otherTwist C) (TensorCat.SimpleClass.unit ℂ C) (e X) =
        Canon.algebraicChar X (Canon.GrothendieckRing.basis ℂ C Y) := by
    rw [Canon.coe_algebraicChar_basis, TensorCat.dualSMatrix_apply_eq_sMatrix,
      TensorCat.dualSMatrix_apply_eq_sMatrix, TensorCat.SimpleClass.dual_unit,
      TensorCat.SimpleClass.dual_dual, hu, hSS, hSS, Canon.sMatrix_comm,
      Canon.sMatrix_unitClass_left]
  rw [StandardForms.CentralCharge.IsGaloisPermutation, and_iff_right hmod]
  refine ⟨fun h X => ?_, fun h i j => ?_⟩
  · obtain ⟨Z, hZ⟩ := e.surjective (π (e X))
    refine hZ.symm.trans (congrArg e (Canon.algebraicChar_injective hS ?_))
    have := Fintype.ofFinite (Canon.SimpleClass C)
    refine RingHom.ext fun a => ?_
    rw [← (Canon.GrothendieckRing.basis ℂ C).sum_repr a, map_sum, map_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [map_zsmul, map_zsmul]
    obtain ⟨hm, hσ⟩ := h (TensorCat.SimpleClass.dual ℂ (e Y)) (e X)
    rw [← hZ] at hσ
    refine congrArg _ ((Subtype.ext ((hchar Y Z).symm.trans hσ.symm)).trans ?_)
    exact (congrArg σ (Subtype.ext (hchar Y X))).trans
      (Canon.algebraicChar_galoisIndex hS σ X _).symm
  · obtain ⟨Y, hY⟩ := e.surjective (TensorCat.SimpleClass.dual ℂ i)
    obtain ⟨X, rfl⟩ := e.surjective j
    obtain rfl : TensorCat.SimpleClass.dual ℂ (e Y) = i := by
      rw [hY, TensorCat.SimpleClass.dual_dual]
    refine ⟨hchar Y X ▸ SetLike.coe_mem _, ?_⟩
    rw [show π (e X) = e (Canon.galoisIndex hS σ X) from h X]
    refine Eq.trans ?_ (hchar Y (Canon.galoisIndex hS σ X)).symm
    rw [Canon.algebraicChar_galoisIndex]
    exact congrArg (fun z => ((σ z : algebraicClosure ℚ ℂ) : ℂ)) (Subtype.ext (hchar Y X))

/-- The classes of the proofs give a Galois permutation in the official sense. -/
theorem isGaloisPermutation_galoisPerm (hS : IsUnit (Canon.sMatrix ℂ C))
    (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) :
    haveI := TensorCat.IsFusion.of_otherFusionCategory ℂ C
    StandardForms.CentralCharge.IsGaloisPermutation (TensorCat.otherTwist C) σ
      (TensorCat.otherSimpleClassEquiv.permCongr (Canon.galoisPerm hS σ)) :=
  (isGaloisPermutation_iff_galoisIndex hS σ _).2 fun _ => rfl

end Published3.Links.GaloisPermutation
