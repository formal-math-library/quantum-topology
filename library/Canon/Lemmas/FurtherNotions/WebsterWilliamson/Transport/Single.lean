import Canon.Lemmas.ClassicalLanglands.RightDerivedDegreeZero
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSingle
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Objects in one degree

An exact functor on derived categories takes an object in degree zero to its value in degree zero.
So it detects such objects if it is faithful, and it detects which object it is if it is fully
faithful.

## Main results

* `FurtherNotions.WebsterWilliamson.isIso_unit_of_derived`: the unit of an adjunction.
* `FurtherNotions.WebsterWilliamson.isIso_toRightDerivedPlusSingle_of_isZero`: left exact functors.
* `FurtherNotions.WebsterWilliamson.exists_iso_single_of_mapDerivedPlus`: faithful functors.
* `FurtherNotions.WebsterWilliamson.nonempty_iso_of_mapDerivedPlus_iso`: fully faithful functors.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B]

instance : (Plus.singleFunctor A 0).Full := .of_comp_faithful_iso (Plus.singleFunctorιIso A 0)

instance : (Plus.singleFunctor A 0).Faithful := .of_comp_iso (Plus.singleFunctorιIso A 0)

/-- An exact left adjoint has an invertible unit if its derived functor does. -/
theorem isIso_unit_of_derived {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) [L.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] {P : Plus B ⥤ Plus A}
    (adj' : L.mapDerivedPlus ⊣ P) (h : IsIso adj'.unit) : IsIso adj.unit := by
  have := adj'.full_L_of_isSplitEpi_unit_app
  have := adj'.faithful_L_of_mono_unit_app
  have : (L ⋙ Plus.singleFunctor B 0).Full := .of_iso (singlePlusIso L)
  have : (L ⋙ Plus.singleFunctor B 0).Faithful := .of_iso (singlePlusIso L)
  have : L.Full := .of_comp_faithful L (Plus.singleFunctor B 0)
  have : L.Faithful := .of_comp L (Plus.singleFunctor B 0)
  infer_instance

/-- An object placed in degree `n` has no cohomology in other degrees. -/
theorem isZero_homology_single (X : A) {n i : ℤ} (hi : i ≠ n) :
    IsZero ((Plus.homologyFunctor A i).obj ((Plus.singleFunctor A n).obj X)) :=
  hi.lt_or_gt.elim (fun h ↦ isZero_of_isGE ((singleFunctor A n).obj X) n i h)
    fun h ↦ isZero_of_isLE ((singleFunctor A n).obj X) n i h

/-- The derived functor of a left exact functor takes an object in degree zero to its value there,
if the result has no cohomology in other degrees. -/
theorem isIso_toRightDerivedPlusSingle_of_isZero (F : A ⥤ B) [F.Additive] [EnoughInjectives A]
    [PreservesFiniteLimits F] {X : A} (h : ∀ n ≠ 0, IsZero ((Plus.homologyFunctor B n).obj
      (F.rightDerivedFunctorPlus.obj ((Plus.singleFunctor A 0).obj X)))) :
    IsIso (F.toRightDerivedPlusSingle.app X) := by
  refine (Plus.isIso_iff _).2 fun n ↦ ?_
  obtain rfl | hn := eq_or_ne n 0
  · exact F.isIso_homology_map_toRightDerivedPlusSingle X
  · exact ⟨0, (isZero_homology_single _ hn).eq_of_src _ _, (h n hn).eq_of_src _ _⟩

variable (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]

/-- A map between the values of an exact functor at objects in degree zero comes from a map between
its values at the objects. -/
theorem exists_mapDerivedPlus_single_eq {V W : A} (f : P.mapDerivedPlus.obj
      ((Plus.singleFunctor A 0).obj V) ⟶ P.mapDerivedPlus.obj ((Plus.singleFunctor A 0).obj W)) :
    ∃ g₀ : P.obj V ⟶ P.obj W, ∀ g : V ⟶ W, P.map g = g₀ →
      P.mapDerivedPlus.map ((Plus.singleFunctor A 0).map g) = f := by
  let e := singlePlusIso P
  obtain ⟨g₀, hg₀⟩ := (Plus.singleFunctor B 0).map_surjective (e.inv.app V ≫ f ≫ e.hom.app W)
  refine ⟨g₀, fun g hg ↦ ?_⟩
  have h := e.hom.naturality g
  dsimp at h hg₀
  rw [hg, hg₀, Iso.hom_inv_id_app_assoc] at h
  exact (cancel_mono (e.hom.app W)).1 h

variable [P.Faithful]

/-- A complex is an object in degree zero if its value under a faithful exact functor is. -/
theorem exists_iso_single_of_mapDerivedPlus {N : Plus A} {V : B}
    (e : P.mapDerivedPlus.obj N ≅ (Plus.singleFunctor B 0).obj V) :
    ∃ G, Nonempty (N ≅ (Plus.singleFunctor A 0).obj G) := by
  have h (n : ℤ) (hn : n ≠ 0) : IsZero ((Plus.homologyFunctor A n).obj N) := by
    have h₁ : IsZero (P.obj ((Plus.homologyFunctor A n).obj N)) :=
      (isZero_homology_single V hn).of_iso ((P.mapDerivedPlusHomologyIso n).symm.app N ≪≫
        (Plus.homologyFunctor B n).mapIso e)
    exact (IsZero.iff_id_eq_zero _).2 (P.map_injective (h₁.eq_of_src _ _))
  have : N.obj.IsGE 0 := (isGE_iff _ _).2 fun i hi ↦ h i hi.ne
  have : N.obj.IsLE 0 := (isLE_iff _ _).2 fun i hi ↦ h i hi.ne'
  obtain ⟨G, ⟨i⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE N.obj 0
  exact ⟨G, ⟨TStructure.t.plus.fullyFaithfulι.preimageIso i⟩⟩

/-- If the value of an exact fully faithful functor at a complex is its value at an object in one
degree, the complex is this object in this degree. -/
theorem nonempty_iso_of_mapDerivedPlus_iso [P.Full] {N : Plus A} {G : A} {k : ℤ}
    (e : P.mapDerivedPlus.obj N ≅ P.mapDerivedPlus.obj (((Plus.singleFunctor A 0).obj G)⟦k⟧)) :
    Nonempty (N ≅ ((Plus.singleFunctor A 0).obj G)⟦k⟧) := by
  let e' : P.mapDerivedPlus.obj (N⟦-k⟧) ≅ (Plus.singleFunctor B 0).obj (P.obj G) :=
    (P.mapDerivedPlus.commShiftIso (-k)).app N ≪≫ (shiftFunctor _ (-k)).mapIso (e ≪≫
      (P.mapDerivedPlus.commShiftIso k).app _) ≪≫ shiftShiftNeg _ k ≪≫ (singlePlusIso P).app G
  obtain ⟨G', ⟨i⟩⟩ := exists_iso_single_of_mapDerivedPlus P e'
  let j : P.obj G' ≅ P.obj G := (Plus.singleFunctor B 0).preimageIso
    ((singlePlusIso P).symm.app G' ≪≫ P.mapDerivedPlus.mapIso i.symm ≪≫ e')
  exact ⟨(shiftNegShift N k).symm ≪≫ (shiftFunctor _ k).mapIso
    (i ≪≫ (Plus.singleFunctor A 0).mapIso (P.preimageIso j))⟩

end FurtherNotions.WebsterWilliamson
