import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Classes of objects that a fibre functor sees

Let `D` be a category with shifts and `σ` a functor from it to a derived category, for instance the
stalk at a point. We define three classes of objects of `D` by means of maps, shifts and `σ` alone,
so that equivalences that commute with shifts and with `σ` keep them. For the sheaves that are
locally constant on an open subset, which contains the point, and on its complement, they are the
sheaves (not complexes) that are zero on the complement, the complexes in degrees at most zero that
are zero on the open subset, and the sheaves that are zero on the open subset.

## Main definitions

* `Knot.ConormalSheaf.IsOpenModule`
* `Knot.ConormalSheaf.IsClosedBelow`
* `Knot.ConormalSheaf.IsClosedModule`

## Main results

* `Knot.ConormalSheaf.isOpenModule_iff`
* `Knot.ConormalSheaf.isClosedBelow_iff`
* `Knot.ConormalSheaf.isClosedModule_iff`
-/

open CategoryTheory Limits DerivedCategory

universe w v u

namespace Knot.ConormalSheaf

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] {D D' : Type*}
  [Category* D] [Category* D'] (σ : D ⥤ DerivedCategory C) {σ' : D' ⥤ DerivedCategory C}

section Definitions

variable [HasZeroMorphisms D]

/-- The objects with fibre in degree zero that have no maps to objects without fibre. -/
def IsOpenModule : ObjectProperty D := fun F =>
  (∀ n ≠ 0, IsZero ((homologyFunctor C n).obj (σ.obj F))) ∧
    ∀ G, IsZero (σ.obj G) → ∀ f : F ⟶ G, f = 0

variable [HasShift D ℤ]

/-- The objects without fibre that have no maps to the former in degrees at most zero. -/
def IsClosedBelow : ObjectProperty D := fun F =>
  IsZero (σ.obj F) ∧ ∀ G, IsOpenModule σ G → ∀ i ≤ (0 : ℤ), ∀ f : F ⟶ G⟦i⟧, f = 0

/-- Among them those without maps from suspensions of such objects. -/
def IsClosedModule : ObjectProperty D := fun F =>
  IsClosedBelow σ F ∧ ∀ G, IsClosedBelow σ G → ∀ f : G⟦(1 : ℤ)⟧ ⟶ F, f = 0

end Definitions

variable {σ} (e : D ≌ D') (i : e.functor ⋙ σ' ≅ σ)

variable [HasZeroMorphisms D] [HasZeroMorphisms D']

omit [Abelian C] [HasDerivedCategory.{w} C] [Category.{v} C] in
/-- Equivalences keep the absence of maps. -/
theorem forall_hom_eq_zero_iff {F G : D} {F' G' : D'} (a : e.functor.obj F ≅ F')
    (b : e.functor.obj G ≅ G') : (∀ f : F' ⟶ G', f = 0) ↔ ∀ f : F ⟶ G, f = 0 := by
  constructor
  · intro h f
    refine e.functor.map_injective ?_
    rw [e.functor.map_zero, ← cancel_epi a.inv, ← cancel_mono b.hom, h ((a.inv ≫ _) ≫ _), comp_zero,
      zero_comp]
  · intro h f
    obtain ⟨g, hg⟩ := e.functor.map_surjective (a.hom ≫ f ≫ b.inv)
    rw [← cancel_epi a.hom, ← cancel_mono b.inv, Category.assoc, ← hg, h g, e.functor.map_zero,
      comp_zero, zero_comp]

include i

/-- Equivalences over the fibre keep the first class. -/
theorem isOpenModule_iff {F : D} {F' : D'} (a : e.functor.obj F ≅ F') :
    IsOpenModule σ' F' ↔ IsOpenModule σ F := by
  have h {F F'} (a : e.functor.obj F ≅ F') : σ'.obj F' ≅ σ.obj F := σ'.mapIso a.symm ≪≫ i.app F
  refine and_congr (forall₂_congr fun n _ => ((homologyFunctor C n).mapIso (h a)).isZero_iff)
    ⟨fun H G hG => ?_, fun H G hG => ?_⟩
  · exact (forall_hom_eq_zero_iff e a (Iso.refl _)).1 (H _ (hG.of_iso (h (Iso.refl _))))
  · exact (forall_hom_eq_zero_iff e a (e.functor.objObjPreimageIso G)).2
      (H _ (hG.of_iso (h (e.functor.objObjPreimageIso G)).symm))

variable [HasShift D ℤ] [HasShift D' ℤ] [e.functor.CommShift ℤ]

/-- Equivalences over the fibre that commute with shifts keep the second class. -/
theorem isClosedBelow_iff {F : D} {F' : D'} (a : e.functor.obj F ≅ F') :
    IsClosedBelow σ' F' ↔ IsClosedBelow σ F := by
  refine and_congr (σ'.mapIso a.symm ≪≫ i.app F).isZero_iff ⟨fun H G hG n hn => ?_,
    fun H G hG n hn => ?_⟩
  · exact (forall_hom_eq_zero_iff e a ((e.functor.commShiftIso n).app G)).1
      (H _ ((isOpenModule_iff e i (Iso.refl _)).2 hG) n hn)
  · exact (forall_hom_eq_zero_iff e a ((e.functor.commShiftIso n).app _ ≪≫
      (shiftFunctor D' n).mapIso (e.functor.objObjPreimageIso G))).2
        (H _ ((isOpenModule_iff e i (e.functor.objObjPreimageIso G)).1 hG) n hn)

/-- Equivalences over the fibre that commute with shifts keep the third class. -/
theorem isClosedModule_iff {F : D} {F' : D'} (a : e.functor.obj F ≅ F') :
    IsClosedModule σ' F' ↔ IsClosedModule σ F := by
  refine and_congr (isClosedBelow_iff e i a) ⟨fun H G hG => ?_, fun H G hG => ?_⟩
  · exact (forall_hom_eq_zero_iff e ((e.functor.commShiftIso (1 : ℤ)).app G) a).1
      (H _ ((isClosedBelow_iff e i (Iso.refl _)).2 hG))
  · exact (forall_hom_eq_zero_iff e ((e.functor.commShiftIso (1 : ℤ)).app _ ≪≫
      (shiftFunctor D' (1 : ℤ)).mapIso (e.functor.objObjPreimageIso G)) a).2
        (H _ ((isClosedBelow_iff e i (e.functor.objObjPreimageIso G)).1 hG))

end Knot.ConormalSheaf
