/-
Maps into the simplicial set of sections of a relative nerve, as sections over a product.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.SectionMaps
import Canon.Lemmas.Links2.Proofs.HigherCategory.NerveSectionSpace

/-!
# Maps into the simplicial set of sections

For the proofs a map `d` from `B` to the simplicial set of sections over `p : X ⟶ nerve I` of the
relative nerve of a diagram gives the section `Canon.NerveSection.sectionOfMap d` over `X × B`.
This is Mathlib's `CategoryTheory.MonoidalClosed.uncurry`, which makes a map out of `X × B` of a map
from `B` into a simplicial set of maps out of `X`.

## Main results

* `Published2.Links.HigherCategory.uncurry_comp_sectionSpaceIso`: the two sections agree.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite InfinityCat
open Canon (NerveSection)

noncomputable section

namespace Published2.Links.HigherCategory

/-- The product of two simplicial sets in a larger universe. -/
def uliftTensorIso (X B : SSet.{0}) :
    SSet.uliftFunctor.{u, 0}.obj X ⊗ SSet.uliftFunctor.{u, 0}.obj B ≅
      SSet.uliftFunctor.{u, 0}.obj (X ⊗ B) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun z => ⟨(z.1.down, z.2.down)⟩
      invFun := fun z => (⟨z.down.1⟩, ⟨z.down.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })
    fun _ => rfl

variable {I : Type} [SmallCategory I] {X B : SSet.{0}} {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}}

/-- The map into the sections that a section over the product `X × B` gives is its curried map. -/
theorem mapOfSection_comp_toMaps (t : NerveSection (fst X B ≫ p) F) :
    NerveSection.mapOfSection t ≫ toMaps p F ≫ Subcomplex.ι _ =
      MonoidalClosed.curry ((uliftTensorIso X B).hom ≫ sectionMap t) := by
  refine SSet.hom_ext fun ⟨⟨k⟩⟩ => ConcreteCategory.hom_ext _ _ fun ⟨b⟩ => ?_
  let b' : (SSet.uliftFunctor.{u, 0}.obj B) _⦋k⦌ := ⟨b⟩
  have h : (MonoidalClosed.curry ((uliftTensorIso X B).hom ≫ sectionMap t)).app (op ⦋k⦌) b' =
      mapSimplex (SSet.uliftFunctor.{u, 0}.obj X ◁ SSet.yonedaEquiv.symm b' ≫
        (uliftTensorIso X B).hom ≫ sectionMap t) := by
    rw [mapSimplex, MonoidalClosed.curry_natural_left, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  refine Eq.trans (congrArg mapSimplex ?_) h.symm
  exact congrArg ((uliftProdIso X ⦋k⦌).hom ≫ ·)
    (uliftMap_sectionMap t (X ◁ SSet.yonedaEquiv.symm b)).symm

/-- The section over the product `X × B` that a map from `B` into the sections gives is the map that
Mathlib's `uncurry` gives. -/
theorem uncurry_comp_toMaps (d : SSet.uliftFunctor.{u, 0}.obj B ⟶ NerveSection.sectionSpace p F) :
    MonoidalClosed.uncurry (d ≫ toMaps p F ≫ Subcomplex.ι _) =
      (uliftTensorIso X B).hom ≫ sectionMap (NerveSection.sectionOfMap d) := by
  rw [← MonoidalClosed.eq_curry_iff, ← mapOfSection_comp_toMaps,
    NerveSection.mapOfSection_sectionOfMap]

/-- **A map into the sections is a section over the product.**  Let `a : P ⟶ X` be the base change
along `p` of the official relative nerve, and `b` the map from `P` to the relative nerve.  A map `d`
from `B` to the simplicial set of sections of the proofs is a map to the official simplicial set of
sections of `a`.  Mathlib's `uncurry` makes it a map from `X × B` to `P`, and the composite of this
map with `b` is the map of the section `Canon.NerveSection.sectionOfMap d` over `X × B`. -/
theorem uncurry_comp_sectionSpaceIso {P : SSet.{u}} {a : P ⟶ SSet.uliftFunctor.{u, 0}.obj X}
    {b : P ⟶ Export.relativeNerve (smallDiagram F)}
    (sq : IsPullback a b (SSet.uliftFunctor.map p ≫ (smallNerveIso I).hom)
      (Export.relativeNerve.proj (smallDiagram F)))
    (d : SSet.uliftFunctor.{u, 0}.obj B ⟶ NerveSection.sectionSpace p F) :
    MonoidalClosed.uncurry (d ≫ (sectionSpaceIso sq).hom ≫ (InfinityCat.sectionSpace a).ι) ≫ b =
      (uliftTensorIso X B).hom ≫ sectionMap (NerveSection.sectionOfMap d) := by
  rw [← uncurry_comp_toMaps, ← sectionSpaceIso_hom_comp sq, ← MonoidalClosed.uncurry_natural_right]
  rfl

end Published2.Links.HigherCategory
