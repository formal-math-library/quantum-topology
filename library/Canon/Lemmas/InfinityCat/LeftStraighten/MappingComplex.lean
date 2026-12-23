import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting

/-!
# The mapping complexes of the simplicial category of left fibrations

The mapping complex `SSet.overSHom X Y` of the simplicial category of simplicial sets over `C` is
the simplicial set of maps over `C`, so it is a Kan complex when `Y` is a left fibration.

## Main results

* `SSet.overSHomIsoMapOver`: the comparison.
* `SSet.kanComplex_overSHom`: maps over `C` into a left fibration form a Kan complex.
* `SSet.LFib.quasicategory_nerve`: the coherent nerve of left fibrations over `C` is a
  quasicategory.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat
open SSet.modelCategoryQuillen

namespace SSet

variable {C : SSet.{u}}

/-- A simplex of the mapping complex over `C` as a map out of a product with a simplex. -/
def overSHomToMap {X Y : Over C} {n : SimplexCategoryᵒᵖ} (a : (overSHom X Y).obj n) :
    X.left ⊗ stdSimplex.obj n.unop ⟶ Y.left where
  app m := ↾fun z ↦ a.1.app m (stdSimplex.objEquiv z.2).op z.1
  naturality m m' g := by
    ext ⟨x, α⟩
    exact ConcreteCategory.congr_hom (a.1.naturality g (stdSimplex.objEquiv α).op) x

/-- A map out of a product with a simplex as a simplex of the mapping complex. -/
def overSHomOfMap {X Y : Over C} {n : SimplexCategoryᵒᵖ}
    (h : X.left ⊗ stdSimplex.obj n.unop ⟶ Y.left) (hh : h ≫ Y.hom = fst X.left _ ≫ X.hom) :
    (overSHom X Y).obj n :=
  ⟨{ app := fun m f ↦ ↾fun x ↦ h.app m
        ((x, stdSimplex.objEquiv.symm f.unop) : (X.left ⊗ stdSimplex.obj n.unop).obj m)
     naturality := fun g f ↦ by
       ext x
       exact NatTrans.naturality_apply h g
        ((x, stdSimplex.objEquiv.symm f.unop) : (X.left ⊗ stdSimplex.obj n.unop).obj _) },
    fun m f ↦ by
      ext x
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hh m)
        ((x, stdSimplex.objEquiv.symm f.unop) : (X.left ⊗ stdSimplex.obj n.unop).obj m)⟩

/-- The mapping complex over `C` is the simplicial set of maps over `C`. -/
noncomputable def overSHomIsoMapOver (X Y : Over C) : overSHom X Y ≅ mapOver X.hom Y.hom :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    { toFun := fun a ↦ ⟨overSHomToMap a, by
        ext m z
        exact ConcreteCategory.congr_hom (a.2 m (stdSimplex.objEquiv z.2).op) z.1⟩
      invFun := fun h ↦ overSHomOfMap h.1 h.2
      left_inv := fun a ↦ Subtype.ext (Functor.HomObj.ext (by
        funext m f
        ext x
        rfl))
      right_inv := fun h ↦ Subtype.ext (by
        ext m z
        rfl) })
    (fun g ↦ by
      ext a
      rfl)

/-- The maps over `C` into a left fibration form a Kan complex. -/
theorem kanComplex_overSHom (X Y : Over C) (hY : leftFibrations Y.hom) :
    KanComplex (overSHom X Y) := by
  have := leftFibrations.kanComplex_mapOver hY X.hom
  refine ⟨?_⟩
  refine ((HomotopicalAlgebra.fibrations SSet.{u}).arrow_mk_iso_iff ?_).2 this.mem
  exact Arrow.isoMk (overSHomIsoMapOver X Y) (Iso.refl _) (Limits.terminal.hom_ext _ _)

/-- The coherent nerve of the left fibrations over `C` is a quasicategory. -/
theorem LFib.quasicategory_nerve (C : SSet.{u}) : Quasicategory (LFib.nerve C) :=
  have : ∀ X Y : LFib C, KanComplex (SimplicialCategory.sHom X Y) := fun X Y ↦
    kanComplex_overSHom X.obj Y.obj Y.property
  inferInstance

end SSet
