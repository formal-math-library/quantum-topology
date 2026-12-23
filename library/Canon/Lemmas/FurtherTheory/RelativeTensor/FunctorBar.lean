import Canon.Lemmas.FurtherTheory.ProductTensor.BarMap
import Canon.Lemmas.Quasicategory.CurryEvaluation
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Bar constructions and families of maps of modules

A family of maps of right modules, indexed by `K`, gives a family of maps of bar constructions.  A
functor `P₀` out of the target then becomes a functor out of the source with values in the
functors `K ⟶ Y`.

## Main definitions

* `FurtherTheory.barFamily`, `FurtherTheory.barValues`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace FurtherTheory

variable {A N K : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {l : N ⟶ A}

/-- The functor at one object of the source. -/
theorem curry_braiding_app {B Y : SSet.{u}} (G : B ⊗ K ⟶ Y) (b : B _⦋0⦌) :
    (MonoidalClosed.curry ((β_ K B).hom ≫ G)).app _ b =
      SSet.diagramVertex (lift (SSet.const b) (𝟙 K) ≫ G) := by
  rw [← SSet.diagramVertex_homOfVertex_eq ((MonoidalClosed.curry ((β_ K B).hom ≫ G)).app _ b),
    SSet.homOfVertex_curry_app, lift_braiding_hom_assoc]

section Family

variable {M M₀ Y : SSet.{u}} {r : M ⟶ A} {r₀ : M₀ ⟶ A} {S : M ⊗ K ⟶ M₀}

/-- A family of maps of right modules gives a family of maps of bar constructions. -/
def barFamily (l : N ⟶ A) (hS : S ≫ r₀ = fst M K ≫ r) : pullback r l ⊗ K ⟶ pullback r₀ l :=
  pullback.lift (pullback.fst r l ▷ K ≫ S) (fst _ _ ≫ pullback.snd r l)
    (by rw [Category.assoc, hS, whiskerRight_fst_assoc, pullback.condition, Category.assoc])

variable (hS : S ≫ r₀ = fst M K ≫ r)

include hS in
/-- A member of a family of maps of right modules. -/
theorem lift_const_comp_base (k : K _⦋0⦌) : (lift (𝟙 M) (SSet.const k) ≫ S) ≫ r₀ = r := by
  rw [Category.assoc, hS, lift_fst_assoc, Category.id_comp]

/-- A member of the family of maps of bar constructions. -/
theorem lift_const_barFamily (k : K _⦋0⦌) : lift (𝟙 _) (SSet.const k) ≫ barFamily l hS =
    moduleBarMap l (lift_const_comp_base hS k) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, barFamily, pullback.lift_fst, moduleBarMap_fst, lift_whiskerRight_assoc,
      comp_lift_assoc, Category.id_comp, Category.comp_id, comp_const]
  · rw [Category.assoc, barFamily, pullback.lift_snd, moduleBarMap_snd, lift_fst_assoc,
      Category.id_comp]

/-- The family of maps of bar constructions lies over the base. -/
theorem barFamily_toBase (p : A ⟶ NDelta.{u} 1) :
    barFamily l hS ≫ barToBase p r₀ l = fst _ K ≫ barToBase p r l := by
  rw [barToBase, barToBase, barFamily, pullback.lift_fst_assoc, Category.assoc, reassoc_of% hS,
    whiskerRight_fst_assoc]

/-- The functors given by the values of `P₀` on a family. -/
def barValues (P₀ : pullback r₀ l ⟶ Y) : pullback r l ⟶ (ihom K).obj Y :=
  MonoidalClosed.curry ((β_ K _).hom ≫ barFamily l hS ≫ P₀)

/-- The value at one object. -/
theorem barValues_evalAt (P₀ : pullback r₀ l ⟶ Y) (k : K _⦋0⦌) :
    barValues hS P₀ ≫ SSet.evalAt Y k = moduleBarMap l (lift_const_comp_base hS k) ≫ P₀ := by
  rw [barValues, SSet.curry_comp_evalAt, ← lift_const_barFamily, ← Category.assoc,
    lift_braiding_hom, Category.assoc]

/-- The functor at one object. -/
theorem barValues_app (P₀ : pullback r₀ l ⟶ Y) (x : (pullback r l) _⦋0⦌) :
    (barValues hS P₀).app _ x =
      SSet.diagramVertex (lift (SSet.const x) (𝟙 K) ≫ barFamily l hS ≫ P₀) :=
  curry_braiding_app _ x

end Family

end FurtherTheory
