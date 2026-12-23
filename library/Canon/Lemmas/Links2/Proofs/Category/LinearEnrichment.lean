import Canon.CategoryTheory.Enriched.Tensored
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Linear categories as enriched categories

A `k`-linear category is a category enriched over `k`-modules.  A tensor of a module `V` and an
object `X` in the official sense is then an object `T` with a linear family of morphisms `X ⟶ T`,
indexed by the elements of `V`, through which every such family factors exactly once.

## Main results

* `Published2.Links.LinearEnrichment.enriched`: the enrichment.
* `Published2.Links.LinearEnrichment.isIso_tensorComparison_iff`: the property of a tensor in terms
  of families of morphisms.
* `Published2.Links.LinearEnrichment.tensor`: the tensor given by a universal family.
-/

open CategoryTheory MonoidalCategory TensorProduct

universe u v

noncomputable section

namespace Published2.Links.LinearEnrichment

variable (k : Type u) [CommRing k] (C : Type v) [Category.{u} C] [Preadditive C] [Linear k C]

/-- A `k`-linear category as a category enriched over `k`-modules: the module of morphisms from `X`
to `Y` is `X ⟶ Y`. -/
@[reducible] def enriched : EnrichedCategory (ModuleCat.{u} k) C where
  Hom X Y := ModuleCat.of k (X ⟶ Y)
  id X := ModuleCat.ofHom (LinearMap.toSpanSingleton k (X ⟶ X) (𝟙 X))
  comp X Y Z := ModuleCat.ofHom (TensorProduct.lift (Linear.comp X Y Z))
  id_comp X Y := by
    ext f
    change TensorProduct.lift (Linear.comp X X Y)
      (LinearMap.toSpanSingleton k (X ⟶ X) (𝟙 X) 1 ⊗ₜ[k] f) = f
    simp
  comp_id X Y := by
    ext f
    change TensorProduct.lift (Linear.comp X Y Y)
      (f ⊗ₜ[k] LinearMap.toSpanSingleton k (Y ⟶ Y) (𝟙 Y) 1) = f
    simp
  assoc W X Y Z := by
    rw [Iso.inv_comp_eq]
    refine ModuleCat.MonoidalCategory.tensor_ext₃' fun f g h => ?_
    change TensorProduct.lift (Linear.comp W Y Z)
      (TensorProduct.lift (Linear.comp W X Y) (f ⊗ₜ[k] g) ⊗ₜ[k] h) =
      TensorProduct.lift (Linear.comp W X Z)
        (f ⊗ₜ[k] TensorProduct.lift (Linear.comp X Y Z) (g ⊗ₜ[k] h))
    simp

variable {k C}

/-- The comparison map of a linear family of morphisms `X ⟶ T` composes a morphism out of `T` with
the members of the family. -/
theorem tensorComparison_apply {V : ModuleCat.{u} k} {X T : C} (ι : V →ₗ[k] (X ⟶ T)) (Z : C)
    (g : T ⟶ Z) :
    letI := enriched k C
    (tensorComparison (ModuleCat.{u} k) (m := X) (t := T) (ModuleCat.ofHom ι) Z).hom g =
      ModuleCat.ofHom (Linear.rightComp k X g ∘ₗ ι) :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- A linear family of morphisms `X ⟶ T` indexed by a module `V` exhibits `T` as a tensor of `V`
and `X` in the official sense exactly when every linear family of morphisms `X ⟶ Z` indexed by `V`
arises from it by composition with exactly one morphism `T ⟶ Z`. -/
theorem isIso_tensorComparison_iff {V : ModuleCat.{u} k} {X T : C} (ι : V →ₗ[k] (X ⟶ T)) (Z : C) :
    letI := enriched k C
    IsIso (tensorComparison (ModuleCat.{u} k) (m := X) (t := T) (ModuleCat.ofHom ι) Z) ↔
      Function.Bijective fun g : T ⟶ Z => Linear.rightComp k X g ∘ₗ ι := by
  let := enriched k C
  rw [← isIso_iff_of_reflects_iso _ (forget (ModuleCat.{u} k)), isIso_iff_bijective]
  refine (Function.Bijective.of_comp_iff'
    (ModuleCat.homEquiv (M := V) (N := .of k (X ⟶ Z))).bijective _).symm.trans (Iff.of_eq ?_)
  exact congrArg _ (funext fun g => congrArg ModuleCat.Hom.hom (tensorComparison_apply ι Z g))

/-- The official tensor of a module `V` and an object `X` that is given by a universal linear family
of morphisms out of `X`. -/
def tensor {V : ModuleCat.{u} k} {X T : C} (ι : V →ₗ[k] (X ⟶ T))
    (h : ∀ Z, Function.Bijective fun g : T ⟶ Z => Linear.rightComp k X g ∘ₗ ι) :
    letI := enriched k C
    EnrichedTensor (ModuleCat.{u} k) V X :=
  letI := enriched k C
  { obj := T
    unit := ModuleCat.ofHom ι
    isIso_comparison := fun Z => (isIso_tensorComparison_iff ι Z).2 (h Z) }

end Published2.Links.LinearEnrichment

end
