/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.ComponentsInjective
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.SmallerContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.NonzeroNerves

/-!
# The components of the Witt space are the super Witt classes

Connected étale algebras in the braided category of a context can be condensed along a path of the
Witt space.  So every component has a context whose category is completely anisotropic, and such
categories are determined by their class in the super Witt group.

* `HigherFusion.WittContext.exists_condensed`: condensation stays in a component.
* `HigherFusion.superClassOfComponent_bijective`: the components are the super Witt classes.
-/

universe u

open CategoryTheory MonoidalCategory TensorCat
open FurtherProofs.MultifusionClassification (BimoduleContext FPdimCat_endUnit_eq
  isEquivalence_endMap)

namespace HigherFusion

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- **Condensation stays in a component** of the Witt space and lowers the dimension. -/
theorem WittContext.exists_condensed (X : WittContext.{u, u} k 0) (R : (endUnit X).carrier)
    [hM : MonObj R] (hR : IsCondensable k R) (hi : IsEmpty (R ≅ 𝟙_ (endUnit X).carrier)) :
    ∃ Y : WittContext.{u, u} k 0, component X = component Y ∧
      2 * FPdimCat k (endUnit Y).carrier ≤ FPdimCat k (endUnit X).carrier := by
  let B := (BimoduleContext.ofWitt k 0).obj X
  obtain ⟨z, η, W, Φ, hW⟩ := @BimoduleContext.exists_condensed k _ _ _ B R hM hR hi
  let Y := (reindex fun _ : Fin 1 => 1).obj W.nonzeroPart
  have h₁ : component B.nonzeroPart = component X :=
    component_eq_of_hom ⟨_, isEquivalence_endMap B.isWeakEquivalence_nonzero⟩
  have h₂ := component_eq_of_hom (BimoduleContext.nonzeroMap (f := id) η)
  have h₃ := component_eq_of_hom (BimoduleContext.nonzeroMap (f := id) Φ)
  have h₄ := component_eq_of_hom
    (BimoduleContext.nonzeroMap (Y := W) (f := fun _ : Fin 1 => 0) (𝟙 _))
  exact ⟨Y, h₁.symm.trans (h₂.trans (h₃.symm.trans (h₄.trans (component_reindex _ 0 1)))),
    le_of_eq_of_le (congrArg (2 * ·) (@FPdimCat_endUnit_eq k _ _ _ _ _ _
      W.isWeakEquivalence_nonzero 1 (endUnit Y).isFusion (W.isInvertible.isFusion 1))) hW⟩

/-- **The components of the Witt space are the classes in the super Witt group.** -/
theorem superClassOfComponent_bijective : Function.Bijective (superClassOfComponent (k := k)) :=
  ⟨superClassOfComponent_injective WittContext.exists_condensed, superClassOfComponent_surjective⟩

end HigherFusion
