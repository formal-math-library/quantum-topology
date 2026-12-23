/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.LMLinear.SegalSections

/-!
# Sections over the arrows out of a value of the diagram

Let `k` be an object of `Δᵒᵖ × [1]`.  CoCartesian sections over the category of all maps from the
value at `k` of the diagram of a left module to the values of this diagram are determined by their
value at the identity, as soon as the fibre over every inert map is the product of those over its
letters.

## Main results

* `InfinityCat.CutArrows.descends_proj_identity`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat.KanExtension

noncomputable section

namespace InfinityCat.CutArrows

variable {X : SSet.{u}} {P : X ⟶ nerve (AsSmall.{u} (SimplexCategoryᵒᵖ × Fin 2))}

/-- **Sections with coefficients over `Δᵒᵖ × [1]` descend to the identity** of a value of the
diagram if the fibre over every value is the product of those over its letters. -/
theorem descends_proj_identity (hP : IsCoCartesianFibration P)
    (hs : ∀ (x : SimplexCategoryᵒᵖ × Fin 2)
      (y : Fin (lcutGammaFunctor.obj x).n → SimplexCategoryᵒᵖ × Fin 2) (a : ∀ i, x ⟶ y i),
      (∀ i, (lcutGammaFunctor.obj (y i)).n = 1) →
      (∀ i j, (LM.Hom.toAss (lcutGammaFunctor.map (a i))).fibre j = [i]) →
      SplitsFibreOver P fun i =>
        nerve.edgeMk ((AsSmall.up : _ ⥤ AsSmall.{u} (SimplexCategoryᵒᵖ × Fin 2)).map (a i)))
    (k : AsSmall.{u} (SimplexCategoryᵒᵖ × Fin 2)) :
    MarkedPair.Descends P (nerveMap (StructuredArrow.proj (smallGamma.obj k) smallGamma))
      (SSet.const (nerveEquiv.symm (StructuredArrow.mk (𝟙 (smallGamma.{u}.obj k)))) :
        Δ[0] ⟶ _) := by
  let s : LM := lcutGammaFunctor.obj (AsSmall.down.obj k)
  have hid : ∀ i, (LM.Hom.toAss (𝟙 s)).fibre i = [i] := fun _ => rfl
  let x : InertArrows s := ⟨StructuredArrow.mk (𝟙 s), (isInertArrow_iff _).2 fun i => ⟨i, hid i⟩⟩
  obtain ⟨l, a, -, ha⟩ := exists_areLegs x
  obtain rfl : l = id := funext fun i =>
    List.singleton_injective ((ha i).1.symm.trans (hid i))
  refine (MarkedPair.descends_discrete_iff_descends_const hP
    (c := fun i => smallLetter.{u} s ⟨i⟩)
    (fun i => (toSmall.{u} s).map (a i).hom) _ ?_).1 (descends_proj_letters hP hs s)
  exact (hs x.obj.right (fun i => (letter i).obj.right) (fun i => (a i).hom.right)
    (fun i => isLetter_letter i) fun i => (ha i).2).of_eq
      (ComposableArrows.ext₀ rfl) fun _ => ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm

end InfinityCat.CutArrows
