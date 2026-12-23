/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# Products of maps over a parameter

Two maps `X ⨯ S ⟶ Y ⨯ S` over the parameter `S` have a product `(X₁ ⨯ X₂) ⨯ S ⟶ (Y₁ ⨯ Y₂) ⨯ S`
over it, a composite of a base change of each. So it inherits their properties stable under base
change and composition, and its range consists of the points over both ranges.

## Main definitions

* `LanglandsSatake.parameterProdMap`

## Main results

* `LanglandsSatake.property_parameterProdMap`, `LanglandsSatake.range_parameterProdMap`
-/

universe v u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace LanglandsSatake

attribute [local simp] prod.lift_fst prod.lift_snd prod.lift_fst_assoc prod.lift_snd_assoc
  prod.map_fst prod.map_snd prod.map_fst_assoc prod.map_snd_assoc

section Category

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C] {X₁ X₂ Y₁ Y₂ S : C}
  (f : X₁ ⨯ S ⟶ Y₁ ⨯ S) (g : X₂ ⨯ S ⟶ Y₂ ⨯ S)

/-- The product over the parameter of two maps. -/
def parameterProdMap : (X₁ ⨯ X₂) ⨯ S ⟶ (Y₁ ⨯ Y₂) ⨯ S :=
  prod.lift (prod.lift (prod.map prod.fst (𝟙 S) ≫ f ≫ prod.fst)
    (prod.map prod.snd (𝟙 S) ≫ g ≫ prod.fst)) prod.snd

@[reassoc]
theorem parameterProdMap_snd : parameterProdMap f g ≫ prod.snd = prod.snd :=
  prod.lift_snd _ _

variable {f g}

@[reassoc]
theorem parameterProdMap_map_fst (hf : f ≫ prod.snd = prod.snd) :
    parameterProdMap f g ≫ prod.map prod.fst (𝟙 S) = prod.map prod.fst (𝟙 S) ≫ f := by
  apply Limits.prod.hom_ext <;> simp [parameterProdMap, hf]

@[reassoc]
theorem parameterProdMap_map_snd (hg : g ≫ prod.snd = prod.snd) :
    parameterProdMap f g ≫ prod.map prod.snd (𝟙 S) = prod.map prod.snd (𝟙 S) ≫ g := by
  apply Limits.prod.hom_ext <;> simp [parameterProdMap, hg]

theorem parameterProdMap_comp {Z₁ Z₂ : C} {f' : Y₁ ⨯ S ⟶ Z₁ ⨯ S} {g' : Y₂ ⨯ S ⟶ Z₂ ⨯ S}
    (hf : f ≫ prod.snd = prod.snd) (hg : g ≫ prod.snd = prod.snd) :
    parameterProdMap f g ≫ parameterProdMap f' g' = parameterProdMap (f ≫ f') (g ≫ g') := by
  apply Limits.prod.hom_ext
  · apply Limits.prod.hom_ext
    · simpa [parameterProdMap] using
        congr($(parameterProdMap_map_fst (g := g) hf) ≫ f' ≫ prod.fst)
    · simpa [parameterProdMap] using
        congr($(parameterProdMap_map_snd (f := f) hg) ≫ g' ≫ prod.fst)
  · simp [parameterProdMap]

/-- With an identity in the second place the product is a base change of the map. -/
theorem isPullback_parameterProdMap_left (hf : f ≫ prod.snd = prod.snd) :
    IsPullback (parameterProdMap f (𝟙 (X₂ ⨯ S))) (prod.map prod.fst (𝟙 S))
      (prod.map prod.fst (𝟙 S)) f := by
  refine ⟨⟨parameterProdMap_map_fst hf⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => prod.lift (prod.lift (s.snd ≫ prod.fst) (s.fst ≫ prod.fst ≫ prod.snd))
      (s.fst ≫ prod.snd)) (fun s => ?_) (fun s => ?_) fun s m h₁ h₂ => ?_⟩⟩
  all_goals
    have hs : s.fst ≫ prod.snd = s.snd ≫ prod.snd := by
      simpa [hf, Category.assoc] using congr($(s.condition) ≫ prod.snd)
  · have h := congr($(s.condition) ≫ prod.fst)
    have e : prod.lift (s.snd ≫ prod.fst) (s.fst ≫ prod.snd) = s.snd := by
      apply Limits.prod.hom_ext <;> simp [hs]
    apply Limits.prod.hom_ext
    · apply Limits.prod.hom_ext <;> simp [parameterProdMap, reassoc_of% e]
      simpa using h.symm
    · simp [parameterProdMap]
  · apply Limits.prod.hom_ext <;> simp [hs]
  · apply Limits.prod.hom_ext
    · apply Limits.prod.hom_ext
      · simp [← h₂]
      · simp [← h₁, parameterProdMap]
    · simp [← h₁, parameterProdMap]

/-- With an identity in the first place the product is a base change of the map. -/
theorem isPullback_parameterProdMap_right (hg : g ≫ prod.snd = prod.snd) :
    IsPullback (parameterProdMap (𝟙 (X₁ ⨯ S)) g) (prod.map prod.snd (𝟙 S))
      (prod.map prod.snd (𝟙 S)) g := by
  refine ⟨⟨parameterProdMap_map_snd hg⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => prod.lift (prod.lift (s.fst ≫ prod.fst ≫ prod.fst) (s.snd ≫ prod.fst))
      (s.fst ≫ prod.snd)) (fun s => ?_) (fun s => ?_) fun s m h₁ h₂ => ?_⟩⟩
  all_goals
    have hs : s.fst ≫ prod.snd = s.snd ≫ prod.snd := by
      simpa [hg, Category.assoc] using congr($(s.condition) ≫ prod.snd)
  · have h := congr($(s.condition) ≫ prod.fst)
    have e : prod.lift (s.snd ≫ prod.fst) (s.fst ≫ prod.snd) = s.snd := by
      apply Limits.prod.hom_ext <;> simp [hs]
    apply Limits.prod.hom_ext
    · apply Limits.prod.hom_ext <;> simp [parameterProdMap, reassoc_of% e]
      simpa using h.symm
    · simp [parameterProdMap]
  · apply Limits.prod.hom_ext <;> simp [hs]
  · apply Limits.prod.hom_ext
    · apply Limits.prod.hom_ext
      · simp [← h₁, parameterProdMap]
      · simp [← h₂]
    · simp [← h₁, parameterProdMap]

end Category

section Scheme

variable {B : Scheme.{u}} {X₁ X₂ Y₁ Y₂ S : Over B} {f : X₁ ⨯ S ⟶ Y₁ ⨯ S} {g : X₂ ⨯ S ⟶ Y₂ ⨯ S}
  (hf : f ≫ prod.snd = prod.snd) (hg : g ≫ prod.snd = prod.snd)

include hf in
/-- The product over the parameter is a composite of base changes of the two maps. -/
theorem parameterProdMap_eq :
    parameterProdMap f g =
      parameterProdMap f (𝟙 (X₂ ⨯ S)) ≫ parameterProdMap (𝟙 (Y₁ ⨯ S)) g := by
  rw [parameterProdMap_comp hf (Category.id_comp _), Category.comp_id, Category.id_comp]

include hf hg in
/-- **Properties stable under base change and composition pass to the product.** -/
theorem property_parameterProdMap (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (hcomp : ∀ {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z), P a → P b → P (a ≫ b))
    (hPf : P f.left) (hPg : P g.left) : P (parameterProdMap f g).left := by
  rw [parameterProdMap_eq hf, Over.comp_left]
  exact hcomp _ _
    (P.of_isPullback ((isPullback_parameterProdMap_left hf).map (Over.forget B)).flip hPf)
    (P.of_isPullback ((isPullback_parameterProdMap_right hg).map (Over.forget B)).flip hPg)

/-- The range of a base change. -/
theorem range_eq_preimage_of_isPullback {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) :
    Set.range fst = f ⁻¹' Set.range g := by
  have e : fst = h.isoPullback.hom ≫ pullback.fst f g := h.isoPullback_hom_fst.symm
  rw [e, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.2 h.isoPullback.hom.surjective, Set.image_univ,
    Scheme.Pullback.range_fst]

include hf hg in
/-- **The range of the product** consists of the points over both ranges. -/
theorem range_parameterProdMap :
    Set.range (parameterProdMap f g).left =
      (prod.map prod.fst (𝟙 S) : (Y₁ ⨯ Y₂) ⨯ S ⟶ Y₁ ⨯ S).left ⁻¹' Set.range f.left ∩
        (prod.map prod.snd (𝟙 S) : (Y₁ ⨯ Y₂) ⨯ S ⟶ Y₂ ⨯ S).left ⁻¹' Set.range g.left := by
  have h₁ := range_eq_preimage_of_isPullback
    ((isPullback_parameterProdMap_left (X₂ := X₂) hf).map (Over.forget B))
  have h₂ := range_eq_preimage_of_isPullback
    ((isPullback_parameterProdMap_right (X₁ := Y₁) hg).map (Over.forget B))
  simp only [Over.forget_map] at h₁ h₂
  have e : (parameterProdMap (𝟙 (Y₁ ⨯ S)) g).left ≫
      (prod.map prod.fst (𝟙 S) : (Y₁ ⨯ Y₂) ⨯ S ⟶ Y₁ ⨯ S).left =
        (prod.map prod.fst (𝟙 S) : (Y₁ ⨯ X₂) ⨯ S ⟶ Y₁ ⨯ S).left := by
    rw [← Over.comp_left, parameterProdMap_map_fst (Category.id_comp _), Category.comp_id]
  rw [parameterProdMap_eq hf, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp]
  refine Set.ext fun t => ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨w, hw⟩ := (Set.ext_iff.1 h₁ u).1 hu
    exact ⟨⟨w, hw.trans congr($e u).symm⟩, (Set.ext_iff.1 h₂ _).1 ⟨u, rfl⟩⟩
  · rintro ⟨ht₁, ht₂⟩
    obtain ⟨u, rfl⟩ := (Set.ext_iff.1 h₂ t).2 ht₂
    obtain ⟨w, hw⟩ := ht₁
    exact ⟨u, (Set.ext_iff.1 h₁ u).2 ⟨w, hw.trans congr($e u)⟩, rfl⟩

end Scheme

end LanglandsSatake

end
