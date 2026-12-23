import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Operators.ProjectionMap
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Tensoring with an invertible object

In a symmetric monoidal infinity-category let the classes of `x` and `y` have the unit as tensor
product.  Then tensoring with `x` and with `y` are inverse to each other as functors of the
underlying infinity-category.  The condition is kept by symmetric monoidal functors, reflected by
those that are fully faithful on homotopy categories, and follows from tensoring with `x` and then
`y` being the identity.

See more: Lurie, *Higher algebra*, Section 4.6.1.

## Main results

* `LanglandsSpectral.RankOne.isEquivalence_tensor_const`
* `LanglandsSpectral.RankOne.nonempty_tensor_iso_unit_of_comp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  InfinityCat.Operators

namespace LanglandsSpectral.RankOne

open SymmetricMonoidalInfinityCategory

variable {C D : SymmetricMonoidalInfinityCategory.{u}}
  {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
    (underlying C.proj : SSet.{u})}

/-- Tensoring with two objects one after the other is tensoring with their tensor product, so it is
the identity when that is the unit. -/
theorem areNaturallyEquivalent_tensor_const_comp (hT : C.IsTensorProduct T)
    {x y : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (e : objColour x ⊗ objColour y ≅ 𝟙_ (Colours (isOperatorCategory_homotopyIndex C))) :
    AreNaturallyEquivalent ((lift (𝟙 _) (SSet.const x) ≫ T) ≫ lift (𝟙 _) (SSet.const y) ≫ T)
      (𝟙 (underlying C.proj : SSet.{u})) := by
  let K : SSet.{u} := (underlying C.proj : SSet.{u})
  let c := constFunctor C K
  obtain ⟨i⟩ := nonempty_diagramColour_tensor_iso hT (𝟙 K) (SSet.const x)
  obtain ⟨j⟩ := nonempty_diagramColour_tensor_iso hT (lift (𝟙 K) (SSet.const x) ≫ T)
    (SSet.const y)
  rw [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
  refine nonempty_diagramColour_iso_iff.1 ⟨j.symm ≪≫
    (i.symm ≪≫ whiskerLeftIso _ (eqToIso (constFunctor_obj_objColour x).symm) ⊗ᵢ
      eqToIso (constFunctor_obj_objColour y).symm) ≪≫
    α_ (diagramColour (𝟙 K)) (c.obj (objColour x)) (c.obj (objColour y)) ≪≫
    whiskerLeftIso _ (Functor.Monoidal.μIso c _ _ ≪≫ c.mapIso e ≪≫
      (Functor.Monoidal.εIso c).symm) ≪≫ ρ_ _⟩

/-- **Tensoring with an invertible object is an equivalence.** -/
theorem isEquivalence_tensor_const (hT : C.IsTensorProduct T)
    {x y : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (e : objColour x ⊗ objColour y ≅ 𝟙_ (Colours (isOperatorCategory_homotopyIndex C))) :
    InfinityCat.IsEquivalence (lift (𝟙 _) (SSet.const x) ≫ T) :=
  ⟨C.underlyingQCat.property, C.underlyingQCat.property, _,
    (areNaturallyEquivalent_tensor_const_comp hT e).symm,
    areNaturallyEquivalent_tensor_const_comp hT (β_ _ _ ≪≫ e)⟩

/-- If tensoring with `x` and then with `y` is the identity, their tensor product is the unit. -/
theorem nonempty_tensor_iso_unit_of_comp (hT : C.IsTensorProduct T)
    {x y : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (h : AreNaturallyEquivalent
      ((lift (𝟙 _) (SSet.const x) ≫ T) ≫ lift (𝟙 _) (SSet.const y) ≫ T)
      (𝟙 (underlying C.proj : SSet.{u}))) :
    Nonempty (objColour x ⊗ objColour y ≅
      𝟙_ (Colours (isOperatorCategory_homotopyIndex C))) := by
  obtain ⟨z, hz⟩ := exists_unitObject C
  obtain ⟨u⟩ := nonempty_objColour_iso_unit hz
  let f := lift (𝟙 (underlying C.proj : SSet.{u})) (SSet.const x) ≫ T
  obtain ⟨i⟩ := nonempty_tensor_objColour_iso hT (𝟙 _) (SSet.const x) z
  obtain ⟨j⟩ := nonempty_tensor_objColour_iso hT f (SSet.const y) z
  rw [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const] at h
  obtain ⟨a, ha⟩ := h.exists_edge z
  have : Quasicategory (underlying C.proj : SSet.{u}) := C.underlyingQCat.property
  have := (isInvertibleEdge_iff_isIso_class a).1 ha
  let k : objColour ((lift f (SSet.const y) ≫ T).app _ z) ≅ objColour z :=
    (underlyingToColours C).mapIso (@asIso _ _ _ _ _ this)
  let X : Colours (isOperatorCategory_homotopyIndex C) := objColour x
  let Y : Colours (isOperatorCategory_homotopyIndex C) := objColour y
  let Z : Colours (isOperatorCategory_homotopyIndex C) := objColour z
  have p : (Z ⊗ X) ⊗ Y ≅ Z := tensorIso
    (whiskerLeftIso Z (eqToIso (congrArg objColour (InfinityCat.const_app_vertex x z)).symm) ≪≫ i)
    (eqToIso (congrArg objColour (InfinityCat.const_app_vertex y z)).symm) ≪≫ j ≪≫ k
  exact ⟨(λ_ (X ⊗ Y)).symm ≪≫ whiskerRightIso u.symm _ ≪≫ (α_ Z X Y).symm ≪≫ p ≪≫ u⟩

/-- Symmetric monoidal functors carry invertible objects to invertible objects. -/
theorem nonempty_tensor_iso_unit_app {f : C.total ⟶ D.total}
    (hf : IsSymmetricMonoidalFunctor C D f) {x y : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (e : objColour x ⊗ objColour y ≅ 𝟙_ (Colours (isOperatorCategory_homotopyIndex C))) :
    Nonempty (objColour ((underlyingFunctor hf).hom.app _ x) ⊗
        objColour ((underlyingFunctor hf).hom.app _ y) ≅
      𝟙_ (Colours (isOperatorCategory_homotopyIndex D))) := by
  let G := colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
    (ofSymMon hf)
  have a := fun z : (underlying C.proj : SSet.{u}) _⦋0⦌ =>
    (underlyingToColoursIso hf).app (Truncated.HomotopyCategory.mk z)
  exact ⟨((a x).symm ⊗ᵢ (a y).symm) ≪≫ Functor.Monoidal.μIso G _ _ ≪≫ G.mapIso e ≪≫
    (Functor.Monoidal.εIso G).symm⟩

/-- Invertibility is reflected by symmetric monoidal functors that are equivalences. -/
theorem nonempty_tensor_iso_unit_of_app {f : C.total ⟶ D.total}
    (hf : IsSymmetricMonoidalFunctor C D f)
    (he : InfinityCat.IsEquivalence (underlyingFunctor hf).hom)
    {x y : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (e : objColour ((underlyingFunctor hf).hom.app _ x) ⊗
        objColour ((underlyingFunctor hf).hom.app _ y) ≅
      𝟙_ (Colours (isOperatorCategory_homotopyIndex D))) :
    Nonempty (objColour x ⊗ objColour y ≅
      𝟙_ (Colours (isOperatorCategory_homotopyIndex C))) := by
  let G := colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
    (ofSymMon hf)
  let i := underlyingToColoursIso hf
  have : (HoCat.functor (underlyingFunctor hf)).IsEquivalence :=
    isEquivalence_hoFunctor_map he
  have : (underlyingToColours C ⋙ G).IsEquivalence := Functor.isEquivalence_of_iso i.symm
  have : G.IsEquivalence := Functor.isEquivalence_of_comp_left (underlyingToColours C) G
  have a := fun z : (underlying C.proj : SSet.{u}) _⦋0⦌ =>
    i.app (Truncated.HomotopyCategory.mk z)
  exact ⟨G.preimageIso ((Functor.Monoidal.μIso G _ _).symm ≪≫ (a x ⊗ᵢ a y) ≪≫ e ≪≫
    Functor.Monoidal.εIso G)⟩

end LanglandsSpectral.RankOne
