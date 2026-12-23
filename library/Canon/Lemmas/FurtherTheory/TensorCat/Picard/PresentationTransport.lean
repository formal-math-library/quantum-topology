/-
Presentations of a categorical group of bimodule categories along a monoidal equivalence.
-/
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.TensorCat.InducedPostcomp
import Canon.Lemmas.TensorCat.Picard.EquivalenceProduct
import Canon.Lemmas.TensorCat.Picard.Nerve.Classes

/-!
# Presentations along monoidal equivalences

A monoidal category that is monoidally equivalent to a presented categorical group of bimodule
categories is presented too: the products are carried along the tensor structure of the
equivalence.

* `FurtherTheory.PresentationTransport.transport`: the presentation.
-/

noncomputable section

namespace FurtherTheory.PresentationTransport

open TensorCat TensorCat.FinBimodCat CategoryTheory MonoidalCategory Functor.LaxMonoidal

open Functor.OplaxMonoidal (δ η)

universe w t v₁ u₁ v₂ u₂

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {S : BimodClass.{w, w, w + 1, t} k C} {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {pres : S.GroupPresentation P}

section Induced

variable {X X' X'' Y Y' Y'' Z Z' Z'' : P}
  {c : Composite (S.toBimod (pres.obj X)) (S.toBimod (pres.obj Y)) (S.toBimod (pres.obj Z))}
  {c' : Composite (S.toBimod (pres.obj X')) (S.toBimod (pres.obj Y')) (S.toBimod (pres.obj Z'))}
  {c'' : Composite (S.toBimod (pres.obj X'')) (S.toBimod (pres.obj Y''))
    (S.toBimod (pres.obj Z''))}
  {f : X ⟶ X'} {g : Y ⟶ Y'} {h h' : Z ⟶ Z'} {f' : X' ⟶ X''} {g' : Y' ⟶ Y''} {j : Z' ⟶ Z''}

/-- Named functors that are induced compose. -/
theorem comp (hh : c.IsInduced c' (pres.map f) (pres.map g) (pres.map h))
    (hj : c'.IsInduced c'' (pres.map f') (pres.map g') (pres.map j)) :
    c.IsInduced c'' (pres.map (f ≫ f')) (pres.map (g ≫ g')) (pres.map (h ≫ j)) := by
  obtain ⟨e₁⟩ := pres.map_comp f f'
  obtain ⟨e₂⟩ := pres.map_comp g g'
  obtain ⟨e₃⟩ := pres.map_comp h j
  exact IsInducedFunctor.of_iso e₃.symm (IsInducedFunctor.congr c''.isBimoduleBalanced e₁.symm
    e₂.symm (IsInducedFunctor.comp hh hj))

/-- The name of an induced functor is unique. -/
theorem unique (hh : c.IsInduced c' (pres.map f) (pres.map g) (pres.map h))
    (hh' : c.IsInduced c' (pres.map f) (pres.map g) (pres.map h')) : h = h' :=
  pres.map_injective (hh.iso_of_iso hh' (Iso.refl _) (Iso.refl _))

/-- An induced functor between products has a name. -/
theorem exists_induced (hc : S.IsComposite c) (hc' : S.IsComposite c') (f : X ⟶ X') (g : Y ⟶ Y') :
    ∃ h : Z ⟶ Z', c.IsInduced c' (pres.map f) (pres.map g) (pres.map h) := by
  obtain ⟨H, hH, hE⟩ := c.exists_isInduced_isEquivalence c' (pres.map f) (pres.map g)
    (pres.map_isEquiv f).2 (pres.map_isEquiv g).2
  obtain ⟨h, ⟨e⟩⟩ := pres.map_surjective H
    ⟨S.isHom_of_isInduced hc hc' (pres.map_isEquiv f).1 (pres.map_isEquiv g).1 hH, hE⟩
  exact ⟨h, IsInducedFunctor.of_iso e.symm hH⟩

end Induced

variable {P' : Type u₂} [Category.{v₂} P'] [MonoidalCategory P'] (F : P' ⥤ P) [F.Monoidal]

variable (pres) in
/-- The product of two objects, carried along the tensor structure. -/
def product (X Y : P') : Composite (S.toBimod (pres.obj (F.obj X)))
    (S.toBimod (pres.obj (F.obj Y))) (S.toBimod (pres.obj (F.obj (X ⊗ Y)))) :=
  (pres.tensor (F.obj X) (F.obj Y)).postcomp (pres.map (μ F X Y)) (pres.map_isEquiv _).2

theorem isComposite_product (X Y : P') : S.IsComposite (product pres F X Y) :=
  S.isComposite_postcomp (pres.map_isEquiv (μ F X Y)).1 (pres.tensor_isComposite _ _)

/-- The tensor structure induces it. -/
theorem isInduced_product (X Y : P') : (pres.tensor (F.obj X) (F.obj Y)).IsInduced
    (product pres F X Y) (pres.map (𝟙 _)) (pres.map (𝟙 _)) (pres.map (μ F X Y)) := by
  obtain ⟨e₁⟩ := pres.map_id (F.obj X)
  obtain ⟨e₂⟩ := pres.map_id (F.obj Y)
  exact IsInducedFunctor.congr (product pres F X Y).isBimoduleBalanced e₁.symm e₂.symm
    ((pres.tensor (F.obj X) (F.obj Y)).isInduced_postcomp _ _)

/-- Its inverse is induced as well. -/
theorem isInduced_δ (X Y : P') : (product pres F X Y).IsInduced (pres.tensor (F.obj X) (F.obj Y))
    (pres.map (𝟙 _)) (pres.map (𝟙 _)) (pres.map (δ F X Y)) := by
  obtain ⟨h, hh⟩ := exists_induced (isComposite_product (pres := pres) F X Y)
    (pres.tensor_isComposite _ _) (𝟙 (F.obj X)) (𝟙 (F.obj Y))
  have e := comp (isInduced_product F X Y) hh
  have e' := pres.map_tensor (𝟙 (F.obj X)) (𝟙 (F.obj Y))
  rw [Category.id_comp, Category.id_comp] at e
  rw [id_tensorHom_id] at e'
  rwa [← (cancel_epi (μ F X Y)).1 ((unique e e').trans (Functor.Monoidal.μ_δ F X Y).symm)]

/-- The tensor product of morphisms is induced. -/
theorem isInduced_tensorHom {X X' Y Y' : P'} (f : X ⟶ X') (g : Y ⟶ Y') :
    (product pres F X Y).IsInduced (product pres F X' Y') (pres.map (F.map f)) (pres.map (F.map g))
      (pres.map (F.map (f ⊗ₘ g))) := by
  have e := comp (isInduced_δ F X Y)
    (comp (pres.map_tensor (F.map f) (F.map g)) (isInduced_product F X' Y'))
  rwa [Category.comp_id, Category.comp_id, Category.id_comp, Category.id_comp, μ_natural,
    Functor.Monoidal.δ_μ_assoc] at e

/-- The associator is the associativity equivalence. -/
theorem isAssociator_map (X Y Z : P') :
    Composite.IsAssociator (product pres F X Y) (product pres F (X ⊗ Y) Z) (product pres F Y Z)
      (product pres F X (Y ⊗ Z)) (pres.map (F.map (α_ X Y Z).hom)) := by
  obtain ⟨a, a', ha, ⟨η⟩, ⟨ε⟩⟩ := Composite.exists_isAssociator (product pres F X Y)
    (product pres F (X ⊗ Y) Z) (product pres F Y Z) (product pres F X (Y ⊗ Z))
  have hE : a.toFunctor.IsEquivalence :=
    Functor.IsEquivalence.mk' a'.toFunctor (toFunctorIso η).symm (toFunctorIso ε)
  obtain ⟨b, ⟨e⟩⟩ := pres.map_surjective a
    ⟨S.isHom_of_isAssociator (isComposite_product F _ _) (isComposite_product F _ _)
      (isComposite_product F _ _) (isComposite_product F _ _) ha, hE⟩
  have hx := comp (pres.map_tensor (μ F X Y) (𝟙 (F.obj Z))) (isInduced_product F (X ⊗ Y) Z)
  have hy := comp (pres.map_tensor (𝟙 (F.obj X)) (μ F Y Z)) (isInduced_product F X (Y ⊗ Z))
  rw [Category.comp_id, Category.comp_id] at hx hy
  obtain ⟨i⟩ := Composite.IsAssociator.nonempty_iso_comp
    (pres.map_associator (F.obj X) (F.obj Y) (F.obj Z)) ha (isInduced_product F X Y) hx
    (isInduced_product F Y Z) hy
  obtain ⟨i₁⟩ := pres.map_comp ((μ F X Y ⊗ₘ 𝟙 (F.obj Z)) ≫ μ F (X ⊗ Y) Z) b
  obtain ⟨i₂⟩ := pres.map_comp (α_ _ _ _).hom ((𝟙 (F.obj X) ⊗ₘ μ F Y Z) ≫ μ F X (Y ⊗ Z))
  have h := pres.map_injective ⟨i₁ ≪≫ Bicategory.whiskerLeftIso _ e ≪≫ i ≪≫ i₂.symm⟩
  rw [tensorHom_id, id_tensorHom, ← associativity, ← Category.assoc] at h
  rw [← (cancel_epi _).1 h]
  exact IsAssociator.of_iso e.symm ha

/-- The unit law is the multiplication of `C`. -/
theorem exists_unitor :
    ∃ U : S.toBimod (pres.obj (F.obj (𝟙_ P'))) ⟶ regular C, U.toFunctor.IsEquivalence ∧
      (product pres F (𝟙_ P') (𝟙_ P')).IsInduced (Composite.leftUnit (regular C)) U U
        (pres.map (F.map (λ_ (𝟙_ P')).hom) ≫ U) := by
  obtain ⟨U, hU, h⟩ := pres.exists_unitor
  refine ⟨pres.map (η F) ≫ U,
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ U.toFunctor (pres.map_isEquiv (η F)).2 hU, ?_⟩
  have e := comp (isInduced_δ F (𝟙_ P') (𝟙_ P')) (pres.map_tensor (η F) (η F))
  rw [Category.id_comp] at e
  have hl : (δ F (𝟙_ P') (𝟙_ P') ≫ (η F ⊗ₘ η F)) ≫ (λ_ (𝟙_ P)).hom =
      F.map (λ_ (𝟙_ P')).hom ≫ η F := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc, leftUnitor_naturality,
      ← Functor.OplaxMonoidal.left_unitality_hom, Category.assoc, Category.assoc]
  obtain ⟨i₁⟩ := pres.map_comp (δ F (𝟙_ P') (𝟙_ P') ≫ (η F ⊗ₘ η F)) (λ_ (𝟙_ P)).hom
  obtain ⟨i₂⟩ := pres.map_comp (F.map (λ_ (𝟙_ P')).hom) (η F)
  have i : pres.map (δ F (𝟙_ P') (𝟙_ P') ≫ (η F ⊗ₘ η F)) ≫ pres.map (λ_ (𝟙_ P)).hom ≫ U ≅
      pres.map (F.map (λ_ (𝟙_ P')).hom) ≫ pres.map (η F) ≫ U :=
    (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (i₁.symm ≪≫ eqToIso (congrArg pres.map hl) ≪≫ i₂) U ≪≫
        Bicategory.associator _ _ _
  exact IsInducedFunctor.of_iso i (IsInducedFunctor.comp e h)

variable (pres) in
/-- **A presentation along a monoidal equivalence.** -/
def transport [F.IsEquivalence] : S.GroupPresentation P' where
  isCategoricalGroup := by
    have := pres.isCategoricalGroup
    have := pres.isCategoricalGroup.toIsGroupoid
    refine { all_isIso := fun f => isIso_of_reflects_iso f F, isUnit_skeleton := fun x => ?_ }
    obtain ⟨X, rfl⟩ : ∃ X, toSkeleton X = x := _root_.Quotient.exists_rep x
    obtain ⟨Y, ⟨e⟩, ⟨e'⟩⟩ := (isUnit_toSkeleton_iff (F.obj X)).1
      (IsCategoricalGroup.isUnit_skeleton _)
    let i := F.objObjPreimageIso Y
    exact (isUnit_toSkeleton_iff X).2 ⟨F.objPreimage Y,
      ⟨F.preimageIso ((Functor.Monoidal.μIso F _ _).symm ≪≫ whiskerLeftIso _ i ≪≫ e ≪≫
        Functor.Monoidal.εIso F)⟩,
      ⟨F.preimageIso ((Functor.Monoidal.μIso F _ _).symm ≪≫ whiskerRightIso i _ ≪≫ e' ≪≫
        Functor.Monoidal.εIso F)⟩⟩
  obj X := pres.obj (F.obj X)
  map f := pres.map (F.map f)
  map_isEquiv f := pres.map_isEquiv (F.map f)
  map_id X := F.map_id X ▸ pres.map_id (F.obj X)
  map_comp f g := F.map_comp f g ▸ pres.map_comp (F.map f) (F.map g)
  map_injective h := F.map_injective (pres.map_injective h)
  map_surjective G hG := by
    obtain ⟨f, h⟩ := pres.map_surjective G hG
    exact ⟨F.preimage f, (F.map_preimage f).symm ▸ h⟩
  exists_obj M := by
    obtain ⟨X, G, hG⟩ := pres.exists_obj M
    exact ⟨F.objPreimage X, _, (pres.map_isEquiv (F.objObjPreimageIso X).hom).comp hG⟩
  exists_unit := by
    obtain ⟨G, hG⟩ := pres.exists_unit
    exact ⟨_, (pres.map_isEquiv (η F)).comp hG⟩
  tensor := product pres F
  tensor_isComposite := isComposite_product F
  map_tensor := isInduced_tensorHom F
  map_associator := isAssociator_map F
  exists_unitor := exists_unitor F

end FurtherTheory.PresentationTransport

end
