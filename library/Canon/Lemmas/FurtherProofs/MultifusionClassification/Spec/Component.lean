/-
The components of a symmetric multifusion category are categories of representations.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.SuperTannakian
import Canon.Lemmas.TensorCat.ComponentCenter
import Canon.Lemmas.TensorCat.ComponentFusion

/-!
# Components of symmetric multifusion categories

Let `U` be a simple direct summand of the unit of a symmetric multifusion category `E` over an
algebraically closed field of characteristic zero. The component of `U` is the category of
representations of a finite group, with the exchange of tensor factors signed by a central element.
The functor `X ↦ X ⊗ U` from `E` to it is braided, full and essentially surjective.

## Main results

* `FurtherProofs.MultifusionClassification.componentSymmetric`: the braiding of the component.
* `FurtherProofs.MultifusionClassification.toComponent`: the functor to the component.
* `FurtherProofs.MultifusionClassification.exists_functor_super`: the functor to the
  representations.
-/

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal

universe v u

namespace FurtherProofs.MultifusionClassification

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [SymmetricCategory E] {U : E}
  (R : Retract U (𝟙_ E))

/-- The braiding of a diagonal component. -/
@[instance_reducible]
def componentSymmetric :
    SymmetricCategory (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory where
  braiding X Y := ObjectProperty.isoMk _ (β_ X.obj Y.obj)
  braiding_naturality_right X _ _ f :=
    ObjectProperty.hom_ext _ (BraidedCategory.braiding_naturality_right X.obj f.hom)
  braiding_naturality_left f Z :=
    ObjectProperty.hom_ext _ (BraidedCategory.braiding_naturality_left f.hom Z.obj)
  hexagon_forward X Y Z :=
    ObjectProperty.hom_ext _ (BraidedCategory.hexagon_forward X.obj Y.obj Z.obj)
  hexagon_reverse X Y Z :=
    ObjectProperty.hom_ext _ (BraidedCategory.hexagon_reverse X.obj Y.obj Z.obj)
  symmetry X Y := ObjectProperty.hom_ext _ (SymmetricCategory.symmetry X.obj Y.obj)

open ComponentCenter in
omit [SymmetricCategory E] in
/-- A morphism is zero on a component if its composite with the idempotent of the component is. -/
theorem whiskerRight_eq_zero_iff [Preadditive E] {X Y : E} (f : X ⟶ Y) :
    f ▷ U = 0 ↔ act R X ≫ f = 0 := by
  have h1 : incl R X ≫ f ≫ proj R Y = f ▷ U := by rw [proj_naturality, incl_proj_assoc]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← proj_incl, Category.assoc, ← incl_naturality, h, Limits.zero_comp, Limits.comp_zero]
  · rw [← h1, ← incl_act, Category.assoc, reassoc_of% h, Limits.zero_comp, Limits.comp_zero]

/-- The projection to a diagonal component. -/
noncomputable abbrev toComponent :
    E ⥤ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
  DrinfeldCenter.ofBraided E ⋙ ComponentCenter.restrict R

open ComponentCenter in
/-- The projection to a diagonal component respects the braidings. -/
theorem braided_toComponent (X Y : E) :
    letI := componentSymmetric R
    μ (toComponent R) X Y ≫ (toComponent R).map (β_ X Y).hom =
      (β_ ((toComponent R).obj X) ((toComponent R).obj Y)).hom ≫ μ (toComponent R) Y X := by
  refine ObjectProperty.hom_ext _ ?_
  change (((incl R X ⊗ₘ incl R Y) ≫ proj R (X ⊗ Y)) ≫ 𝟙 (X ⊗ Y) ▷ U) ≫ (β_ X Y).hom ▷ U =
    (β_ (X ⊗ U) (Y ⊗ U)).hom ≫ ((incl R Y ⊗ₘ incl R X) ≫ proj R (Y ⊗ X)) ≫ 𝟙 (Y ⊗ X) ▷ U
  rw [id_whiskerRight, id_whiskerRight, Category.comp_id, Category.comp_id, Category.assoc,
    ← proj_naturality, ← BraidedCategory.braiding_naturality_assoc]

open ComponentCenter in
instance : (toComponent R).Full where
  map_surjective {X Y} f := by
    let g : X ⊗ U ⟶ Y ⊗ U := f.hom
    have : Mono (incl R Y) := ⟨fun a b h => by
      rw [← Category.comp_id a, ← Category.comp_id b, ← incl_proj, reassoc_of% h]⟩
    refine ⟨proj R X ≫ g ≫ incl R Y, ObjectProperty.hom_ext _ ?_⟩
    change (proj R X ≫ g ≫ incl R Y) ▷ U = g
    rw [← cancel_mono (incl R Y), incl_naturality, incl_proj_assoc]

instance : (toComponent R).EssSurj where
  mem_essImage Y := ⟨Y.obj, ⟨ρ_ Y⟩⟩

/-- **A component of a symmetric multifusion category** is the category of representations of a
finite group, with the exchange of tensor factors signed by a central element. -/
theorem exists_functor_super (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] [Preadditive E]
    [Linear k E] [IsMultifusion k E] [hU : Simple U] : ∃ (G : Type v) (_ : Group G) (_ : Finite G)
      (u : G) (_ : Fact (u ∈ Subgroup.center G)) (_ : Fact (u ^ 2 = 1))
      (Q : E ⥤ FDRep.Super k G u) (_ : Q.Braided), Q.Additive ∧ Q.Linear k ∧ Q.Full ∧
        Q.EssSurj ∧ ∀ {X Y : E} (f : X ⟶ Y), Q.map f = 0 ↔ ComponentCenter.act R X ≫ f = 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E)
  have := IsMultitensor.monoidalLinear (k := k) (C := E)
  have := isFusion_component k R hU
  let _ := componentSymmetric R
  let _ : (toComponent R).Braided := { braided := braided_toComponent R }
  obtain ⟨G, _, _, u, hu, hu2, e, _, hl, he⟩ := EmergentFermions.isSupergroupRep_of_symmetric k
    (E := (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
      fun X Y => SymmetricCategory.symmetry X Y
  have : Fact (u ∈ Subgroup.center G) := ⟨hu⟩
  have : Fact (u ^ 2 = 1) := ⟨hu2⟩
  let e' : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory ⥤ FDRep.Super k G u :=
    e.functor
  let _ : e'.Braided := { toMonoidal := ‹_›, braided := he }
  have : e.symm.functor.Additive := Functor.additive_of_preserves_binary_products _
  have h1 : e.functor.Additive := inferInstanceAs e.symm.inverse.Additive
  have : e'.Additive := h1
  have : e'.Linear k := hl
  have : e'.IsEquivalence := inferInstanceAs e.functor.IsEquivalence
  have : (toComponent R).Additive :=
    ⟨ObjectProperty.hom_ext _ (MonoidalPreadditive.add_whiskerRight _ _)⟩
  have : (toComponent R).Linear k :=
    ⟨fun f c => ObjectProperty.hom_ext _ (MonoidalLinear.smul_whiskerRight c f U)⟩
  refine ⟨G, inferInstance, inferInstance, u, inferInstance, inferInstance, toComponent R ⋙ e',
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fun f => ?_⟩
  rw [Functor.comp_map, e'.map_eq_zero_iff]
  exact ObjectProperty.hom_ext_iff.trans (whiskerRight_eq_zero_iff R f)

end FurtherProofs.MultifusionClassification
