/-
The twist of a braided crossed extension by a normalised cocycle.
-/
import Canon.Lemmas.FurtherTheory.CrossedTwist.Structure
import Canon.TensorCat.Picard.CrossedExtension

/-!
# The twisted extension

A normalised cocycle is trivial at degree `1`, so the twist of an extension of `C` is again one
of `C`, with the same identification.

* `FurtherTheory.CrossedTwist.twistExtension`: the twisted extension.
-/

noncomputable section

namespace FurtherTheory.CrossedTwist

open CategoryTheory MonoidalCategory groupCohomology TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

section Crossed

variable {k : Type w} [Field k] {G : Type w'} [Group G] [DecidableEq G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (S : BraidedGCrossed k G C) {ω : G → G → G → kˣ}
  (hω : IsNormalizedMulCocycle₃ ω)

attribute [local instance] additive

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hω in
/-- The composition of two translations by `1` is unchanged. -/
theorem compositionIso_one_one (X : C) :
    (compositionIso S ω 1 1).hom.app X = (S.action.γ 1 1).hom.app X := by
  refine map_hom_ext S.grading (S.action.F 1 ⋙ S.action.F 1) fun l A f hA => ?_
  rw [(compositionIso S ω 1 1).hom.naturality f, (S.action.γ 1 1).hom.naturality f,
    compositionIso_hom_of_mem S 1 1 hA, compScalar_one_one hω, inv_one, Units.val_one, one_smul]

/-- The identification of the translation by `1` with the identity is unchanged. -/
theorem twistCrossed_unitIso (X : C) :
    (twistCrossed S hω).action.unitIso.hom.app X = S.action.unitIso.hom.app X := by
  refine (S.action.F 1).map_injective ?_
  have h₁ := (twistCrossed S hω).action.map_unitIso_hom_app X
  have h₂ := S.action.map_unitIso_hom_app X
  refine Eq.trans ?_ h₂.symm
  refine Eq.trans h₁ ?_
  exact congrArg (· ≫ _) (compositionIso_one_one S hω X)

/-- The braiding of an object of degree `1` is unchanged. -/
theorem twistCrossed_trivialBraiding (X : C) (hX : S.grading.component 1 X) (Y : C) :
    ((twistCrossed S hω).trivialBraiding X hX Y).hom = (S.trivialBraiding X hX Y).hom := by
  change (S.braiding 1 X hX Y).hom ≫ (twistCrossed S hω).action.unitIso.hom.app Y ▷ X =
    (S.braiding 1 X hX Y).hom ≫ S.action.unitIso.hom.app Y ▷ X
  exact congrArg (fun f => (S.braiding 1 X hX Y).hom ≫ f ▷ X) (twistCrossed_unitIso S hω Y)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hω in
/-- On degree `1` the composition of translations is unchanged. -/
theorem compositionIso_of_component_one (g h : G) {X : C} (hX : S.grading.component 1 X) :
    (compositionIso S ω g h).hom.app X = (S.action.γ g h).hom.app X := by
  rw [compositionIso_hom_of_mem S g h hX, compScalar_one hω, inv_one, Units.val_one, one_smul]

include hω in
/-- On degree `1` the tensor structure of a translation is unchanged. -/
theorem tensorIso_of_component_one (g : G) {X Y : C} (hX : S.grading.component 1 X)
    (hY : S.grading.component 1 Y) :
    (tensorIso S ω g X Y).hom = μ (S.action.F g) X Y := by
  rw [tensorIso_of_mem S g hX hY, tensorScalar_one_left hω, Units.val_one, one_smul]

end Crossed

variable {k : Type w} [Field k] {G : Type w'} [Group G] [DecidableEq G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  (E : BraidedGCrossedExtension.{w, w', v, u} k G C) {ω : G → G → G → kˣ}
  (hω : IsNormalizedMulCocycle₃ ω)

/-- The twisted braided crossed fusion category. -/
abbrev twistTotal : BraidedGCrossedFusion.{w, w', v, u} k G :=
  haveI := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.total.carrier)
  haveI := IsMultitensor.monoidalLinear (k := k) (C := E.total.carrier)
  { carrier := Twisted E.total.crossed hω
    isFusion := isFusion_twisted E.total.crossed hω
    crossed := twistCrossed E.total.crossed hω }

/-- The monoidal structure of the identification of `C` with the trivial component of the twist:
that of the given one. -/
@[instance_reducible]
def twistEmbMonoidal :
    (show C ⥤ ((twistTotal E hω).crossed.grading.component 1).FullSubcategory
      from E.emb).Monoidal :=
  haveI := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.total.carrier)
  haveI := IsMultitensor.monoidalLinear (k := k) (C := E.total.carrier)
  Functor.CoreMonoidal.toMonoidal (F := show C ⥤
      ((twistTotal E hω).crossed.grading.component 1).FullSubcategory from E.emb)
    { εIso := ObjectProperty.isoMk _
        ((E.total.crossed.grading.component 1).ι.mapIso (Functor.Monoidal.εIso E.emb))
      μIso := fun c c' => ObjectProperty.isoMk _
        ((E.total.crossed.grading.component 1).ι.mapIso (Functor.Monoidal.μIso E.emb c c'))
      μIso_hom_natural_left := fun f c => ObjectProperty.hom_ext _
        (congrArg InducedCategory.Hom.hom (Functor.LaxMonoidal.μ_natural_left E.emb f c) :)
      μIso_hom_natural_right := fun c f => ObjectProperty.hom_ext _
        (congrArg InducedCategory.Hom.hom (Functor.LaxMonoidal.μ_natural_right E.emb c f) :)
      associativity := fun a b c => ObjectProperty.hom_ext _ (by
        refine (congrArg InducedCategory.Hom.hom
          (Functor.LaxMonoidal.associativity E.emb a b c)).trans ?_
        change (α_ _ _ _).hom ≫ _ =
          (E.total.crossed.grading.twistAssociator ω _ _ _).hom ≫ _
        erw [Grading.twistAssociator_hom_of_mem E.total.crossed.grading ω (E.emb.obj a).property
          (E.emb.obj b).property (E.emb.obj c).property]
        rw [hω.1.map_one_one_one, Units.val_one, one_smul]
        rfl)
      left_unitality := fun a => ObjectProperty.hom_ext _ (by
        refine Eq.trans ?_ (congrArg InducedCategory.Hom.hom
          (Functor.LaxMonoidal.left_unitality E.emb a))
        change (E.total.crossed.grading.twistLeftUnitor ω _).hom = _
        erw [Grading.twistLeftUnitor_hom_of_mem E.total.crossed.grading ω (E.emb.obj a).property]
        rw [hω.1.map_one_one_one, inv_one, Units.val_one, one_smul]
        rfl)
      right_unitality := fun a => ObjectProperty.hom_ext _ (by
        refine Eq.trans ?_ (congrArg InducedCategory.Hom.hom
          (Functor.LaxMonoidal.right_unitality E.emb a))
        change (ρ_ _).hom ≫ E.total.crossed.grading.scale (fun g => (ω g 1 1 : k)) _ = _
        erw [Grading.scale_of_mem E.total.crossed.grading _ (E.emb.obj a).property]
        rw [hω.1.map_one_one_one, Units.val_one, one_smul]
        erw [Category.comp_id]
        rfl) }

/-- The **twist of an extension** by a normalised cocycle. -/
def twistExtension : BraidedGCrossedExtension.{w, w', v, u} k G C where
  total := twistTotal E hω
  isFaithful := E.isFaithful
  emb := E.emb
  monoidal := twistEmbMonoidal E hω
  isTensorFunctor := E.isTensorFunctor
  isEquivalence := E.isEquivalence
  map_braiding X Y := by
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.total.carrier)
    have := IsMultitensor.monoidalLinear (k := k) (C := E.total.carrier)
    refine ObjectProperty.hom_ext _ ?_
    refine (congrArg InducedCategory.Hom.hom (E.map_braiding X Y)).trans ?_
    exact congrArg (· ≫ _) (twistCrossed_trivialBraiding E.total.crossed hω _
      (E.emb.obj X).property _).symm

end FurtherTheory.CrossedTwist

end
