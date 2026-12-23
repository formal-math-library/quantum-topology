/-
Labelled copies of the unit as graded objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.DeloopingComparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Graded
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Linear

/-!
# The delooping over a monoid as labelled units

Let `Φ` be a braided equivalence from a braided category `E`, whose objects are steps between the
elements of a monoid `K`, to the endomorphisms of the unit of a linear monoidal bicategory. The
delooping of `E` over `K` consists of the copies of the unit labelled in `K` among the graded
objects. They have the same tensor product, and every graded object is covered by them.

* `FurtherProofs.EmergentFermions.labelling`: the pseudofunctor.
* `FurtherProofs.EmergentFermions.isLinear_labelling`: it is linear when `Φ` is.
* `FurtherProofs.EmergentFermions.labellingComparison`: its comparison of tensor products.
* `FurtherProofs.EmergentFermions.isEquivalence_labelling_mapFunctor`: it is an equivalence on the
  categories of 1-morphisms.
* `FurtherProofs.EmergentFermions.exists_cover_labelling`: its values cover.
-/

universe w₀ w w₁ v u v' u'

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Map

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] {E' : Type u'} [Category.{v'} E']
  [MonoidalCategory E'] {K : Type w} [Monoid K]

open MonoidalCategory in
/-- The images of steps under a monoidal functor. -/
def StepRelation.map (R : StepRelation E K) (Φ : E ⥤ E') [Φ.Monoidal] : StepRelation E' K where
  IsStep k l Y := ∃ X, R.IsStep k l X ∧ Nonempty (Φ.obj X ≅ Y)
  unit k := ⟨𝟙_ E, R.unit k, ⟨(Functor.Monoidal.εIso Φ).symm⟩⟩
  comp := by
    rintro k l m Y Y' ⟨X, hX, ⟨e⟩⟩ ⟨X', hX', ⟨e'⟩⟩
    exact ⟨X ⊗ X', R.comp hX hX', ⟨(Functor.Monoidal.μIso Φ X X').symm ≪≫ (e ⊗ᵢ e')⟩⟩
  tensor := by
    rintro k k' l l' Y Y' ⟨X, hX, ⟨e⟩⟩ ⟨X', hX', ⟨e'⟩⟩
    exact ⟨X ⊗ X', R.tensor hX hX', ⟨(Functor.Monoidal.μIso Φ X X').symm ≪≫ (e ⊗ᵢ e')⟩⟩

end Map

variable {M : Type u} [Bicategory.{w₁, v} M] {MC : MonoidalBicategory M}
  [∀ a b : M, Preadditive (a ⟶ b)] {K : Type w} [Monoid K]
  {k : Type w₀} [Field k] [∀ a b : M, Linear k (a ⟶ b)] (hC : MC.IsLinear k)
  {E : Type u'} [Category.{v'} E] [MonoidalCategory E] (R : StepRelation E K)
  (Φ : E ⥤ EndMonoidal MC.tensorUnit.unit) [Φ.Monoidal] [(R.map Φ).IsAdditive]

/-- The unit with a label. -/
def labelled (l : K) : (graded (R.map Φ) hC).Obj := ⟨MC.tensorUnit.unit, GradedMark.unit _ l⟩

/-- The delooping as labelled copies of the unit. -/
def labelling : StepDelooping R ⥤ᵖ (graded (R.map Φ) hC).Obj where
  obj x := labelled hC R Φ x.elt
  map f := ⟨Φ.obj f.obj, fun _ _ => GradedMark.isStep_of_homMk_eq (p := Φ.obj f.obj)
    ⟨f.obj, f.isStep, ⟨Iso.refl _⟩⟩ (Ho.homMk_congr (λ_ _ ≪≫ ρ_ _))⟩
  map₂ η := ⟨Φ.map η⟩
  map₂_id f := Restriction.Cell.ext (Φ.map_id f.obj)
  map₂_comp η θ := Restriction.Cell.ext (Φ.map_comp η θ)
  mapId _ := Restriction.iso (Functor.Monoidal.εIso Φ).symm
  mapComp f g := Restriction.iso (Functor.Monoidal.μIso Φ f.obj g.obj).symm
  map₂_whisker_left f _ _ η := Restriction.Cell.ext (Functor.Monoidal.map_whiskerLeft Φ f.obj η)
  map₂_whisker_right η h := Restriction.Cell.ext (Functor.Monoidal.map_whiskerRight Φ η h.obj)
  map₂_associator f g h :=
    Restriction.Cell.ext (Functor.Monoidal.map_associator Φ f.obj g.obj h.obj)
  map₂_left_unitor f := Restriction.Cell.ext (Functor.Monoidal.map_leftUnitor Φ f.obj)
  map₂_right_unitor f := Restriction.Cell.ext (Functor.Monoidal.map_rightUnitor Φ f.obj)

/-- Labelled units have the 1-morphisms of the delooping. -/
theorem isEquivalence_labelling_mapFunctor [Φ.IsEquivalence] (x y : StepDelooping R) :
    ((labelling hC R Φ).mapFunctor x y).IsEquivalence where
  faithful := ⟨fun h => Φ.map_injective (congrArg Restriction.Cell.val h)⟩
  full := ⟨fun η => ⟨Φ.preimage (Restriction.Cell.val η),
    Restriction.Cell.ext (Φ.map_preimage (Restriction.Cell.val η))⟩⟩
  essSurj := ⟨fun f => by
    obtain ⟨X, hX, ⟨e⟩⟩ := Restriction.Hom.mem f () ()
    exact ⟨⟨X, hX⟩, ⟨Restriction.iso (e ≪≫ λ_ _ ≪≫ ρ_ _)⟩⟩⟩

/-- The labelling of a linear functor is linear. -/
theorem isLinear_labelling [Preadditive E] [Linear k E] [Φ.Additive] [Φ.Linear k] :
    (labelling hC R Φ).IsLinear k where
  additive _ _ := ⟨Restriction.Cell.ext Φ.map_add⟩
  linear _ _ := ⟨fun η r => Restriction.Cell.ext (Φ.map_smul r η)⟩

variable {R Φ} in
/-- A point with a label, as a 1-morphism of graded objects. -/
def gradedPoint (X : (graded (R.map Φ) hC).Obj) (i : X.mark.index) :
    (labelling hC R Φ).obj ⟨X.mark.label i⟩ ⟶ X :=
  ⟨X.mark.point i, fun _ j => GradedMark.isStep_of_homMk_eq (X.mark.isStep i j)
    (Ho.homMk_congr (λ_ _))⟩

variable {R Φ} in
/-- A 1-morphism back to a label, as one of graded objects. -/
def gradedBack (X : (graded (R.map Φ) hC).Obj) (i : X.mark.index) :
    X ⟶ (labelling hC R Φ).obj ⟨X.mark.label i⟩ :=
  ⟨X.mark.back i, fun j _ => GradedMark.isStep_of_homMk_eq (X.mark.isStep j i)
    (Ho.homMk_congr (whiskerLeftIso _ (ρ_ _)))⟩

/-- Labelled units cover. -/
theorem exists_cover_labelling (X : (graded (R.map Φ) hC).Obj) :
    ∃ c : ObjectCover (labelling hC R Φ).obj X, ∑ i, c.part i = 𝟙 (𝟙 X) := by
  obtain ⟨adj, σ, hσ⟩ := X.mark.exists_adjunctions
  let c : ObjectCover (labelling hC R Φ).obj X :=
    { index := X.mark.index
      fintype := X.mark.fintype
      obj := fun i => ⟨X.mark.label i⟩
      point := gradedPoint hC X
      back := gradedBack hC X
      sec := fun i => ⟨σ i⟩
      ret := fun i => ⟨(adj i).counit⟩ }
  let φ : (𝟙 X ⟶ 𝟙 X) →+ (𝟙 X.obj ⟶ 𝟙 X.obj) :=
    { toFun := Restriction.Cell.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact ⟨c, Restriction.Cell.ext ((map_sum φ _ _).trans hσ)⟩

/-- The multiplication of labelled units preserves the labels. -/
theorem rApp_mem (l l' : K) : (graded (R.map Φ) hC).Mem
    ((graded (R.map Φ) hC).tensorMark (GradedMark.unit _ l) (GradedMark.unit _ l'))
    (GradedMark.unit _ (l * l')) (MC.tensorUnit.rApp MC.tensorUnit.unit) := fun _ _ => by
  let := Ho.monoidalCategory MC
  exact GradedMark.isStep_of_homMk_eq ((R.map Φ).unit _) ((right_word (C := Ho M)
    (Ho.homMk (𝟙 MC.tensorUnit.unit)) (Ho.homMk (𝟙 MC.tensorUnit.unit))).trans (Category.id_comp _))

/-- The inverse of the multiplication of labelled units preserves the labels. -/
theorem rInvApp_mem (l l' : K) : (graded (R.map Φ) hC).Mem (GradedMark.unit _ (l * l'))
    ((graded (R.map Φ) hC).tensorMark (GradedMark.unit _ l) (GradedMark.unit _ l'))
    (MC.tensorUnit.rInvApp MC.tensorUnit.unit) := fun _ _ => by
  let := Ho.monoidalCategory MC
  exact GradedMark.isStep_of_homMk_eq ((R.map Φ).unit _) ((rightInv_word (C := Ho M)
    (Ho.homMk (𝟙 MC.tensorUnit.unit)) (Ho.homMk (𝟙 MC.tensorUnit.unit))).trans (Category.id_comp _))

variable [BraidedCategory E]
  (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
  (hβ : ∀ X Y : E, Functor.LaxMonoidal.μ Φ X Y ≫ Φ.map (BraidedCategory.braiding X Y).hom =
    (MC.tensorUnit.endSwap θ (Φ.obj X) (Φ.obj Y)).hom ≫ Functor.LaxMonoidal.μ Φ Y X)

/-- The tensor product of labelled units is the unit with the product of the labels. -/
def labellingComparison :
    ((labelling hC R Φ).prod (labelling hC R Φ)).comp (graded (R.map Φ) hC).monoidal.tensor ⟶
      (StepDelooping.tensor R).comp (labelling hC R Φ) where
  app x := (⟨MC.tensorUnit.rApp MC.tensorUnit.unit, rApp_mem hC R Φ _ _⟩ :
    Restriction.Hom ((graded (R.map Φ) hC).tensor.obj
      (labelled hC R Φ x.1.elt, labelled hC R Φ x.2.elt)) (labelled hC R Φ (x.1.elt * x.2.elt)))
  naturality f := Restriction.iso (pointCell MC.tensorUnit θ Φ f.1.obj f.2.obj)
  naturality_naturality η := Restriction.Cell.ext (pointCell_naturality MC.tensorUnit θ Φ η.1 η.2)
  naturality_id _ := Restriction.Cell.ext (pointCell_id MC.tensorUnit θ Φ)
  naturality_comp f g := Restriction.Cell.ext
    (pointCell_comp MC.tensorUnit θ Φ hβ f.1.obj g.1.obj f.2.obj g.2.obj)

/-- The comparison is an equivalence. -/
theorem isEquivalence_labellingComparison :
    Bicategory.IsEquivalence (labellingComparison hC R Φ θ hβ) :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun x =>
    ⟨(⟨MC.tensorUnit.rInvApp MC.tensorUnit.unit, rInvApp_mem hC R Φ _ _⟩ :
      Restriction.Hom (labelled hC R Φ (x.1.elt * x.2.elt)) ((graded (R.map Φ) hC).tensor.obj
        (labelled hC R Φ x.1.elt, labelled hC R Φ x.2.elt))),
      ⟨Restriction.iso (MC.tensorUnit.rUnitIso MC.tensorUnit.unit).symm⟩,
      ⟨Restriction.iso (MC.tensorUnit.rCounitIso MC.tensorUnit.unit)⟩⟩

end FurtherProofs.EmergentFermions
