import Canon.Lemmas.HigherFusion.GappedBoundary.CocentreModuleStandard
import Canon.Lemmas.HigherFusion.GappedBoundary.PivotalCocentre

/-!
# The cocentre of a pivotal category with the double dual on the object

The objects of the cocentre are objects `x` with isomorphisms `x ⊗ U ≅ Uᘁᘁ ⊗ x`.  Freed and Teleman
write them as isomorphisms `x ⊗ U ≅ U ⊗ xᘁᘁ`.  In a pivotal category, where these can be composed,
both forms give the same module category over the Drinfeld centre.

## Main definitions

* `HigherFusion.CocentrePair C`: the objects `x` with isomorphisms `x ⊗ U ≅ U ⊗ xᘁᘁ`.

## Main results

* `HigherFusion.isCocentreModule_iff_exists_cocentrePair`
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat PivotalCategoryB

noncomputable section

namespace HigherFusion

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- An object `x` of a pivotal category with isomorphisms `x ⊗ U ≅ U ⊗ xᘁᘁ`, natural in `U`.  The
one at `U ⊗ V` is the composite of those at `U` and at `V`, between which `xᘁᘁ` is taken back to
`x`. -/
structure CocentrePair where
  /-- The object. -/
  obj : C
  /-- The isomorphisms. -/
  braiding (U : C) : obj ⊗ U ≅ U ⊗ ((objᘁ : C)ᘁ : C)
  braiding_naturality {U V : C} (f : U ⟶ V) :
    obj ◁ f ≫ (braiding V).hom = (braiding U).hom ≫ f ▷ ((objᘁ : C)ᘁ : C)
  braiding_tensor (U V : C) : (braiding (U ⊗ V)).hom =
    (α_ obj U V).inv ≫ (braiding U).hom ▷ V ≫ (α_ U ((objᘁ : C)ᘁ : C) V).hom ≫
      U ◁ ((pivotalIso obj).inv ▷ V ≫ (braiding V).hom) ≫ (α_ U V ((objᘁ : C)ᘁ : C)).inv

namespace CocentrePair

variable {C}

/-- The morphisms of `C` that commute with the isomorphisms. -/
instance : Category (CocentrePair C) where
  Hom X Y := {f : X.obj ⟶ Y.obj // ∀ U : C,
    f ▷ U ≫ (Y.braiding U).hom = (X.braiding U).hom ≫ U ◁ (fᘁ)ᘁ}
  id X := ⟨𝟙 X.obj, fun U => by simp⟩
  comp f g := ⟨f.1 ≫ g.1, fun U => by
    rw [comp_whiskerRight, Category.assoc, g.2, ← Category.assoc, f.2]
    simp [comp_rightAdjointMate]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The object of the centre: the isomorphisms are followed by that of the double dual with the
object. -/
def toCentreObj (X : CocentrePair C) : DrinfeldCenter C :=
  DrinfeldCenter.mk X.obj
    { β U := X.braiding U ≪≫ whiskerLeftIso U (pivotalIso X.obj).symm
      monoidal U V := by
        simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
        rw [X.braiding_tensor]
        simp
      naturality f := by
        simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
        rw [← Category.assoc, X.braiding_naturality, Category.assoc, whisker_exchange] }

/-- A morphism commutes with two isomorphisms exactly when it does after the double duals have been
taken back. -/
theorem comm_iff {x y U : C} (a : x ⊗ U ⟶ U ⊗ ((xᘁ : C)ᘁ : C)) (b : y ⊗ U ⟶ U ⊗ ((yᘁ : C)ᘁ : C))
    (f : x ⟶ y) : f ▷ U ≫ b = a ≫ U ◁ (fᘁ)ᘁ ↔
      f ▷ U ≫ b ≫ U ◁ (pivotalIso y).inv = (a ≫ U ◁ (pivotalIso x).inv) ≫ U ◁ f := by
  have h : (pivotalIso x).inv ≫ f = (fᘁ)ᘁ ≫ (pivotalIso y).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← pivotalIso_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h, MonoidalCategory.whiskerLeft_comp,
    ← Category.assoc, ← Category.assoc, cancel_mono]

/-- An object of the centre with its half-braiding followed by the isomorphism of the object with
its double dual. -/
def ofCentreObj (Z : DrinfeldCenter C) : CocentrePair C where
  obj := (DrinfeldCenter.forget C).obj Z
  braiding U := DrinfeldCenter.halfBraiding Z U ≪≫ whiskerLeftIso U (pivotalIso _)
  braiding_naturality f := by
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
    rw [← Category.assoc, DrinfeldCenter.halfBraiding_naturality, Category.assoc, whisker_exchange]
  braiding_tensor U V := by
    simp only [Iso.trans_hom, whiskerLeftIso_hom]
    rw [DrinfeldCenter.halfBraiding_tensor]
    simp

variable (C) in
/-- The functor to the centre. -/
def toCentre : CocentrePair C ⥤ DrinfeldCenter C where
  obj := toCentreObj
  map f := DrinfeldCenter.homMk f.1 fun U => (comm_iff _ _ f.1).1 (f.2 U)

/-- Morphisms of the centre between these objects are morphisms of pairs. -/
def fullyFaithfulToCentre : (toCentre C).FullyFaithful where
  preimage {X Y} f := ⟨(DrinfeldCenter.forget C).map f, fun U =>
    (comm_iff (X.braiding U).hom (Y.braiding U).hom _).2 (DrinfeldCenter.halfBraiding_comm f U)⟩

/-- The half-braiding of the pair of an object of the centre is that of the object. -/
theorem halfBraiding_toCentre_ofCentreObj (Z : DrinfeldCenter C) (U : C) :
    (DrinfeldCenter.halfBraiding ((toCentre C).obj (ofCentreObj Z)) U).hom =
      (DrinfeldCenter.halfBraiding Z U).hom := by
  change ((DrinfeldCenter.halfBraiding Z U).hom ≫ U ◁ (pivotalIso _).hom) ≫
    U ◁ (pivotalIso _).inv = _
  simp

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The identity commutes with equal morphisms. -/
theorem id_comm {x U : C} {a b : x ⊗ U ⟶ U ⊗ x} (h : a = b) : 𝟙 x ▷ U ≫ b = a ≫ U ◁ 𝟙 x := by
  simp [h]

/-- Every object of the centre comes from a pair. -/
def toCentreOfCentreObj (Z : DrinfeldCenter C) : (toCentre C).obj (ofCentreObj Z) ≅ Z where
  hom := DrinfeldCenter.homMk (𝟙 ((DrinfeldCenter.forget C).obj Z)) fun U =>
    id_comm (halfBraiding_toCentre_ofCentreObj Z U)
  inv := DrinfeldCenter.homMk (𝟙 ((DrinfeldCenter.forget C).obj Z)) fun U =>
    id_comm (halfBraiding_toCentre_ofCentreObj Z U).symm
  hom_inv_id := DrinfeldCenter.hom_ext (Category.comp_id _)
  inv_hom_id := DrinfeldCenter.hom_ext (Category.comp_id _)

/-- The pairs are equivalent to the centre. -/
theorem isEquivalence_toCentre : (toCentre C).IsEquivalence where
  faithful := fullyFaithfulToCentre.faithful
  full := fullyFaithfulToCentre.full
  essSurj := ⟨fun Z => ⟨ofCentreObj Z, ⟨toCentreOfCentreObj Z⟩⟩⟩

end CocentrePair

section Centre

variable {C}

/-- In a pivotal category the centre acts on the objects with a twisted half-braiding by its own
tensor product. -/
def pivotalCocentreLinear : letI := FieldTheoryResults.TVRT.centreAction C
    LeftLinearOver (𝟭 (DrinfeldCenter C)) (pivotalCocentre C) :=
  letI := FieldTheoryResults.TVRT.centreAction C
  { iso b a := FieldTheoryResults.TVRT.cocentreIsoMk (Iso.refl _) fun U => by
      change 𝟙 _ ▷ U ≫ (α_ _ _ _).hom ≫ (DrinfeldCenter.forget C).obj b ◁
          ((DrinfeldCenter.halfBraiding a U).hom ≫
            (pivotalIso U).hom ▷ (DrinfeldCenter.forget C).obj a) ≫
          (α_ _ _ _).inv ≫ (DrinfeldCenter.halfBraiding b _).hom ▷ _ ≫ (α_ _ _ _).hom =
        ((DrinfeldCenter.halfBraiding (b ⊗ a) U).hom ≫ (pivotalIso U).hom ▷
          ((DrinfeldCenter.forget C).obj b ⊗ (DrinfeldCenter.forget C).obj a)) ≫ _ ◁ 𝟙 _
      rw [DrinfeldCenter.halfBraiding_tensorObj, whiskerRight_tensor,
        MonoidalCategory.whiskerLeft_comp,
        Category.assoc ((DrinfeldCenter.forget C).obj b ◁ _),
        associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        DrinfeldCenter.halfBraiding_naturality]
      simp
    naturality_left f a := FieldTheoryResults.TVRT.cocentre_hom_ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    naturality_right b _ _ g := FieldTheoryResults.TVRT.cocentre_hom_ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    associativity b b' a := FieldTheoryResults.TVRT.cocentre_hom_ext (by
      change 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (α_ _ _ _).hom = (α_ _ _ _).hom ≫ 𝟙 _ ≫ _ ◁ 𝟙 _
      simp)
    unitality a := FieldTheoryResults.TVRT.cocentre_hom_ext (by
      change 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (λ_ _).hom = (λ_ _).hom
      simp) }

end Centre

section Module

variable {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] {A : Type 1} [Category.{0} A] [Preadditive A] [Linear ℂ A]
  {m : MonoidalLeftAction B A} {Φ : FinTensorCat.{0, 0, 1} ℂ} [RightRigidCategory Φ.carrier]
  [PivotalCategoryB Φ.carrier]

attribute [local instance] FieldTheoryResults.TVRT.cocentrePreadditive FieldTheoryResults.TVRT.cocentreLinear
  FieldTheoryResults.TVRT.centreAction

/-- Over a pivotal category the cocentre is the centre, on which the centre acts by tensoring. -/
theorem isCocentreModule_iff_exists_centre : IsCocentreModule B A Φ m ↔
    ∃ (G : B ⥤ DrinfeldCenter Φ.carrier) (_ : G.Braided) (E : A ⥤ DrinfeldCenter Φ.carrier)
      (_ : E.Additive), IsTensorFunctor ℂ G ∧ G.IsEquivalence ∧ E.Linear ℂ ∧ E.IsEquivalence ∧
        Nonempty (LeftLinearOver G E) := by
  have hE : (pivotalCocentre Φ.carrier).IsEquivalence := pivotalCocentre_isEquivalence
  have ha : (pivotalCocentre Φ.carrier).Additive := ⟨fun {_ _ _ _} => rfl⟩
  have hl : (pivotalCocentre Φ.carrier).Linear ℂ := ⟨fun _ _ => rfl⟩
  have h₀ : IsCocentreModule (DrinfeldCenter Φ.carrier) (DrinfeldCenter Φ.carrier) Φ
      (selfLeftAction _) :=
    isCocentreModule_iff_exists_equivalence.2 ⟨inferInstance, 𝟭 _, inferInstance,
      pivotalCocentre _, ha, IsTensorFunctor.id ℂ _, inferInstance, hl, hE,
        ⟨pivotalCocentreLinear⟩⟩
  refine ⟨fun h => FurtherNotions.exists_equivalence_of_isCocentreModule h h₀, ?_⟩
  rintro ⟨G, hG, E, _, hT, _, _, _, ⟨l⟩⟩
  exact isCocentreModule_iff_exists_equivalence.2 ⟨inferInstance, G ⋙ 𝟭 _, inferInstance,
    E ⋙ pivotalCocentre _, inferInstance, hT.comp (IsTensorFunctor.id ℂ _), inferInstance,
      inferInstance, inferInstance, ⟨l.comp pivotalCocentreLinear⟩⟩

/-- **The cocentre with the double dual on the object**: a category `A` with an action of the
braided category `B` is the cocentre of a pivotal category as a module category exactly when, over a
braided linear equivalence of `B` with the centre, it is linearly equivalent to the objects `x` with
isomorphisms `x ⊗ U ≅ U ⊗ xᘁᘁ`, and `B` acts by tensoring in the centre. -/
theorem isCocentreModule_iff_exists_cocentrePair : IsCocentreModule B A Φ m ↔
    ∃ (G : B ⥤ DrinfeldCenter Φ.carrier) (_ : G.Braided) (F : A ⥤ CocentrePair Φ.carrier)
      (_ : (F ⋙ CocentrePair.toCentre Φ.carrier).Additive), IsTensorFunctor ℂ G ∧
        G.IsEquivalence ∧ (F ⋙ CocentrePair.toCentre Φ.carrier).Linear ℂ ∧ F.IsEquivalence ∧
          Nonempty (LeftLinearOver G (F ⋙ CocentrePair.toCentre Φ.carrier)) := by
  have hP : (CocentrePair.toCentre Φ.carrier).IsEquivalence := CocentrePair.isEquivalence_toCentre
  rw [isCocentreModule_iff_exists_centre]
  constructor
  · rintro ⟨G, hG, E, _, hT, hE, _, _, ⟨l⟩⟩
    let ι : (E ⋙ (CocentrePair.toCentre Φ.carrier).inv) ⋙ CocentrePair.toCentre Φ.carrier ≅ E :=
      Functor.isoWhiskerLeft E (CocentrePair.toCentre Φ.carrier).asEquivalence.counitIso
    exact ⟨G, hG, E ⋙ (CocentrePair.toCentre Φ.carrier).inv, Functor.additive_of_iso ι.symm, hT, hE,
      Functor.linear_of_iso ℂ ι.symm, inferInstance, ⟨l.ofNatIso ι⟩⟩
  · rintro ⟨G, hG, F, hF, hT, hE, hl, _, hL⟩
    exact ⟨G, hG, F ⋙ CocentrePair.toCentre Φ.carrier, hF, hT, hE, hl, inferInstance, hL⟩

end Module

end HigherFusion
