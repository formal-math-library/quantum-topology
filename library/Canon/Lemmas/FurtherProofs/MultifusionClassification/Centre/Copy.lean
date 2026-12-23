import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Dominant
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.KongZheng.UniverseLift

/-!
# The functor from the central endomorphisms to the Müger centre

The central endomorphisms of a linear Gray monoid and the Müger centre of the endomorphisms of its
unit have copies in the next universe.  The braided functor between the copies is compatible with
the tautological central functor from the copy of the central endomorphisms.

## Main definitions

* `centralCopy`: the central functor from the copy of the central endomorphisms.
* `centreFunctor`: the functor to the copy of the Müger centre.
* `centreInclusion`: the inclusion of the copy of the Müger centre.

## Main results

* `isMultifusion_copy`: the copy of a multifusion category is multifusion.
* `essImage_centreInclusion`: the essential image of the inclusion is the Müger centre.
* `isMonoidal_centreSquare`: the square of the three functors is monoidal.
-/

universe w u

open CategoryTheory Bicategory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

section Copy

attribute [local instance] uliftCategory uliftPreadditive uliftLinear uliftMonoidal

variable {S : Type u} [Category.{u} S]

/-- The functor to the copy. -/
abbrev copyUp : S ⥤ ULift.{u + 1} S := ULift.upFunctor

/-- The functor from the copy. -/
abbrev copyDown : ULift.{u + 1} S ⥤ S := ULift.downFunctor

instance : (copyUp (S := S)).IsEquivalence :=
  ULift.equivalence.{u, u, u + 1}.isEquivalence_functor

instance : (copyDown (S := S)).IsEquivalence :=
  ULift.equivalence.{u, u, u + 1}.isEquivalence_inverse

variable [MonoidalCategory S]

/-- The symmetry of the copy of a category in the next universe. -/
@[instance_reducible]
def uliftSymmetric [SymmetricCategory S] : SymmetricCategory (ULift.{u + 1} S) where
  braiding X Y := uliftIso (β_ X.down Y.down)
  braiding_naturality_right X _ _ f := BraidedCategory.braiding_naturality_right (C := S) X.down f
  braiding_naturality_left f Z := BraidedCategory.braiding_naturality_left (C := S) f Z.down
  hexagon_forward X Y Z := BraidedCategory.hexagon_forward X.down Y.down Z.down
  hexagon_reverse X Y Z := BraidedCategory.hexagon_reverse X.down Y.down Z.down
  symmetry X Y := SymmetricCategory.symmetry X.down Y.down

attribute [local instance] uliftSymmetric

instance : (copyUp (S := S)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f Z =>
        (Category.comp_id (f ▷ Z)).trans (Category.id_comp (f ▷ Z)).symm
      μIso_hom_natural_right := fun X f =>
        (Category.comp_id (X ◁ f)).trans (Category.id_comp (X ◁ f)).symm
      associativity := fun X Y Z => by
        change (𝟙 (X ⊗ Y)) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _
        simp
      left_unitality := fun X => by
        change (λ_ X).hom = 𝟙 (𝟙_ S) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom
        simp
      right_unitality := fun X => by
        change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ S) ≫ 𝟙 _ ≫ (ρ_ X).hom
        simp }

instance : (copyDown (S := S)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {X Y} f Z =>
        (Category.comp_id (MonoidalCategoryStruct.whiskerRight (C := S) f Z.down)).trans
          (Category.id_comp (MonoidalCategoryStruct.whiskerRight (C := S) f Z.down)).symm
      μIso_hom_natural_right := fun Z f =>
        (Category.comp_id (MonoidalCategoryStruct.whiskerLeft (C := S) Z.down f)).trans
          (Category.id_comp (MonoidalCategoryStruct.whiskerLeft (C := S) Z.down f)).symm
      associativity := fun X Y Z => by
        change (𝟙 (X.down ⊗ Y.down)) ▷ Z.down ≫ 𝟙 _ ≫ (α_ X.down Y.down Z.down).hom =
          (α_ X.down Y.down Z.down).hom ≫ X.down ◁ 𝟙 (Y.down ⊗ Z.down) ≫ 𝟙 _
        simp
      left_unitality := fun X => by
        change (λ_ X.down).hom = 𝟙 (𝟙_ S) ▷ X.down ≫ 𝟙 _ ≫ (λ_ X.down).hom
        simp
      right_unitality := fun X => by
        change (ρ_ X.down).hom = X.down ◁ 𝟙 (𝟙_ S) ≫ 𝟙 _ ≫ (ρ_ X.down).hom
        simp }

instance [SymmetricCategory S] : (copyUp (S := S)).Braided where
  braided X Y := (Category.id_comp (β_ X Y).hom).trans (Category.comp_id (β_ X Y).hom).symm

instance [SymmetricCategory S] : (copyDown (S := S)).Braided where
  braided X Y :=
    (Category.id_comp (β_ X.down Y.down).hom).trans (Category.comp_id (β_ X.down Y.down).hom).symm

variable {k : Type w} [Field k]

instance [Preadditive S] : (copyUp (S := S)).Additive := ⟨rfl⟩

instance [Preadditive S] : (copyDown (S := S)).Additive := ⟨rfl⟩

instance [Preadditive S] [Linear k S] : (copyUp (S := S)).Linear k := { map_smul := fun _ _ => rfl }

instance [Preadditive S] [Linear k S] : (copyDown (S := S)).Linear k :=
  { map_smul := fun _ _ => rfl }

variable (k) in
/-- The copy of a multifusion category is multifusion. -/
theorem isMultifusion_copy [Preadditive S] [Linear k S] [IsMultifusion k S] :
    IsMultifusion k (ULift.{u + 1} S) :=
  have : (ULift.equivalence.{u, u, u + 1} (C := S)).functor.Monoidal :=
    inferInstanceAs (copyUp (S := S)).Monoidal
  have : (ULift.equivalence.{u, u, u + 1} (C := S)).functor.Additive :=
    inferInstanceAs (copyUp (S := S)).Additive
  have : (ULift.equivalence.{u, u, u + 1} (C := S)).functor.Linear k :=
    inferInstanceAs ((copyUp (S := S)).Linear k)
  IsMultifusion.of_equivalence k ULift.equivalence.{u, u, u + 1}

variable {D : LinearGrayCat.{w, u} k (Fin 1)}

/-- The central functor from the central endomorphisms. -/
def centralCopy : D.CentralFunctor (ULift.{u + 1} D.CentralEnd) where
  fn i := copyDown ⋙ LinearGrayCat.CentralEnd.eval i
  linear i := ⟨inferInstance, inferInstance⟩
  halfBraiding z _ _ x := z.down.halfBraiding x
  natural z _ _ _ _ f := z.down.natural f
  tensor z _ _ _ x y := z.down.tensor x y
  natural_hom a _ _ x := LinearGrayCat.CentralEnd.Hom.comm a x
  monoidal e e' i j x := by
    have h (i : Fin 1) : Functor.LaxMonoidal.μ (copyDown ⋙ LinearGrayCat.CentralEnd.eval (D := D) i)
        e e' = 𝟙 (e.down.app i ≫ e'.down.app i) := Category.comp_id _
    rw [h, h]
    change (D.actRight x).map (𝟙 (e.down.app i ≫ e'.down.app i)) ≫
      (CentralEnd.compBraiding e.down e'.down x).hom =
        eqToHom (D.actRight_comp x (e.down.app i) (e'.down.app i)) ≫
          Bicategory.whiskerRight (e.down.halfBraiding x).hom _ ≫
          Bicategory.whiskerLeft _ (e'.down.halfBraiding x).hom ≫
          eqToHom (D.actLeft_comp x (e.down.app j) (e'.down.app j)).symm ≫
          (D.actLeft x).map (𝟙 (e.down.app j ≫ e'.down.app j))
    simp [CentralEnd.compBraiding]

/-- The functor to the central endomorphisms is the copy. -/
instance : (centralCopy (D := D)).lift.IsEquivalence :=
  inferInstanceAs (copyDown (S := D.CentralEnd)).IsEquivalence

end Copy

section Lift

variable {S : Type*} [Category* S] [MonoidalCategory S] {T : Type*} [Category* T]
  [MonoidalCategory T] (P : ObjectProperty T) [P.IsMonoidal] (F : S ⥤ T) (h : ∀ x, P (F.obj x))

/-- The lift of a monoidal functor to a full subcategory is monoidal. -/
@[instance_reducible]
def liftMonoidal [F.Monoidal] : (P.lift F h).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := P.isoMk (Functor.Monoidal.εIso F)
      μIso := fun X Y => P.isoMk (Functor.Monoidal.μIso F X Y)
      μIso_hom_natural_left := fun f Z => P.hom_ext (by simp)
      μIso_hom_natural_right := fun Z f => P.hom_ext (by simp)
      associativity := fun X Y Z => P.hom_ext (by simp)
      left_unitality := fun X => P.hom_ext (by simp)
      right_unitality := fun X => P.hom_ext (by simp) }

attribute [local instance] liftMonoidal

/-- The lift of a braided functor to a full subcategory is braided. -/
@[instance_reducible]
def liftBraided [BraidedCategory S] [BraidedCategory T] [F.Braided] : (P.lift F h).Braided where
  braided X Y := P.hom_ext (Functor.LaxBraided.braided X Y)

/-- The lift of a linear functor to a full subcategory is linear. -/
instance {R : Type*} [Semiring R] [Preadditive S] [Preadditive T] [Linear R S] [Linear R T]
    [F.Linear R] : (P.lift F h).Linear R where
  map_smul f r := P.hom_ext (F.map_smul r f)

end Lift

/-- The Müger centre is symmetric. -/
instance {T : Type*} [Category* T] [MonoidalCategory T] [BraidedCategory T] :
    SymmetricCategory (mugerCenter T).FullSubcategory where
  symmetry X Y := (mugerCenter T).hom_ext (X.property Y.obj trivial)

section Centre

attribute [local instance] uliftCategory uliftPreadditive uliftLinear uliftMonoidal uliftSymmetric
  liftMonoidal liftBraided

variable {k : Type w} [Field k] {C : LinearGrayCat.{w, u} k (Fin 1)}

variable (C) in
/-- The inclusion of the copy of the Müger centre. -/
abbrev centreInclusion :
    ULift.{u + 1} (mugerCenter (C.EndUnit 0)).FullSubcategory ⥤ C.EndUnit 0 :=
  copyDown ⋙ (mugerCenter (C.EndUnit 0)).ι

variable (C) in
/-- The essential image of the inclusion is the Müger centre. -/
theorem essImage_centreInclusion : (centreInclusion C).essImage = mugerCenter (C.EndUnit 0) := by
  ext b
  exact ⟨fun ⟨z, ⟨e⟩⟩ => (mugerCenter (C.EndUnit 0)).prop_of_iso e z.down.property,
    fun hb => ⟨⟨⟨b, hb⟩⟩, ⟨Iso.refl _⟩⟩⟩

variable (h : ∀ z : C.CentralEnd,
  mugerCenter (C.EndUnit 0) ((LinearGrayCat.CentralEnd.eval (D := C) 0).obj z))

/-- The functor from the central endomorphisms to the Müger centre, on the copies. -/
abbrev centreFunctor : ULift.{u + 1} C.CentralEnd ⥤
    ULift.{u + 1} (mugerCenter (C.EndUnit 0)).FullSubcategory :=
  copyDown ⋙ (mugerCenter (C.EndUnit 0)).lift (LinearGrayCat.CentralEnd.eval 0) h ⋙ copyUp

/-- The functors from the copies commute. -/
def centreSquare : (centralCopy (D := C)).fn 0 ≅ centreFunctor h ⋙ centreInclusion C := Iso.refl _

/-- The square of the functors from the copies is monoidal. -/
theorem isMonoidal_centreSquare : NatTrans.IsMonoidal (centreSquare h).hom := ⟨by
    change (𝟙 (𝟙 (C.unit 0)) ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 (𝟙 (C.unit 0)) ≫ 𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
    simp, fun z z' => by
    let t := z.down.app 0 ≫ z'.down.app 0
    have h' : (𝟙 (z.down.app 0) ⊗ₘ 𝟙 (z'.down.app 0)) = 𝟙 t :=
      MonoidalCategory.id_tensorHom_id (C := C.EndUnit 0) _ _
    change (𝟙 t ≫ 𝟙 t) ≫ 𝟙 t = (𝟙 (z.down.app 0) ⊗ₘ 𝟙 (z'.down.app 0)) ≫
      (𝟙 t ≫ 𝟙 t) ≫ (𝟙 t ≫ 𝟙 t) ≫ 𝟙 t
    rw [h']
    simp
    exact (Category.comp_id _).symm⟩

/-- The functor between the copies is dominant if the functor to the Müger centre is. -/
theorem isDominant_centreFunctor
    (hd : IsDominant ((mugerCenter (C.EndUnit 0)).lift (LinearGrayCat.CentralEnd.eval 0) h)) :
    IsDominant (centreFunctor h) := fun b _ => by
  obtain ⟨z, s, hs⟩ := hd b.down (simple_obj copyDown b)
  exact ⟨⟨z⟩, s, ((copyUp (S := (mugerCenter (C.EndUnit 0)).FullSubcategory)).map_mono s)⟩

end Centre

end FurtherProofs.MultifusionClassification
