import Canon.Lemmas.FurtherNotions.GrayMonoidal.EqualityCompanions

/-!
# Strictly associative and unital tensor products

A tensor product on a bicategory that is associative and unital up to equality of pseudofunctors
makes a monoidal bicategory: the associator and the unitors are the equalities of objects, with the
equalities of 1-morphisms as squares.

## Main definitions

* `CategoryTheory.Bicategory.StrictTensor B`: such tensor products on `B`.
* `CategoryTheory.Bicategory.StrictTensor.monoidalBicategory`: the monoidal bicategory.
-/

universe t s w v u w' v' u'

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

section

variable {C : Type u'} [Bicategory.{w', v'} C] {F G : C ⥤ᵖ B}

/-- The natural family of equalities between equal pseudofunctors. -/
def naturalOfEq (h : F = G) : (equalityCompanionSystem B).Natural F G where
  app X := ⟨congrArg (fun H : C ⥤ᵖ B => H.obj X) h⟩
  core _ := ⟨⟩
  isOver f := by
    subst h
    rfl
  naturality₂ {X Y f g} η := by
    subst h
    change F.map₂ η ▷ 𝟙 (F.obj Y) ≫ (ρ_ _).hom ≫ 𝟙 _ ≫ (λ_ _).inv =
      ((ρ_ _).hom ≫ 𝟙 _ ≫ (λ_ _).inv) ≫ 𝟙 (F.obj X) ◁ F.map₂ η
    simp
  naturality_id X := by
    subst h
    change ((ρ_ _).hom ≫ 𝟙 _ ≫ (λ_ _).inv) ≫ 𝟙 (F.obj X) ◁ (F.mapId X).hom =
      (F.mapId X).hom ▷ 𝟙 (F.obj X) ≫ (λ_ (𝟙 (F.obj X))).hom ≫ (ρ_ (𝟙 (F.obj X))).inv
    simp
  naturality_comp {X Y Z} f g := by
    subst h
    change ((ρ_ _).hom ≫ 𝟙 _ ≫ (λ_ _).inv) ≫ 𝟙 (F.obj X) ◁ (F.mapComp f g).hom =
      (F.mapComp f g).hom ▷ 𝟙 (F.obj Z) ≫ (α_ _ _ _).hom ≫
        F.map f ◁ ((ρ_ _).hom ≫ 𝟙 _ ≫ (λ_ _).inv) ≫ (α_ _ _ _).inv ≫
          ((ρ_ _).hom ≫ 𝟙 _ ≫ (λ_ _).inv) ▷ F.map g ≫ (α_ _ _ _).hom
    simp

/-- The inverse natural families of equalities between equal pseudofunctors. -/
def naturalEquivOfEq (h : F = G) : (equalityCompanionSystem B).NaturalEquiv F G where
  hom := naturalOfEq h
  inv := naturalOfEq h.symm
  hom_inv_app _ := rfl
  inv_hom_app _ := rfl
  hom_inv_core _ := rfl
  inv_hom_core _ := rfl

/-- The square of a natural family at an identity is canonical. -/
theorem Companions.Natural.isCanonical_id {K : Companions.{t, s} B} (α : K.Natural F G) (X : C)
    [K.Marked (F.map (𝟙 X))] [K.Marked (G.map (𝟙 X))] [K.IsCanonical (F.mapId X).hom]
    [K.IsCanonical (G.mapId X).hom] :
    K.IsCanonical (K.cell _ _ (α.core (𝟙 X)) (α.isOver (𝟙 X))).hom := by
  have h : (K.cell _ _ (α.core (𝟙 X)) (α.isOver (𝟙 X))).hom =
      ((F.mapId X).hom ▷ K.companion (α.app X) ≫ (λ_ (K.companion (α.app X))).hom ≫
        (ρ_ (K.companion (α.app X))).inv) ≫ K.companion (α.app X) ◁ (G.mapId X).inv := by
    rw [← α.naturality_id, Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id,
      Bicategory.whiskerLeft_id, Category.comp_id]
  rw [h]
  infer_instance

end

namespace TensorCompanions

variable (K : TensorCompanions.{t, s} B)

/-- The tensor product of two identities is marked. -/
instance markedTensorId (a b : B) : K.toCompanions.Marked (K.tensor.map (𝟙 (a, b))) :=
  markedTensor K (𝟙 a) (𝟙 b)

/-- The comparison of the left bracketing of identities is canonical. -/
theorem isCanonical_leftAssoc_mapId (a b c : B) :
    @Companions.IsCanonical _ _ K.toCompanions _ _
      ((tensorLeftAssoc K.tensor).map (𝟙 ((a, b), c))) (𝟙 _) (markedLeftAssoc K (𝟙 a) (𝟙 b) (𝟙 c)) _
      ((tensorLeftAssoc K.tensor).mapId ((a, b), c)).hom := by
  have h₁ : K.toCompanions.IsCanonical (K.tensor.mapId (a, b)).hom := isCanonical_mapId K a b
  have h := @Companions.isCanonical_comp _ _ K.toCompanions _ _ _ _ _ _ _ _ _ _
    (isCanonical_map₂ K (K.tensor.mapId (a, b)).hom (𝟙 (𝟙 c)))
    (isCanonical_mapId K (K.tensor.obj (a, b)) c)
  exact h

/-- The comparison of the right bracketing of identities is canonical. -/
theorem isCanonical_rightAssoc_mapId (a b c : B) :
    @Companions.IsCanonical _ _ K.toCompanions _ _
      ((tensorRightAssoc K.tensor).map (𝟙 ((a, b), c))) (𝟙 _)
      (markedRightAssoc K (𝟙 a) (𝟙 b) (𝟙 c)) _
      ((tensorRightAssoc K.tensor).mapId ((a, b), c)).hom := by
  have h₁ : K.toCompanions.IsCanonical (K.tensor.mapId (b, c)).hom := isCanonical_mapId K b c
  have h₂ := isCanonical_map₂ K (𝟙 (𝟙 b)) (𝟙 (𝟙 c))
  have h := @Companions.isCanonical_comp _ _ K.toCompanions _ _ _ _ _ _ _ _ _ _
    (isCanonical_map₂ K (𝟙 (𝟙 a))
      (K.tensor.map₂ (f := 𝟙 b ×ₘ 𝟙 c) (g := 𝟙 b ×ₘ 𝟙 c) (𝟙 (𝟙 b) ×ₘ 𝟙 (𝟙 c))))
    (@Companions.isCanonical_comp _ _ K.toCompanions _ _ _ _ _ _ _ _ _ _
      (isCanonical_map₂ K (𝟙 (𝟙 a)) (K.tensor.mapId (b, c)).hom)
      (isCanonical_mapId K a (K.tensor.obj (b, c))))
  exact h

end TensorCompanions

open TensorCompanions

variable (B) in
/-- A tensor product on a bicategory that is associative and unital up to equality. -/
structure StrictTensor where
  /-- The tensor product. -/
  tensor : B × B ⥤ᵖ B
  /-- The unit object. -/
  unit : B
  assoc : tensorLeftAssoc tensor = tensorRightAssoc tensor
  unit_tensor : (Bicategory.Prod.sectR unit B).toPseudofunctor.comp tensor = Pseudofunctor.id B
  tensor_unit : (Bicategory.Prod.sectL B unit).toPseudofunctor.comp tensor = Pseudofunctor.id B

namespace StrictTensor

variable (S : StrictTensor B)

/-- The companions of equalities with a strict tensor product. -/
def companions : TensorCompanions.{0, 0} B := equalityCompanions S.tensor

/-- The associator and the unitors of a strict tensor product are equalities. -/
def monoidalCompanions : MonoidalCompanions S.companions where
  unit := S.unit
  assoc := naturalEquivOfEq S.assoc
  left := naturalEquivOfEq S.unit_tensor
  right := naturalEquivOfEq S.tensor_unit
  assoc_hom_canonical := by
    rintro a b c a' b' c' ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩
    exact @Companions.Natural.isCanonical_id _ _ _ _ _ _ _ (naturalOfEq S.assoc) ((a, b), c)
      (markedLeftAssoc S.companions (𝟙 a) (𝟙 b) (𝟙 c))
      (markedRightAssoc S.companions (𝟙 a) (𝟙 b) (𝟙 c))
      (isCanonical_leftAssoc_mapId S.companions a b c)
      (isCanonical_rightAssoc_mapId S.companions a b c)
  assoc_inv_canonical := by
    rintro a b c a' b' c' ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩
    exact @Companions.Natural.isCanonical_id _ _ _ _ _ _ _ (naturalOfEq S.assoc.symm) ((a, b), c)
      (markedRightAssoc S.companions (𝟙 a) (𝟙 b) (𝟙 c))
      (markedLeftAssoc S.companions (𝟙 a) (𝟙 b) (𝟙 c))
      (isCanonical_rightAssoc_mapId S.companions a b c)
      (isCanonical_leftAssoc_mapId S.companions a b c)
  pentagon_app _ _ _ _ := rfl
  left_triangle_app _ _ := rfl
  middle_triangle_app _ _ := rfl
  right_triangle_app _ _ := rfl
  pentagon_core _ _ _ _ := rfl
  left_triangle_core _ _ := rfl
  middle_triangle_core _ _ := rfl
  right_triangle_core _ _ := rfl

/-- The monoidal bicategory of a strict tensor product. -/
def monoidalBicategory : MonoidalBicategory B :=
  S.monoidalCompanions.toMonoidalBicategory

end StrictTensor

end CategoryTheory.Bicategory
