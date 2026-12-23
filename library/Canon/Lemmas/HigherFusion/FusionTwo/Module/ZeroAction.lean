import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.HigherFusion.FusionTwo.LinearModule
import Canon.Lemmas.Bicategory.Presemisimple.ZeroCategory

/-!
# The zero module 2-category

The zero 2-category, with large types of objects and 1-morphisms, is finite semisimple over every field, and every linear
monoidal 2-category acts on it linearly but not indecomposably.

## Main definitions

* `HigherFusion.ZeroModule.Zero`: the zero 2-category.
* `HigherFusion.ZeroModule.zeroAction MC`: the action of a monoidal 2-category on it.
-/

universe k₀ w' v' u'

namespace HigherFusion.ZeroModule

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

/-- The zero 2-category: one object, one 1-morphism and one 2-morphism. -/
def Zero : Type 1 := PUnit

/-- Its 1-morphisms. -/
@[ext]
structure Arrow : Type 1 where

instance : Subsingleton Zero := inferInstanceAs (Subsingleton PUnit)

instance : Subsingleton Arrow := ⟨fun _ _ => rfl⟩

instance : Category.{0} Arrow where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance (f g : Arrow) : Subsingleton (f ⟶ g) := inferInstanceAs (Subsingleton PUnit)

/-- The only 2-morphism between two 1-morphisms. -/
def cell (f g : Arrow) : f ≅ g := ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

instance bicategory : Bicategory.{0, 1} Zero where
  Hom _ _ := Arrow
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator _ _ _ := cell _ _
  leftUnitor _ := cell _ _
  rightUnitor _ := cell _ _

variable {a b : Zero}

instance (f g : a ⟶ b) : Subsingleton (f ⟶ g) := inferInstanceAs (Subsingleton PUnit)

/-- The only 1-morphism between two objects. -/
def zeroMap (a b : Zero) : a ⟶ b := ⟨⟩

/-- The only 2-morphism between two parallel 1-morphisms, an isomorphism. -/
def zeroCell (f g : a ⟶ b) : f ≅ g := cell f g

/-- The zero groups of 2-morphisms. -/
instance homPreadditive (a b : Zero) : Preadditive (a ⟶ b) where
  homGroup _ _ := inferInstanceAs (AddCommGroup PUnit)

/-- The zero vector spaces of 2-morphisms. -/
instance homLinear (k : Type k₀) [Field k] (a b : Zero) : Linear k (a ⟶ b) where
  homModule _ _ := inferInstanceAs (Module k PUnit)

/-- Every 1-morphism is zero. -/
theorem isZero (f : a ⟶ b) : IsZero f := (IsZero.iff_id_eq_zero f).2 (Subsingleton.elim _ _)

/-- The zero 2-category is linear over any field. -/
theorem locallyLinear (k : Type k₀) [Field k] : LocallyLinear k Zero where
  homFinite _ _ := ⟨fun _ _ => Module.Finite.of_finite⟩
  whiskerLeft_add _ _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_smul _ _ _ _ _ := Subsingleton.elim _ _
  add_whiskerRight _ _ _ := Subsingleton.elim _ _
  smul_whiskerRight _ _ _ := Subsingleton.elim _ _

/-- Separable monads of the zero 2-category split. -/
theorem separableMonadsSplit : SeparableMonadsSplit Zero := by
  intro a p _ _
  refine ⟨a, 𝟙 a, 𝟙 a, ⟨Adjunction.id a, zeroCell _ _,
    Subsingleton.elim _ _, Subsingleton.elim _ _⟩, ?_⟩
  exact IsSplitEpi.mk' ⟨(zeroCell _ _).hom, Subsingleton.elim _ _⟩

/-- The zero 2-category is finite semisimple over any field. -/
theorem isFiniteSemisimpleTwoCategory (k : Type k₀) [Field k] :
    have := locallyLinear k
    IsFiniteSemisimpleTwoCategory Zero k := by
  have := locallyLinear k
  have ss : ∀ a b : Zero, IsSemisimpleCategory (a ⟶ b) := fun a b =>
    haveI : Nonempty (a ⟶ b) := ⟨zeroMap a b⟩
    isSemisimpleCategory_of_forall_isZero isZero
  refine ⟨fun a b => ⟨ss a b, fun X Y => Module.Finite.of_finite, ∅, fun T hT =>
    absurd (isZero T) (Simple.not_isZero T)⟩,
    fun {a b} f => ⟨⟨zeroMap b a, ?_⟩, ⟨zeroMap b a, ?_⟩⟩, ?_, separableMonadsSplit, ?_⟩
  · exact ⟨⟨(zeroCell _ _).hom, (zeroCell _ _).hom, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  · exact ⟨⟨(zeroCell _ _).hom, (zeroCell _ _).hom, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  · refine
      { toIsLocallyAdditive :=
          { homBiproducts := fun a b => (ss a b).toHasFiniteBiproducts
            whiskerLeft_add := by intros; exact Subsingleton.elim _ _
            add_whiskerRight := by intros; exact Subsingleton.elim _ _ }
        exists_isZero := ⟨PUnit.unit, isZero _⟩
        nonempty_binaryDirectSum := fun X₁ X₂ => ?_ }
    refine ⟨{
      pt := X₁
      ι₁ := 𝟙 _
      ι₂ := zeroMap _ _
      π₁ := 𝟙 _
      π₂ := zeroMap _ _
      ιπ₁ := zeroCell _ _
      ιπ₂ := zeroCell _ _
      isZero_ι₁_π₂ := isZero _
      isZero_ι₂_π₁ := isZero _
      bicone :=
        { pt := 𝟙 _
          fst := (zeroCell _ _).hom
          snd := (zeroCell _ _).hom
          inl := (zeroCell _ _).hom
          inr := (zeroCell _ _).hom
          inl_fst := Subsingleton.elim _ _
          inl_snd := Subsingleton.elim _ _
          inr_fst := Subsingleton.elim _ _
          inr_snd := Subsingleton.elim _ _ }
      isBilimit := isBinaryBilimitOfTotal _ (Subsingleton.elim _ _)
      biconeIso := zeroCell _ _ }⟩
  · have : IsEmpty {X : Zero // Simple (𝟙 X)} :=
      ⟨fun X => haveI := X.2; (Simple.not_isZero (𝟙 X.1)) (isZero _)⟩
    exact Finite.of_surjective _ Quot.mk_surjective

variable {C : Type u'} [Bicategory.{w', v'} C] (MC : MonoidalBicategory C)

/-- A transformation between pseudofunctors into the zero 2-category. -/
def toZero {B : Type*} [Bicategory B] (F G : B ⥤ᵖ Zero) : Pseudofunctor.StrongTrans F G where
  app _ := zeroMap _ _
  naturality _ := zeroCell _ _
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- An invertible modification between two such transformations. -/
def toZeroIso {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Zero} (η θ : F ⟶ G) : η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => zeroCell _ _) fun _ => Subsingleton.elim _ _

/-- Any two pseudofunctors into the zero 2-category are equivalent. -/
noncomputable def zeroEquivalence {B : Type*} [Bicategory B] (F G : B ⥤ᵖ Zero) :
    Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := toZero F G) (g := toZero G F)
    (toZeroIso _ _) (toZeroIso _ _)

/-- The action on the zero 2-category. -/
noncomputable def zeroAction : ModuleTwoCategory MC Zero where
  act := (CategoryTheory.Bicategory.Prod.snd C Zero).toPseudofunctor
  assoc := zeroEquivalence _ _
  unit := zeroEquivalence _ _
  pentagonator _ _ _ _ := zeroCell _ _
  pentagonator_naturality _ _ _ _ := Subsingleton.elim _ _
  lambda _ _ := zeroCell _ _
  lambda_naturality _ _ := Subsingleton.elim _ _
  mu _ _ := zeroCell _ _
  mu_naturality _ _ := Subsingleton.elim _ _
  associahedron _ _ _ _ _ := Subsingleton.elim _ _
  unitPrism₂ _ _ _ := Subsingleton.elim _ _
  unitPrism₃ _ _ _ := Subsingleton.elim _ _

/-- The action on the zero 2-category is linear. -/
theorem isLinear_zeroAction (k : Type k₀) [Field k] [∀ a b : C, Preadditive (a ⟶ b)]
    [∀ a b : C, Linear k (a ⟶ b)] : (zeroAction MC).IsLinear k where
  map₂_add_smul_right _ _ _ _ := Subsingleton.elim _ _
  map₂_add_smul_left _ _ _ _ := Subsingleton.elim _ _

end HigherFusion.ZeroModule
