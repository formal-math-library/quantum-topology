/-
The category of morphisms with at most one pair of feet of a 1-handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.Ends
import Canon.Lemmas.FurtherNotions.KirbyPlug.Rings

/-!
# Morphisms with a pair of feet

Let `C` be a preadditive ribbon category with rings `R` (`FurtherNotions.KirbyPlug.Rings`).  A 1-handle
is attached to space along two balls, its feet; the strands which come out of the first foot go into
the second one.  The category `FurtherNotions.KirbyPlug.Footed R` has two new morphisms for every
object `P`, the *feet* `𝟙 ⟶ P` and `𝟙 ⟶ Pᘁ`.  Each foot is used at most once, and if both are used,
the handle is put in: the strands `P` are led from the first foot to the second one through a ring.
As a bundle in a ring is free from the other strands, no route for it has to be chosen, and the feet
may be moved about like coupons.

A morphism of `Footed R` has four parts: the part without feet, the parts with the first or with the
second foot only, and the part with both, a morphism of `C`.

## Main definitions

* `FurtherNotions.KirbyPlug.Footed R`: the category, which is again a preadditive ribbon category.
* `FurtherNotions.KirbyPlug.Footed.inclusion R`: the inclusion of `C`.
* `FurtherNotions.KirbyPlug.Footed.firstFoot`, `secondFoot`: the feet.
* `FurtherNotions.KirbyPlug.Footed.top`: the part of a morphism with both feet.
* `FurtherNotions.KirbyPlug.Footed.rings R`: the rings of `C` are rings of `Footed R`.

## Main results

* `FurtherNotions.KirbyPlug.Footed.firstFoot_tensorHom_secondFoot`: the two feet together are strands
  that run through a ring.
* `FurtherNotions.KirbyPlug.Footed.firstFoot_comp_tensorHom`: morphisms pass over the handle.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FurtherNotions.KirbyPlug

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The two ends of carried strands may be exchanged by the braiding. -/
theorem Open.Carries.symm {P Q : C} {c : 𝟙_ C ⟶ P ⊗ Q} {r : P ⟶ P} {s : Q ⟶ Q}
    (h : Open.Carries c r s) : Open.Carries (c ≫ (β_ P Q).hom) s r := by
  have e : c ≫ r ▷ Q = c ≫ P ◁ s := h
  rw [Open.Carries, Category.assoc, Category.assoc, ← BraidedCategory.braiding_naturality_left,
    ← BraidedCategory.braiding_naturality_right, reassoc_of% e]

/-- Behind the braiding the endomorphism of one end is that of the other. -/
theorem Open.Carries.comp_braiding {P Q : C} {c : 𝟙_ C ⟶ P ⊗ Q} {r : P ⟶ P} {s : Q ⟶ Q}
    (h : Open.Carries c r s) :
    (c ≫ r ▷ Q) ≫ (β_ P Q).hom = (c ≫ (β_ P Q).hom) ≫ s ▷ P := by
  have e : c ≫ r ▷ Q = c ≫ P ◁ s := h
  rw [e, Category.assoc, Category.assoc, BraidedCategory.braiding_naturality_right]

/-- Two crossings of carried strands cancel if the endomorphism is transparent. -/
theorem Open.Carries.comp_braiding_symm {P Q : C} {c : 𝟙_ C ⟶ P ⊗ Q} {r : P ⟶ P} {s : Q ⟶ Q}
    (h : Open.Carries c r s) (hr : IsTransparent r) :
    ((c ≫ (β_ P Q).hom) ≫ s ▷ P) ≫ (β_ Q P).hom = c ≫ r ▷ Q := by
  rw [← h.comp_braiding, Category.assoc, Category.assoc, hr]

variable [RightRigidCategory C]

namespace Rings

variable {θ : 𝟭 C ≅ 𝟭 C} (R : Rings θ)

/-- A bundle of strands from the first foot to the second one carries the rings. -/
theorem carries (P : C) : Open.Carries (η_ P Pᘁ) (R.ring P) (R.ring Pᘁ) := R.coevaluation P

end Rings

section Ends

variable [Preadditive C] {θ : 𝟭 C ≅ 𝟭 C} (R : Rings θ) (X Y : C)

/-- Sums of morphisms with a bundle `P` of strands that comes out of the first foot. -/
abbrev FirstEnds : Type max u v := Ends (P := fun P : C => P) R.ring X Y

/-- Sums of morphisms with a bundle `Pᘁ` of strands that comes out of the second foot. -/
abbrev SecondEnds : Type max u v := Ends (P := fun P : C => Pᘁ) (fun P => R.ring Pᘁ) X Y

end Ends

/-- **The category of morphisms with at most one pair of feet**: its objects are those of `C`. -/
structure Footed {θ : 𝟭 C ≅ 𝟭 C} (R : Rings θ) where
  /-- The object of `C`. -/
  base : C

namespace Footed

variable [Preadditive C] [MonoidalPreadditive C] {θ : 𝟭 C ≅ 𝟭 C} {R : Rings θ}

open Ends

/-- Morphisms are composed part by part; the strands that come out of the two feet are joined. -/
instance category : Category.{max u v} (Footed R) where
  Hom X Y := (X.base ⟶ Y.base) × (FirstEnds R X.base Y.base × SecondEnds R X.base Y.base) ×
    (X.base ⟶ Y.base)
  id X := (𝟙 X.base, 0, 0)
  comp f g := (f.1 ≫ g.1, (f.2.1.1.comp g.1 + pre f.1 g.2.1.1, f.2.1.2.comp g.1 + pre f.1 g.2.1.2),
    f.1 ≫ g.2.2 + f.2.2 ≫ g.1 + (pair R.carries f.2.1.1 g.2.1.2 +
      pair (fun P => (R.carries P).symm) f.2.1.2 g.2.1.1))
  id_comp f := by ext <;> simp
  comp_id f := by ext <;> simp
  assoc f g h := by
    ext
    · simp
    · simp [add_assoc]
    · simp [add_assoc]
    · simp
      abel

variable {W X Y Z : Footed R}

/-- The part of a morphism without feet. -/
def low (f : X ⟶ Y) : X.base ⟶ Y.base := f.1

/-- The part of a morphism with the first foot only. -/
def one (f : X ⟶ Y) : FirstEnds R X.base Y.base := f.2.1.1

/-- The part of a morphism with the second foot only. -/
def two (f : X ⟶ Y) : SecondEnds R X.base Y.base := f.2.1.2

/-- The part of a morphism with both feet, with the strands led over the handle. -/
def top (f : X ⟶ Y) : X.base ⟶ Y.base := f.2.2

/-- A morphism with given parts. -/
def homMk (f : X.base ⟶ Y.base) (x : FirstEnds R X.base Y.base)
    (y : SecondEnds R X.base Y.base) (g : X.base ⟶ Y.base) : X ⟶ Y := (f, (x, y), g)

/-- Morphisms with the same four parts are equal. -/
theorem hom_ext {f g : X ⟶ Y} (h : low f = low g) (h₁ : one f = one g) (h₂ : two f = two g)
    (h₃ : top f = top g) : f = g :=
  Prod.ext h (Prod.ext (Prod.ext h₁ h₂) h₃)

section

variable (f : X.base ⟶ Y.base) (x : FirstEnds R X.base Y.base)
  (y : SecondEnds R X.base Y.base) (g : X.base ⟶ Y.base)

/-- The part without feet of a morphism with given parts. -/
@[simp] theorem low_homMk : low (homMk f x y g : X ⟶ Y) = f := rfl

/-- The part with the first foot of a morphism with given parts. -/
@[simp] theorem one_homMk : one (homMk f x y g : X ⟶ Y) = x := rfl

/-- The part with the second foot of a morphism with given parts. -/
@[simp] theorem two_homMk : two (homMk f x y g : X ⟶ Y) = y := rfl

/-- The part with both feet of a morphism with given parts. -/
@[simp] theorem top_homMk : top (homMk f x y g : X ⟶ Y) = g := rfl

end

/-- The part of an identity without feet is the identity. -/
@[simp] theorem low_id (X : Footed R) : low (𝟙 X) = 𝟙 X.base := rfl

/-- An identity has no part with the first foot. -/
@[simp] theorem one_id (X : Footed R) : one (𝟙 X) = 0 := rfl

/-- An identity has no part with the second foot. -/
@[simp] theorem two_id (X : Footed R) : two (𝟙 X) = 0 := rfl

/-- An identity has no part with both feet. -/
@[simp] theorem top_id (X : Footed R) : top (𝟙 X) = 0 := rfl

variable (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The part of a composite without feet is the composite of these parts. -/
@[simp] theorem low_comp : low (f ≫ g) = low f ≫ low g := rfl

/-- The first foot of a composite lies in the first or in the second morphism. -/
@[simp] theorem one_comp : one (f ≫ g) = (one f).comp (low g) + pre (low f) (one g) := rfl

/-- The second foot of a composite lies in the first or in the second morphism. -/
@[simp] theorem two_comp : two (f ≫ g) = (two f).comp (low g) + pre (low f) (two g) := rfl

/-- Both feet of a composite lie in one of the morphisms, or one foot in each of them. -/
@[simp] theorem top_comp : top (f ≫ g) = low f ≫ top g + top f ≫ low g +
    (pair R.carries (one f) (two g) + pair (fun P => (R.carries P).symm) (two f) (one g)) := rfl

instance homGroup (X Y : Footed R) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup ((X.base ⟶ Y.base) ×
    (FirstEnds R X.base Y.base × SecondEnds R X.base Y.base) × (X.base ⟶ Y.base)))

/-- The part without feet is additive. -/
@[simp] theorem low_add (f g : X ⟶ Y) : low (f + g) = low f + low g := rfl

/-- The part with the first foot is additive. -/
@[simp] theorem one_add (f g : X ⟶ Y) : one (f + g) = one f + one g := rfl

/-- The part with the second foot is additive. -/
@[simp] theorem two_add (f g : X ⟶ Y) : two (f + g) = two f + two g := rfl

/-- The part with both feet is additive. -/
@[simp] theorem top_add (f g : X ⟶ Y) : top (f + g) = top f + top g := rfl

/-- The part of `0` without feet is `0`. -/
@[simp] theorem low_zero : low (0 : X ⟶ Y) = 0 := rfl

/-- The part of `0` with the first foot is `0`. -/
@[simp] theorem one_zero : one (0 : X ⟶ Y) = 0 := rfl

/-- The part of `0` with the second foot is `0`. -/
@[simp] theorem two_zero : two (0 : X ⟶ Y) = 0 := rfl

/-- The part of `0` with both feet is `0`. -/
@[simp] theorem top_zero : top (0 : X ⟶ Y) = 0 := rfl

instance preadditive : Preadditive (Footed R) where
  add_comp X Y Z f f' g := by
    refine hom_ext ?_ ?_ ?_ ?_
    · simp
    · simp
      abel
    · simp
      abel
    · simp
      abel
  comp_add X Y Z f g g' := by
    refine hom_ext ?_ ?_ ?_ ?_
    · simp
    · simp
      abel
    · simp
      abel
    · simp
      abel

/-- A morphism of `C`, which has no feet. -/
def ofBase (f : X.base ⟶ Y.base) : X ⟶ Y := homMk f 0 0 0

/-- A morphism of `C` is its own part without feet. -/
@[simp] theorem low_ofBase (f : X.base ⟶ Y.base) : low (ofBase f : X ⟶ Y) = f := rfl

/-- A morphism of `C` has no part with the first foot. -/
@[simp] theorem one_ofBase (f : X.base ⟶ Y.base) : one (ofBase f : X ⟶ Y) = 0 := rfl

/-- A morphism of `C` has no part with the second foot. -/
@[simp] theorem two_ofBase (f : X.base ⟶ Y.base) : two (ofBase f : X ⟶ Y) = 0 := rfl

/-- A morphism of `C` has no part with both feet. -/
@[simp] theorem top_ofBase (f : X.base ⟶ Y.base) : top (ofBase f : X ⟶ Y) = 0 := rfl

/-- The inclusion of `C` respects identities. -/
@[simp] theorem ofBase_id (X : Footed R) : (ofBase (𝟙 X.base) : X ⟶ X) = 𝟙 X := rfl

/-- The inclusion of `C` respects composition. -/
@[simp] theorem ofBase_comp (f : X.base ⟶ Y.base) (g : Y.base ⟶ Z.base) :
    (ofBase f : X ⟶ Y) ≫ (ofBase g : Y ⟶ Z) = ofBase (f ≫ g) := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp

/-- An isomorphism of `C`. -/
def isoOfBase (e : X.base ≅ Y.base) : X ≅ Y where
  hom := ofBase e.hom
  inv := ofBase e.inv
  hom_inv_id := by simp
  inv_hom_id := by simp

instance monoidalCategoryStruct : MonoidalCategoryStruct (Footed R) where
  tensorObj X Y := ⟨X.base ⊗ Y.base⟩
  whiskerLeft X _ _ f := homMk (X.base ◁ low f) ((one f).left _) ((two f).left _) (X.base ◁ top f)
  whiskerRight f Z :=
    homMk (low f ▷ Z.base) ((one f).right _) ((two f).right _) (top f ▷ Z.base)
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z := isoOfBase (α_ X.base Y.base Z.base)
  leftUnitor X := isoOfBase (λ_ X.base)
  rightUnitor X := isoOfBase (ρ_ X.base)

/-- Objects are multiplied as in `C`. -/
@[simp] theorem tensor_base (X Y : Footed R) : (X ⊗ Y).base = X.base ⊗ Y.base := rfl

/-- The unit object is that of `C`. -/
@[simp] theorem tensorUnit_base : (𝟙_ (Footed R)).base = 𝟙_ C := rfl

variable (W) in
section

/-- The part without feet beside strands on the left. -/
@[simp] theorem low_whiskerLeft : low (W ◁ f) = W.base ◁ low f := rfl

/-- The part with the first foot beside strands on the left. -/
@[simp] theorem one_whiskerLeft : one (W ◁ f) = (one f).left W.base := rfl

/-- The part with the second foot beside strands on the left. -/
@[simp] theorem two_whiskerLeft : two (W ◁ f) = (two f).left W.base := rfl

/-- The part with both feet beside strands on the left. -/
@[simp] theorem top_whiskerLeft : top (W ◁ f) = W.base ◁ top f := rfl

/-- The part without feet beside strands on the right. -/
@[simp] theorem low_whiskerRight : low (f ▷ W) = low f ▷ W.base := rfl

/-- The part with the first foot beside strands on the right. -/
@[simp] theorem one_whiskerRight : one (f ▷ W) = (one f).right W.base := rfl

/-- The part with the second foot beside strands on the right. -/
@[simp] theorem two_whiskerRight : two (f ▷ W) = (two f).right W.base := rfl

/-- The part with both feet beside strands on the right. -/
@[simp] theorem top_whiskerRight : top (f ▷ W) = top f ▷ W.base := rfl

end

/-- The associator is that of `C`. -/
theorem associator_hom (X Y Z : Footed R) :
    (α_ X Y Z).hom = ofBase (α_ X.base Y.base Z.base).hom := rfl

/-- The inverse of the associator is that of `C`. -/
theorem associator_inv (X Y Z : Footed R) :
    (α_ X Y Z).inv = ofBase (α_ X.base Y.base Z.base).inv := rfl

/-- The left unitor is that of `C`. -/
theorem leftUnitor_hom (X : Footed R) : (λ_ X).hom = ofBase (λ_ X.base).hom := rfl

/-- The inverse of the left unitor is that of `C`. -/
theorem leftUnitor_inv (X : Footed R) : (λ_ X).inv = ofBase (λ_ X.base).inv := rfl

/-- The right unitor is that of `C`. -/
theorem rightUnitor_hom (X : Footed R) : (ρ_ X).hom = ofBase (ρ_ X.base).hom := rfl

/-- The inverse of the right unitor is that of `C`. -/
theorem rightUnitor_inv (X : Footed R) : (ρ_ X).inv = ofBase (ρ_ X.base).inv := rfl

/-- The inclusion of `C` respects strands on the left. -/
@[simp] theorem whiskerLeft_ofBase (X : Footed R) (f : Y.base ⟶ Z.base) :
    X ◁ (ofBase f : Y ⟶ Z) = ofBase (X.base ◁ f) := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp

/-- The inclusion of `C` respects strands on the right. -/
@[simp] theorem ofBase_whiskerRight (f : X.base ⟶ Y.base) (Z : Footed R) :
    (ofBase f : X ⟶ Y) ▷ Z = ofBase (f ▷ Z.base) := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp

/-- In a tensor product the first morphism comes before the second one. -/
theorem tensorHom_eq (f : W ⟶ X) (g : Y ⟶ Z) : f ⊗ₘ g = f ▷ Y ≫ X ◁ g := rfl

/-- Strands on the left respect composition. -/
theorem whiskerLeft_comp' (W : Footed R) (f : X ⟶ Y) (g : Y ⟶ Z) :
    W ◁ (f ≫ g) = W ◁ f ≫ W ◁ g := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp

/-- Strands on the right respect composition. -/
theorem comp_whiskerRight' (f : X ⟶ Y) (g : Y ⟶ Z) (W : Footed R) :
    (f ≫ g) ▷ W = f ▷ W ≫ g ▷ W := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp

/-- Morphisms side by side may be taken in either order. -/
theorem whisker_exchange' (f : W ⟶ X) (g : Y ⟶ Z) :
    W ◁ g ≫ f ▷ Z = f ▷ Y ≫ X ◁ g := by
  refine hom_ext ?_ ?_ ?_ ?_
  · simp [whisker_exchange]
  · simp [left_exchange, right_exchange, add_comm]
  · simp [left_exchange, right_exchange, add_comm]
  · simp only [top_comp, low_whiskerLeft, top_whiskerLeft, one_whiskerLeft, two_whiskerLeft,
      low_whiskerRight, top_whiskerRight, one_whiskerRight, two_whiskerRight, whisker_exchange]
    rw [pair_exchange R.carries (fun P => (R.carries P).symm) (fun P => ?_) (one f) (two g),
      pair_exchange (fun P => (R.carries P).symm) R.carries (fun P => ?_) (two f) (one g)]
    · abel
    · exact (R.carries P).comp_braiding
    · exact (R.carries P).comp_braiding_symm (R.isTransparent P)

/-- Strands on the left respect identities. -/
theorem whiskerLeft_id' (X Y : Footed R) : X ◁ 𝟙 Y = 𝟙 (X ⊗ Y) := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp

/-- Strands on the right respect identities. -/
theorem id_whiskerRight' (X Y : Footed R) : 𝟙 X ▷ Y = 𝟙 (X ⊗ Y) := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp

attribute [local simp] associator_hom associator_inv leftUnitor_hom leftUnitor_inv rightUnitor_hom
  rightUnitor_inv

/-- The associator is natural in the first object. -/
theorem associator_naturality_left' (f : W ⟶ X) (Y Z : Footed R) :
    f ▷ Y ▷ Z ≫ (α_ X Y Z).hom = (α_ W Y Z).hom ≫ f ▷ (Y ⊗ Z) := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp [right_right]

/-- The associator is natural in the second object. -/
theorem associator_naturality_middle' (X : Footed R) (f : W ⟶ Y) (Z : Footed R) :
    (X ◁ f) ▷ Z ≫ (α_ X Y Z).hom = (α_ X W Z).hom ≫ X ◁ f ▷ Z := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp [left_right]

/-- The associator is natural in the third object. -/
theorem associator_naturality_right' (X Y : Footed R) (f : W ⟶ Z) :
    (X ⊗ Y) ◁ f ≫ (α_ X Y Z).hom = (α_ X Y W).hom ≫ X ◁ Y ◁ f := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp [left_left]

instance monoidalCategory : MonoidalCategory (Footed R) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := by
    rw [tensorHom_eq, id_whiskerRight', whiskerLeft_id', Category.id_comp]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    simp only [tensorHom_eq, comp_whiskerRight', whiskerLeft_comp', Category.assoc]
    rw [reassoc_of% (whisker_exchange' g₁ f₂)]
  whiskerLeft_id := whiskerLeft_id'
  id_whiskerRight := id_whiskerRight'
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f g h := by
    simp only [tensorHom_eq, comp_whiskerRight', whiskerLeft_comp', Category.assoc,
      associator_naturality_right']
    rw [reassoc_of% (associator_naturality_middle' Y₁ g X₃),
      reassoc_of% (associator_naturality_left' f X₂ X₃)]
  leftUnitor_naturality f := by
    refine hom_ext ?_ ?_ ?_ ?_ <;> simp [left_unit]
  rightUnitor_naturality f := by
    refine hom_ext ?_ ?_ ?_ ?_ <;> simp [right_unit]
  pentagon W X Y Z := by simp
  triangle X Y := by simp

instance monoidalPreadditive : MonoidalPreadditive (Footed R) where
  whiskerLeft_zero := by
    intros
    refine hom_ext ?_ ?_ ?_ ?_ <;> simp
  zero_whiskerRight := by
    intros
    refine hom_ext ?_ ?_ ?_ ?_ <;> simp
  whiskerLeft_add f g := by
    refine hom_ext ?_ ?_ ?_ ?_ <;> simp
  add_whiskerRight f g := by
    refine hom_ext ?_ ?_ ?_ ?_ <;> simp

instance braidedCategory : BraidedCategory (Footed R) where
  braiding X Y := isoOfBase (β_ X.base Y.base)
  braiding_naturality_right X Y Z f := by
    refine hom_ext ?_ ?_ ?_ ?_ <;> simp [isoOfBase, left_braiding]
  braiding_naturality_left f Z := by
    refine hom_ext ?_ ?_ ?_ ?_ <;>
      simp [isoOfBase, right_braiding R.isTransparent,
        right_braiding fun P => R.isTransparent Pᘁ]
  hexagon_forward X Y Z := by simp [isoOfBase]
  hexagon_reverse X Y Z := by simp [isoOfBase]

/-- The braiding is that of `C`. -/
theorem braiding_hom (X Y : Footed R) : (β_ X Y).hom = ofBase (β_ X.base Y.base).hom := rfl

instance hasRightDual (X : Footed R) : HasRightDual X where
  rightDual := ⟨X.baseᘁ⟩
  exact :=
    { coevaluation' := ofBase (η_ X.base X.baseᘁ)
      evaluation' := ofBase (ε_ X.base X.baseᘁ)
      coevaluation_evaluation' := by simp
      evaluation_coevaluation' := by simp }

instance rightRigidCategory : RightRigidCategory (Footed R) where

/-- The twist of `C`. -/
def twist (hθ : TensorCat.IsTwist θ) : 𝟭 (Footed R) ≅ 𝟭 (Footed R) :=
  NatIso.ofComponents (fun X => isoOfBase (θ.app X.base)) fun {X Y} f => by
    refine hom_ext ?_ ?_ ?_ ?_
    · simpa [isoOfBase] using θ.hom.naturality (low f)
    · simpa [isoOfBase] using comp_twist hθ R.isTransparent R.comp_twist (one f)
    · simpa [isoOfBase] using comp_twist hθ (fun P => R.isTransparent Pᘁ)
        (fun P => R.comp_twist Pᘁ) (two f)
    · simpa [isoOfBase] using θ.hom.naturality (top f)

/-- The inclusion of `C`: morphisms without feet. -/
def inclusion (R : Rings θ) : C ⥤ Footed R where
  obj X := ⟨X⟩
  map f := ofBase f
  map_id _ := rfl
  map_comp f g := (ofBase_comp f g).symm

instance inclusion_monoidal (R : Rings θ) : (inclusion R).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f X => by
        simp [inclusion]
      μIso_hom_natural_right := fun X f => by
        simp [inclusion]
      associativity := fun X Y Z => by
        simp [inclusion]
      left_unitality := fun X => by
        simp [inclusion]
      right_unitality := fun X => by
        simp [inclusion] }

instance inclusion_braided (R : Rings θ) : (inclusion R).Braided where
  braided X Y := by
    change 𝟙 _ ≫ (ofBase (β_ X Y).hom : (⟨X ⊗ Y⟩ : Footed R) ⟶ ⟨Y ⊗ X⟩) = ofBase _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl

/-- **The first foot** of the handle, when the strands `P` come out of it. -/
def firstFoot (R : Rings θ) (P : C) : 𝟙_ (Footed R) ⟶ ⟨P⟩ :=
  homMk 0 (Ends.mk _ P (λ_ P).hom) 0 0

/-- **The second foot** of the handle, when the strands `P` come out of the first one. -/
def secondFoot (R : Rings θ) (P : C) : 𝟙_ (Footed R) ⟶ ⟨Pᘁ⟩ :=
  homMk 0 0 (Ends.mk _ P (λ_ Pᘁ).hom) 0

/-- The two feet together: the strands run over the handle. -/
theorem firstFoot_tensorHom_secondFoot (R : Rings θ) (P : C) :
    (λ_ (𝟙_ (Footed R))).inv ≫ (firstFoot R P ⊗ₘ secondFoot R P) =
      homMk 0 0 0 (η_ P Pᘁ ≫ R.ring P ▷ Pᘁ) := by
  refine hom_ext ?_ ?_ ?_ ?_
  · simp [tensorHom_eq, firstFoot]
  · simp [tensorHom_eq, firstFoot, secondFoot]
  · simp [tensorHom_eq, firstFoot, secondFoot]
  · simp [tensorHom_eq, firstFoot, secondFoot, rawPair, rawLeft]

/-- **Strands pass over the handle**: a morphism on the strands that come out of the first foot may
be moved through the handle to those that come out of the second foot. -/
theorem firstFoot_comp_tensorHom (R : Rings θ) {P Q : C} (f : P ⟶ Q) :
    (firstFoot R P ≫ ofBase f) ⊗ₘ secondFoot R P =
      firstFoot R Q ⊗ₘ
        (secondFoot R Q ≫ (ofBase (rightAdjointMate f) : (⟨Qᘁ⟩ : Footed R) ⟶ ⟨Pᘁ⟩)) := by
  have h1 := firstFoot_tensorHom_secondFoot R P
  have h2 := firstFoot_tensorHom_secondFoot R Q
  rw [Iso.inv_comp_eq] at h1 h2
  have e1 : (firstFoot R P ≫ ofBase f) ⊗ₘ secondFoot R P =
      (firstFoot R P ⊗ₘ secondFoot R P) ≫ (ofBase f : (⟨P⟩ : Footed R) ⟶ ⟨Q⟩) ▷ ⟨Pᘁ⟩ := by
    rw [tensorHom_def, tensorHom_def, comp_whiskerRight, Category.assoc, Category.assoc,
      whisker_exchange]
  rw [e1, tensorHom_def _ (_ ≫ _), MonoidalCategory.whiskerLeft_comp, ← Category.assoc,
    ← tensorHom_def, h1, h2, Category.assoc, Category.assoc]
  congr 1
  have e : η_ P Pᘁ ≫ R.ring P ▷ Pᘁ ≫ f ▷ Pᘁ =
      η_ Q Qᘁ ≫ R.ring Q ▷ Qᘁ ≫ Q ◁ rightAdjointMate f := by
    rw [← comp_whiskerRight, ← R.naturality, comp_whiskerRight, ← whisker_exchange,
      reassoc_of% (coevaluation_comp_rightAdjointMate f)]
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp [e]

/-- The rings of `C` in the category of morphisms with feet. -/
def rings (R : Rings θ) (hθ : TensorCat.IsTwist θ) : Rings (twist hθ : 𝟭 (Footed R) ≅ _) where
  ring X := ofBase (R.ring X.base)
  naturality f := by
    refine hom_ext ?_ ?_ ?_ ?_
    · simp [R.naturality]
    · simp only [one_comp, one_ofBase, low_ofBase, zero_comp, pre_zero, zero_add, add_zero]
      exact DFinsupp.ext fun P => R.open_comp (one f P)
    · simp only [two_comp, two_ofBase, low_ofBase, zero_comp, pre_zero, zero_add, add_zero]
      exact DFinsupp.ext fun P => R.open_comp (two f P)
    · simp [R.naturality]
  coevaluation X := by
    change ofBase (η_ X.base X.baseᘁ) ≫ (ofBase (R.ring X.base) : X ⟶ X) ▷ Xᘁ =
      ofBase (η_ X.base X.baseᘁ) ≫ X ◁ (ofBase (R.ring X.baseᘁ) : Xᘁ ⟶ Xᘁ)
    simp only [ofBase_whiskerRight, whiskerLeft_ofBase]
    exact (ofBase_comp _ _).trans ((congrArg ofBase (R.coevaluation X.base)).trans
      (ofBase_comp _ _).symm)
  isTransparent X Z := by
    simp only [braiding_hom, ofBase_whiskerRight]
    rw [ofBase_comp, ofBase_comp]
    exact congrArg ofBase (R.isTransparent X.base Z.base)
  comp_twist X := (ofBase_comp _ _).trans (congrArg ofBase (R.comp_twist X.base))
  comp_ring X Y := by
    have h := congrArg (ofBase (R := R) (X := X ⊗ Y) (Y := X ⊗ Y)) (R.comp_ring X.base Y.base)
    simpa [MonoidalCategory.tensorHom_def] using h

end Footed

end FurtherNotions.KirbyPlug

end
