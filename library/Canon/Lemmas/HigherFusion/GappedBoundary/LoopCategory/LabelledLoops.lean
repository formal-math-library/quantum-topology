import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.Abel

/-!
# The braided category of a bicharacter, with labelled morphisms

For a bicharacter `b` of an abelian group `A` with values in an abelian group `B` there is a
braided monoidal category with the elements of `A` as objects and the elements of `B` as the
endomorphisms of each of them. The tensor product is addition, the associator and the unitors are
trivial, and the braiding of `g` and `h` is `b g h`. It is a test object for notions that recognise
a braided category up to comparisons: every condition on morphisms becomes an equation in `B`.

## Main definitions

* `HigherFusion.Labelled b`: the category, with `Labelled.deg` the element of an object.
* `HigherFusion.Labelled.label f`: the element of a morphism.
-/

universe u

open CategoryTheory MonoidalCategory

namespace HigherFusion

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]

/-- The objects of the braided category of a bicharacter: the elements of the group. -/
@[ext]
structure Labelled (b : A →+ A →+ B) : Type u where
  /-- The element of an object. -/
  deg : A

namespace Labelled

variable {b : A →+ A →+ B}

instance : Category (Labelled b) where
  Hom X Y := {_k : B // X.deg = Y.deg}
  id _ := ⟨0, rfl⟩
  comp f g := ⟨f.1 + g.1, f.2.trans g.2⟩
  id_comp _ := Subtype.ext (zero_add _)
  comp_id _ := Subtype.ext (add_zero _)
  assoc _ _ _ := Subtype.ext (add_assoc _ _ _)

/-- The element of a morphism. -/
def label {X Y : Labelled b} (f : X ⟶ Y) : B := f.1

theorem hom_ext {X Y : Labelled b} {f g : X ⟶ Y} (h : label f = label g) : f = g :=
  Subtype.ext h

@[simp] theorem label_id (X : Labelled b) : label (𝟙 X) = 0 := rfl

@[simp] theorem label_comp {X Y Z : Labelled b} (f : X ⟶ Y) (g : Y ⟶ Z) :
    label (f ≫ g) = label f + label g := rfl

@[simp] theorem label_eqToHom {X Y : Labelled b} (h : X = Y) : label (eqToHom h) = 0 := by
  subst h
  rfl

/-- The morphism with a given element between objects with equal elements. -/
@[simps]
def isoMk {X Y : Labelled b} (k : B) (h : X.deg = Y.deg) : X ≅ Y where
  hom := ⟨k, h⟩
  inv := ⟨-k, h.symm⟩
  hom_inv_id := Subtype.ext (add_neg_cancel k)
  inv_hom_id := Subtype.ext (neg_add_cancel k)

@[simp] theorem label_isoMk_hom {X Y : Labelled b} (k : B) (h : X.deg = Y.deg) :
    label (isoMk k h).hom = k := rfl

@[simp] theorem label_isoMk_inv {X Y : Labelled b} (k : B) (h : X.deg = Y.deg) :
    label (isoMk k h).inv = -k := rfl

/-- The elements of an isomorphism and of its inverse are opposite. -/
@[simp] theorem label_inv {X Y : Labelled b} (e : X ≅ Y) : label e.inv = -label e.hom := by
  have h := congrArg label e.hom_inv_id
  simp only [label_comp, label_id] at h
  exact eq_neg_of_add_eq_zero_right h

instance : MonoidalCategory (Labelled b) where
  tensorObj X Y := ⟨X.deg + Y.deg⟩
  whiskerLeft X _ _ f := ⟨f.1, congrArg (X.deg + ·) f.2⟩
  whiskerRight f Y := ⟨f.1, congrArg (· + Y.deg) f.2⟩
  tensorHom f g := ⟨f.1 + g.1, congrArg₂ (· + ·) f.2 g.2⟩
  tensorUnit := ⟨0⟩
  associator X Y Z := isoMk 0 (add_assoc X.deg Y.deg Z.deg)
  leftUnitor X := isoMk 0 (zero_add X.deg)
  rightUnitor X := isoMk 0 (add_zero X.deg)
  tensorHom_def f g := rfl
  id_tensorHom_id _ _ := Subtype.ext (add_zero (0 : B))
  tensorHom_comp_tensorHom _ _ _ _ := Subtype.ext (add_add_add_comm _ _ _ _)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := Subtype.ext <| by
    show f₁.1 + f₂.1 + f₃.1 + 0 = 0 + (f₁.1 + (f₂.1 + f₃.1))
    abel
  leftUnitor_naturality f := Subtype.ext <| by
    show f.1 + 0 = 0 + f.1
    abel
  rightUnitor_naturality f := Subtype.ext <| by
    show f.1 + 0 = 0 + f.1
    abel
  pentagon _ _ _ _ := Subtype.ext <| by
    show (0 : B) + (0 + 0) = 0 + 0
    abel
  triangle _ _ := Subtype.ext <| by
    show (0 : B) + 0 = 0
    abel

@[simp] theorem deg_tensor (X Y : Labelled b) : (X ⊗ Y).deg = X.deg + Y.deg := rfl

@[simp] theorem deg_tensorUnit : (𝟙_ (Labelled b)).deg = 0 := rfl

@[simp] theorem label_tensorHom {X X' Y Y' : Labelled b} (f : X ⟶ X') (g : Y ⟶ Y') :
    label (f ⊗ₘ g) = label f + label g := rfl

@[simp] theorem label_whiskerLeft (X : Labelled b) {Y Y' : Labelled b} (g : Y ⟶ Y') :
    label (X ◁ g) = label g := rfl

@[simp] theorem label_whiskerRight {X X' : Labelled b} (f : X ⟶ X') (Y : Labelled b) :
    label (f ▷ Y) = label f := rfl

@[simp] theorem label_associator (X Y Z : Labelled b) : label (α_ X Y Z).hom = 0 := rfl

@[simp] theorem label_leftUnitor (X : Labelled b) : label (λ_ X).hom = 0 := rfl

@[simp] theorem label_rightUnitor (X : Labelled b) : label (ρ_ X).hom = 0 := rfl

instance : BraidedCategory (Labelled b) where
  braiding X Y := isoMk (b X.deg Y.deg) (add_comm X.deg Y.deg)
  braiding_naturality_right X Y Z f := Subtype.ext <| by
    show f.1 + b X.deg Z.deg = b X.deg Y.deg + f.1
    rw [add_comm f.1]
    exact congrArg (b X.deg · + f.1) f.2.symm
  braiding_naturality_left {X Y} f Z := Subtype.ext <| by
    show f.1 + b Y.deg Z.deg = b X.deg Z.deg + f.1
    rw [add_comm f.1]
    exact congrArg (b · Z.deg + f.1) f.2.symm
  hexagon_forward X Y Z := Subtype.ext <| by
    show (0 : B) + (b X.deg (Y.deg + Z.deg) + 0) = b X.deg Y.deg + (0 + b X.deg Z.deg)
    rw [map_add]
    abel
  hexagon_reverse X Y Z := Subtype.ext <| by
    show (-0 : B) + (b (X.deg + Y.deg) Z.deg + -0) = b Y.deg Z.deg + (-0 + b X.deg Z.deg)
    rw [map_add, AddMonoidHom.add_apply]
    abel

/-- The braiding of two objects has the value of the bicharacter as its element. -/
@[simp] theorem label_braiding (X Y : Labelled b) : label (β_ X Y).hom = b X.deg Y.deg := rfl

/-- The interchange of the middle factors has the value of the bicharacter at the middle
factors. -/
@[simp] theorem label_tensorμ (W X Y Z : Labelled b) :
    label (tensorμ W X Y Z) = b X.deg Y.deg := by
  simp [tensorμ]

/-- Two ways to compose three factors agree when their elements do. -/
theorem associator_ext {W X Y P Q R : Labelled b} {a₁ : X ⊗ Y ⟶ P} {a₂ : W ⊗ P ⟶ R}
    {a₃ : W ⊗ X ⟶ Q} {a₄ : Q ⊗ Y ⟶ R} {u₁ u₂ u₃ u₄ : B} (h₁ : label a₁ = u₁)
    (h₂ : label a₂ = u₂) (h₃ : label a₃ = u₃) (h₄ : label a₄ = u₄) (e : u₁ + u₂ = u₃ + u₄) :
    (α_ W X Y).hom ≫ W ◁ a₁ ≫ a₂ = a₃ ▷ Y ≫ a₄ := by
  refine hom_ext ?_
  simp only [label_comp, label_associator, label_whiskerLeft, label_whiskerRight, h₁, h₂, h₃, h₄,
    zero_add, e]

/-- Two units agree along an identification when all elements vanish. -/
theorem unit_ext {P Q : Labelled b} {f : 𝟙_ (Labelled b) ⟶ P} {f' : 𝟙_ (Labelled b) ⟶ Q}
    {g : P ≅ Q} (hf : label f = 0) (hf' : label f' = 0) (hg : label g.hom = 0) :
    f = f' ≫ g.inv := by
  refine hom_ext ?_
  simp [hf, hf', hg]

/-- A composite with a unit after it is the left unitor when all elements vanish. -/
theorem leftUnitor_ext {X P P' : Labelled b} {f : 𝟙_ (Labelled b) ⟶ P} {g : P' ≅ P}
    {k : P' ⊗ X ⟶ X} (hf : label f = 0) (hg : label g.hom = 0) (hk : label k = 0) :
    (λ_ X).hom = (f ≫ g.inv) ▷ X ≫ k := by
  refine hom_ext ?_
  simp [hf, hg, hk]

/-- A composite with a unit before it is the right unitor when all elements vanish. -/
theorem rightUnitor_ext {X P P' : Labelled b} {f : 𝟙_ (Labelled b) ⟶ P} {g : P' ≅ P}
    {k : X ⊗ P' ⟶ X} (hf : label f = 0) (hg : label g.hom = 0) (hk : label k = 0) :
    (ρ_ X).hom = X ◁ (f ≫ g.inv) ≫ k := by
  refine hom_ext ?_
  simp [hf, hg, hk]

/-- When two ways to compose three factors agree, so do their elements. -/
theorem associator_labels {W X Y P Q R : Labelled b} {a₁ : X ⊗ Y ⟶ P} {a₂ : W ⊗ P ⟶ R}
    {a₃ : W ⊗ X ⟶ Q} {a₄ : Q ⊗ Y ⟶ R} (e : (α_ W X Y).hom ≫ W ◁ a₁ ≫ a₂ = a₃ ▷ Y ≫ a₄)
    {u₁ u₂ u₃ u₄ : B} (h₁ : label a₁ = u₁) (h₂ : label a₂ = u₂) (h₃ : label a₃ = u₃)
    (h₄ : label a₄ = u₄) : u₁ + u₂ = u₃ + u₄ := by
  have e' := congrArg label e
  simpa only [label_comp, label_associator, label_whiskerLeft, label_whiskerRight, h₁, h₂, h₃, h₄,
    zero_add] using e'

/-- A composite with a unit after it that is the left unitor has opposite elements. -/
theorem leftUnitor_labels {X P P' : Labelled b} {f : 𝟙_ (Labelled b) ⟶ P} {g : P' ≅ P}
    {k : P' ⊗ X ⟶ X} (e : (λ_ X).hom = (f ≫ g.inv) ▷ X ≫ k) (hg : label g.hom = 0) {u : B}
    (hk : label k = u) : label f + u = 0 := by
  have e' := congrArg label e
  simpa [hg, hk] using e'.symm

/-- A composite with a unit before it that is the right unitor has opposite elements. -/
theorem rightUnitor_labels {X P P' : Labelled b} {f : 𝟙_ (Labelled b) ⟶ P} {g : P' ≅ P}
    {k : X ⊗ P' ⟶ X} (e : (ρ_ X).hom = X ◁ (f ≫ g.inv) ≫ k) (hg : label g.hom = 0) {u : B}
    (hk : label k = u) : label f + u = 0 := by
  have e' := congrArg label e
  simpa [hg, hk] using e'.symm

/-- Two ways round an interchange agree when their elements do. -/
theorem interchange_ext {W X Y Z P Q R S U : Labelled b} {a₁ : W ⊗ X ⟶ P} {a₂ : Y ⊗ Z ⟶ Q}
    {a₃ : P ⊗ Q ⟶ R} {a₄ : W ⊗ Y ⟶ S} {a₅ : X ⊗ Z ⟶ U} {a₆ : S ⊗ U ⟶ R} {u₁ u₂ u₃ u₄ u₅ u₆ : B}
    {g h : A} (h₁ : label a₁ = u₁) (h₂ : label a₂ = u₂) (h₃ : label a₃ = u₃) (h₄ : label a₄ = u₄)
    (h₅ : label a₅ = u₅) (h₆ : label a₆ = u₆) (hX : X.deg = g) (hY : Y.deg = h)
    (e : u₁ + u₂ + u₃ = b g h + (u₄ + u₅ + u₆)) :
    (a₁ ⊗ₘ a₂) ≫ a₃ = tensorμ W X Y Z ≫ (a₄ ⊗ₘ a₅) ≫ a₆ := by
  refine hom_ext ?_
  simp only [label_comp, label_tensorHom, label_tensorμ, h₁, h₂, h₃, h₄, h₅, h₆, hX, hY, e]

/-- When two ways round an interchange agree, so do their elements. -/
theorem interchange_labels {W X Y Z P Q R S U : Labelled b} {a₁ : W ⊗ X ⟶ P} {a₂ : Y ⊗ Z ⟶ Q}
    {a₃ : P ⊗ Q ⟶ R} {a₄ : W ⊗ Y ⟶ S} {a₅ : X ⊗ Z ⟶ U} {a₆ : S ⊗ U ⟶ R}
    (e : (a₁ ⊗ₘ a₂) ≫ a₃ = tensorμ W X Y Z ≫ (a₄ ⊗ₘ a₅) ≫ a₆) {u₁ u₂ u₃ u₄ u₅ u₆ : B} {g h : A}
    (h₁ : label a₁ = u₁) (h₂ : label a₂ = u₂) (h₃ : label a₃ = u₃) (h₄ : label a₄ = u₄)
    (h₅ : label a₅ = u₅) (h₆ : label a₆ = u₆) (hX : X.deg = g) (hY : Y.deg = h) :
    u₁ + u₂ + u₃ = b g h + (u₄ + u₅ + u₆) := by
  have e' := congrArg label e
  simpa only [label_comp, label_tensorHom, label_tensorμ, h₁, h₂, h₃, h₄, h₅, h₆, hX, hY] using e'

end Labelled

end HigherFusion
