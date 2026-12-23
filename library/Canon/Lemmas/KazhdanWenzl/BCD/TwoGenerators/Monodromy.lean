/-
Double braidings of an object with a self-dual object and with its tensor square.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.CrossingData
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Monodromy

/-!
# The monodromy of an object with a generating object

* `TubaWenzl.monodromy`: the double braiding of two objects.
* `TubaWenzl.monodromy_tensor_self`, `TubaWenzl.monodromy_square`: the double braidings of `V ⊗ X`
  with `X` and of `V` with `X ⊗ X`.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory BraidedCategory KazhdanWenzl

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The double braiding of two objects. -/
def monodromy (V X : C) : V ⊗ X ⟶ V ⊗ X :=
  (β_ V X).hom ≫ (β_ X V).hom

/-- The double braiding is natural in the first object. -/
@[reassoc]
theorem monodromy_naturality_left {V W : C} (f : V ⟶ W) (X : C) :
    f ▷ X ≫ monodromy W X = monodromy V X ≫ f ▷ X := by
  rw [monodromy, monodromy, braiding_naturality_left_assoc, braiding_naturality_right,
    Category.assoc]

/-- The double braiding is natural in the second object. -/
@[reassoc]
theorem monodromy_naturality_right {X Y : C} (V : C) (f : X ⟶ Y) :
    V ◁ f ≫ monodromy V Y = monodromy V X ≫ V ◁ f := by
  rw [monodromy, monodromy, braiding_naturality_right_assoc, braiding_naturality_left,
    Category.assoc]

/-- The double braiding with an object isomorphic to the unit is trivial. -/
theorem monodromy_eq_id_of_iso {V : C} (e : V ≅ 𝟙_ C) (X : C) : monodromy V X = 𝟙 _ := by
  have h := monodromy_naturality_left e.hom X
  rw [show monodromy (𝟙_ C) X = 𝟙 _ by simp [monodromy], Category.comp_id] at h
  exact (cancel_mono (e.hom ▷ X)).1 (by rw [← h, Category.id_comp])

/-- The double braiding of `V ⊗ X` with `X`. -/
theorem monodromy_tensor_self (V X : C) :
    monodromy (V ⊗ X) X =
      lastTwo (β_ X X).hom V ≫ monodromy V X ▷ X ≫ lastTwo (β_ X X).hom V :=
  monodromy_tensor V X

/-- The double braiding of `V` with `X ⊗ X`, up to the braiding of the two copies of `X`. -/
theorem monodromy_square (V X : C) :
    (α_ V X X).hom ≫ monodromy V (X ⊗ X) ≫ (α_ V X X).inv ≫ lastTwo (β_ X X).hom V =
      monodromy V X ▷ X ≫ lastTwo (β_ X X).hom V ≫ monodromy V X ▷ X := by
  have h : (β_ X V).hom ▷ X ≫ lastTwo (β_ X X).hom V ≫ (β_ V X).hom ▷ X =
      (α_ X V X).hom ≫ X ◁ (β_ V X).hom ≫ (α_ X X V).inv ≫ (β_ X X).hom ▷ V ≫ (α_ X X V).hom ≫
        X ◁ (β_ X V).hom ≫ (α_ X V X).inv := by
    rw [← cancel_epi (α_ X V X).inv, ← cancel_mono (α_ X V X).hom]
    simpa [lastTwo] using yang_baxter X V X
  have n := braiding_naturality_left (β_ X X).hom V
  simp only [monodromy, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h, lastTwo, Iso.inv_hom_id_assoc, ← reassoc_of% n]
  simp

/-- The quadratic equation of the braiding of a self-dual object on the last two factors. -/
theorem lastTwo_braiding_sq {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {X : C} [ExactPairing X X] {a b c δ : k}
    (h : SelfDual.CrossingData X a b c δ) (V : C) :
    lastTwo (β_ X X).hom V ≫ lastTwo (β_ X X).hom V = (a + b) • lastTwo (β_ X X).hom V -
      (a * b) • 𝟙 _ + (c * (a * b) * (a + b)) • lastTwo (cupcap X) V := by
  have e := congrArg (lastTwoAlgHom k X V) h.quadratic
  rw [← lastTwo_comp, ← lastTwo_id X V]
  refine e.trans ?_
  refine (map_add _ _ _).trans (congrArg₂ _ ((map_sub _ _ _).trans ?_) (map_smul _ _ _))
  exact congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _)

end TubaWenzl
