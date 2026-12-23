import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.Lemmas.Bicategory.Presemisimple.ThinZero

/-!
# The zero linear Gray category on one object

The linear 2-category with one object, one 1-morphism and one 2-morphism is a linear Gray
category on one object with semisimple categories of 2-morphisms, adjoints and duals, in which
every 1-morphism is zero.

## Main definitions

* `HigherFusion.ZeroModel.grayCat`: the zero linear Gray category.
-/

universe w

open CategoryTheory Bicategory Limits

namespace HigherFusion.ZeroModel

attribute [local instance] LocallyDiscrete.preadditiveHomPUnit LocallyDiscrete.linearHomPUnit

variable (F : Type w) [Field F]

/-- The zero linear 2-category with one object. -/
def twoCat : LinearTwoCat.{w, 0} F where
  Obj := LocallyDiscrete (Discrete PUnit.{1})
  locallyLinear := LocallyDiscrete.locallyLinear_punit F

/-- The zero linear Gray category on one object. -/
def grayCat : LinearGrayCat.{w, 0} F (Fin 1) := by
  have hs : ∀ {a b : twoCat F} (p q : a ⟶ b), Subsingleton (p ⟶ q) :=
    @fun (a b : LocallyDiscrete (Discrete PUnit.{1})) (p q : a ⟶ b) =>
      (inferInstance : Subsingleton (p ⟶ q))
  have h₁ : ∀ a b : twoCat F, Subsingleton (a ⟶ b) :=
    fun (a b : LocallyDiscrete (Discrete PUnit.{1})) =>
      (⟨fun f g => Discrete.ext (Subsingleton.elim f.as g.as)⟩ : Subsingleton (a ⟶ b))
  let Φ : ∀ f : twoCat F → twoCat F, LinearTwoFun (twoCat F) (twoCat F) f :=
    fun f =>
      { map := fun _ _ => 𝟭 _
        linear := fun x y =>
          ⟨inferInstanceAs (𝟭 (x ⟶ y)).Additive, inferInstanceAs ((𝟭 (x ⟶ y)).Linear F)⟩
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl
        map_whiskerLeft := fun _ _ _ _ => (hs _ _).elim _ _
        map_whiskerRight := fun _ _ => (hs _ _).elim _ _ }
  exact
    { hom := fun _ _ => twoCat F
      unit := fun _ => ⟨⟨⟨⟩⟩⟩
      tensor := fun _ _ => ⟨⟨⟨⟩⟩⟩
      tensor_assoc := fun _ _ _ => rfl
      unit_tensor := fun _ => rfl
      tensor_unit := fun _ => rfl
      left := fun _ => Φ _
      right := fun _ => Φ _
      left_unit := fun _ _ => HEq.rfl
      right_unit := fun _ _ => HEq.rfl
      left_tensor := fun _ _ _ _ => HEq.rfl
      right_tensor := fun _ _ _ _ => HEq.rfl
      left_right := fun _ _ _ _ => HEq.rfl
      interchange := fun _ _ =>
        @eqToIso (_ ⟶ _) ((twoCat F).bicategory.homCategory _ _) _ _ ((h₁ _ _).elim _ _)
      interchange_natural_left := fun _ _ => (hs _ _).elim _ _
      interchange_natural_right := fun _ _ _ _ => (hs _ _).elim _ _
      interchange_comp_left := fun _ _ _ => (hs _ _).elim _ _
      interchange_comp_right := fun _ _ _ => (hs _ _).elim _ _
      left_interchange := @fun _ _ _ _ _ _ _ _ _ _ _ => heq_of_eq ((hs _ _).elim _ _)
      right_interchange := @fun _ _ _ _ _ _ _ _ _ _ _ => heq_of_eq ((hs _ _).elim _ _)
      middle_interchange := @fun _ _ _ _ _ _ _ _ _ _ _ => heq_of_eq ((hs _ _).elim _ _) }

/-- Its 1-morphisms are zero. -/
theorem isZero_hom {a b : twoCat F} (f : a ⟶ b) : IsZero f :=
  LocallyDiscrete.isZero_hom (C := Discrete PUnit.{1}) f

/-- The categories of 2-morphisms of a thin linear 2-category are finite semisimple. -/
theorem isFiniteSemisimple_hom (X Y : LocallyDiscrete (Discrete PUnit.{1})) :
    Linear.IsFiniteSemisimple F (X ⟶ Y) := by
  classical
  refine ⟨LocallyDiscrete.isSemisimpleCategory_hom X Y ⟨⟨eqToHom (Subsingleton.elim _ _)⟩⟩,
    fun p q => ?_, ∅, fun T hT => (Simple.not_isZero T (LocallyDiscrete.isZero_hom T)).elim⟩
  have : Subsingleton (p ⟶ q) := ⟨(LocallyDiscrete.isZero_hom p).eq_of_src⟩
  exact Module.Finite.of_finite

/-- Its categories of 2-morphisms are finite semisimple. -/
theorem isFiniteSemisimple (i j : Fin 1) (x y : (grayCat F).hom i j) :
    Linear.IsFiniteSemisimple F (x ⟶ y) :=
  isFiniteSemisimple_hom F x y

/-- Its 1-morphisms have adjoints. -/
theorem hasAdjoints {i j : Fin 1} {x y : (grayCat F).hom i j} (f : x ⟶ y) : HasAdjoints f :=
  let V : (x : LocallyDiscrete (Discrete PUnit.{1})) ⟶ y := f
  LocallyDiscrete.exists_adjunction_punit V

/-- Its object has duals. -/
theorem hasDuals : (grayCat F).HasDuals := by
  intro i j x
  have hob : ∀ a : twoCat F, a = (⟨⟨⟨⟩⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})) :=
    fun (a : LocallyDiscrete (Discrete PUnit.{1})) => rfl
  have h₁ : ∀ a b : twoCat F, Subsingleton (a ⟶ b) :=
    fun (a b : LocallyDiscrete (Discrete PUnit.{1})) =>
      (⟨fun f g => Discrete.ext (Subsingleton.elim f.as g.as)⟩ : Subsingleton (a ⟶ b))
  have h : ∀ {i j : Fin 1} (x : (grayCat F).hom i j) (y : (grayCat F).hom j i),
      (grayCat F).IsDualPair x y := fun x y =>
    ⟨eqToHom ((hob _).trans (hob _).symm), eqToHom ((hob _).trans (hob _).symm),
      ⟨eqToIso ((h₁ _ _).elim _ _)⟩, ⟨eqToIso ((h₁ _ _).elim _ _)⟩⟩
  exact ⟨⟨(⟨⟨⟨⟩⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})), h _ _⟩,
    (⟨⟨⟨⟩⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})), h _ _⟩

end HigherFusion.ZeroModel
