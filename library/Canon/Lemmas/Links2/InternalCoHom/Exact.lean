/-
Internal co-Homs are right exact and linear in each variable.
-/
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.TensorCat.ActionAdjunctionRight
import Canon.Published2.ModuleCategory.InternalCoHom.NatIso
import Canon.TensorCat.LinearFunctor
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Exactness of internal co-Homs

Let a monoidal category `B` act on `M` from the right.

* `Published2.InternalCoHom.isRightExactBilinear_bifunctor`: for an action that is linear in each
  variable, and when every object of `B` has a left dual, internal co-Homs are right exact and
  linear in each variable.
-/

namespace Published2.InternalCoHom

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Opposite TensorCat

universe w v u

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {M : Type u} [Category.{v} M]
  [MonoidalRightAction B M]

/-- The functor `op X ↦ ⟨X, Y⟩` has a right adjoint, `Z ↦ op (Y ⊙ᵣ ᘁZ)`. -/
private theorem isLeftAdjoint_flip [LeftRigidCategory B] (h : ∀ X Y : M, InternalCoHom B X Y)
    (Y : M) : ((bifunctor h).flip.obj Y).IsLeftAdjoint :=
  (Adjunction.adjunctionOfEquivRight (F := (bifunctor h).flip.obj Y)
    (G_obj := fun Z => op (Y ⊙ᵣ (ᘁZ : B)))
    (fun X Z => ((h X.unop Y).homEquiv Z).trans
      (((actionRightAdjunction M (ᘁZ : B) Z).homEquiv Y X.unop).symm.trans
        (opEquiv X (op (Y ⊙ᵣ (ᘁZ : B)))).symm)) fun _ X Z f g =>
          congrArg Quiver.Hom.op ((congrArg _ (homEquiv_map_comp _ _ f.unop g)).trans
            ((actionRightAdjunction M (ᘁZ : B) Z).homEquiv_naturality_right_symm
              ((h X.unop Y).homEquiv Z g) f.unop))).isLeftAdjoint

section Linear

variable (k : Type w) [Field k] [Preadditive B] [Linear k B] [Preadditive M] [Linear k M]

private theorem map_linear_right {X Y Y' : M} [(actionLeft B X).Additive]
    [(actionLeft B X).Linear k] (h : InternalCoHom B X Y) (h' : InternalCoHom B X Y') :
    (∀ f f' : Y ⟶ Y', map h h' (𝟙 X) (f + f') = map h h' (𝟙 X) f + map h h' (𝟙 X) f') ∧
      ∀ (r : k) (f : Y ⟶ Y'), map h h' (𝟙 X) (r • f) = r • map h h' (𝟙 X) f := by
  have l_add {Z Z' : B} (f g : Z ⟶ Z') : X ⊴ᵣ (f + g) = X ⊴ᵣ f + X ⊴ᵣ g :=
    (actionLeft B X).map_add
  have l_smul {Z Z' : B} (r : k) (f : Z ⟶ Z') : X ⊴ᵣ (r • f) = r • X ⊴ᵣ f :=
    (actionLeft B X).map_smul r f
  exact ⟨fun f f' => h.hom_ext (by simp [l_add]), fun r f => h.hom_ext (by simp [l_smul])⟩

private theorem map_linear_left {X X' Y : M} [(actionLeft B X').Additive]
    [(actionLeft B X').Linear k] [∀ Z : B, (actionRight M Z).Additive]
    [∀ Z : B, (actionRight M Z).Linear k] (h : InternalCoHom B X' Y) (h' : InternalCoHom B X Y) :
    (∀ g g' : X ⟶ X', map h h' (g + g') (𝟙 Y) = map h h' g (𝟙 Y) + map h h' g' (𝟙 Y)) ∧
      ∀ (r : k) (g : X ⟶ X'), map h h' (r • g) (𝟙 Y) = r • map h h' g (𝟙 Y) := by
  have l_add {Z Z' : B} (f g : Z ⟶ Z') : X' ⊴ᵣ (f + g) = X' ⊴ᵣ f + X' ⊴ᵣ g :=
    (actionLeft B X').map_add
  have l_smul {Z Z' : B} (r : k) (f : Z ⟶ Z') : X' ⊴ᵣ (r • f) = r • X' ⊴ᵣ f :=
    (actionLeft B X').map_smul r f
  have r_add (Z : B) (f g : X ⟶ X') : (f + g) ⊵ᵣ Z = f ⊵ᵣ Z + g ⊵ᵣ Z :=
    (actionRight M Z).map_add
  have r_smul (Z : B) (r : k) (f : X ⟶ X') : (r • f) ⊵ᵣ Z = r • f ⊵ᵣ Z :=
    (actionRight M Z).map_smul r f
  exact ⟨fun f f' => h.hom_ext (by simp [l_add, r_add]),
    fun r f => h.hom_ext (by simp [l_smul, r_smul])⟩

attribute [local instance] Linear.opLinear in
/-- For a right action that is right exact and linear in each variable, and when every object of `B`
has a left dual, internal co-Homs are right exact and linear in each variable. -/
theorem isRightExactBilinear_bifunctor [LeftRigidCategory B] (h : ∀ X Y : M, InternalCoHom B X Y)
    (hB : IsRightExactBilinear k (curriedAction B M)) :
    IsRightExactBilinear k (bifunctor h) := by
  have (X : M) : (actionLeft B X).Additive := (hB.2 X).1
  have (X : M) : (actionLeft B X).Linear k := (hB.2 X).2.1
  have (Z : B) : (actionRight M Z).Additive := (hB.1 Z).1
  have (Z : B) : (actionRight M Z).Linear k := (hB.1 Z).2.1
  refine ⟨fun X => ⟨⟨(map_linear_right k _ _).1 _ _⟩,
      ⟨fun f r => (map_linear_right k _ _).2 r f⟩, ?_⟩,
    fun Y => ⟨⟨(map_linear_left k _ _).1 _ _⟩,
      ⟨fun f r => (map_linear_left k _ _).2 r f.unop⟩, ?_⟩⟩
  · have := (adjunction h X.unop).leftAdjoint_preservesColimits
    exact inferInstance
  · have := isLeftAdjoint_flip h Y
    exact inferInstance

end Linear

end Published2.InternalCoHom
