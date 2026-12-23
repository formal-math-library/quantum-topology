/-
Transport of bimodule category structures whose actions are part of the structure.
-/
import Canon.Published3.ModuleCategory.TransportBimodule
import Canon.TensorCat.Bimodule
import Canon.TensorCat.BimoduleStructure

/-!
# Transport of bimodule category structures

A bimodule category is given by two actions and the middle associativity isomorphisms, either with
the actions as parameters, `MonoidalCategory.BimoduleAction`, or as one structure,
`TensorCat.BimoduleStructure`.  The two triangles with the unit isomorphisms, which are laws of the
first, follow from the pentagons.

## Main definitions

* `Published3.BimoduleStructure.toBimoduleAction`: from the structure to the class.
* `Published3.BimoduleStructure.transport`: the transport along an equivalence of categories.
* `Published3.BimoduleStructure.toBimoduleCategory`: the class `TensorCat.BimoduleCategory`.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction

namespace Published3.BimoduleStructure

variable {A B : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [Category.{v₁} B]
  [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M] {N : Type u₃} [Category.{v₃} N]

section Triangles

variable [MonoidalLeftAction A M] [MonoidalRightAction B M]
  {mid : ∀ (a : A) (m : M) (b : B), (a ⊙ₗ m) ⊙ᵣ b ≅ a ⊙ₗ (m ⊙ᵣ b)}
  (nat : ∀ {a a' : A} {m m' : M} {b b' : B} (f : a ⟶ a') (g : m ⟶ m') (h : b ⟶ b'),
    ((f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ (mid a' m' b').hom = (mid a m b).hom ≫ (f ⊙ₗₘ (g ⊙ᵣₘ h)))

include nat

/-- Naturality of the middle associativity isomorphisms in the object of `A`. -/
theorem naturality_left {a a' : A} (f : a ⟶ a') (m : M) (b : B) :
    (f ⊵ₗ m) ⊵ᵣ b ≫ (mid a' m b).hom = (mid a m b).hom ≫ f ⊵ₗ (m ⊙ᵣ b) := by
  simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
    nat f (𝟙 m) (𝟙 b)

/-- Naturality of the middle associativity isomorphisms in the object of `M`. -/
theorem naturality_mid (a : A) {m m' : M} (g : m ⟶ m') (b : B) :
    (a ⊴ₗ g) ⊵ᵣ b ≫ (mid a m' b).hom = (mid a m b).hom ≫ a ⊴ₗ (g ⊵ᵣ b) := by
  simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
    nat (𝟙 a) g (𝟙 b)

/-- Naturality of the middle associativity isomorphisms in the object of `B`. -/
theorem naturality_right (a : A) (m : M) {b b' : B} (h : b ⟶ b') :
    (a ⊙ₗ m) ⊴ᵣ h ≫ (mid a m b').hom = (mid a m b).hom ≫ a ⊴ₗ (m ⊴ᵣ h) := by
  simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
    nat (𝟙 a) (𝟙 m) h

/-- The triangle with the unit of `A` follows from the pentagon with two objects of `A`. -/
theorem triangle_left
    (pent : ∀ (a a' : A) (m : M) (b : B),
      (αₗ a a' m).hom ⊵ᵣ b ≫ (mid a (a' ⊙ₗ m) b).hom ≫ a ⊴ₗ (mid a' m b).hom =
        (mid (a ⊗ a') m b).hom ≫ (αₗ a a' (m ⊙ᵣ b)).hom) (m : M) (b : B) :
    (mid (𝟙_ A) m b).hom ≫ (λₗ (m ⊙ᵣ b)).hom = (λₗ m).hom ⊵ᵣ b := by
  have key : 𝟙_ A ⊴ₗ ((mid (𝟙_ A) m b).hom ≫ (λₗ (m ⊙ᵣ b)).hom) =
      𝟙_ A ⊴ₗ ((λₗ m).hom ⊵ᵣ b) := by
    rw [← cancel_epi (mid (𝟙_ A) (𝟙_ A ⊙ₗ m) b).hom,
      ← cancel_epi ((αₗ (𝟙_ A) (𝟙_ A) m).hom ⊵ᵣ b), MonoidalLeftAction.actionHomRight_comp,
      reassoc_of% pent, ← naturality_mid nat, ← MonoidalLeftAction.rightUnitor_actionHom,
      ← naturality_left nat, MonoidalLeftAction.rightUnitor_actionHom,
      MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [← cancel_epi (λₗ[A] ((𝟙_ A ⊙ₗ m) ⊙ᵣ b)).hom,
    MonoidalLeftAction.actionUnitIso_hom_naturality, key,
    ← MonoidalLeftAction.actionUnitIso_hom_naturality]

/-- The triangle with the unit of `B` follows from the pentagon with two objects of `B`. -/
theorem triangle_right
    (pent : ∀ (a : A) (m : M) (b b' : B),
      (mid a m (b ⊗ b')).hom ≫ a ⊴ₗ (αᵣ m b b').hom =
        (αᵣ (a ⊙ₗ m) b b').hom ≫ (mid a m b).hom ⊵ᵣ b' ≫ (mid a (m ⊙ᵣ b) b').hom)
    (a : A) (m : M) : (mid a m (𝟙_ B)).hom ≫ a ⊴ₗ (ρᵣ m).hom = (ρᵣ (a ⊙ₗ m)).hom := by
  have key : ((mid a m (𝟙_ B)).hom ≫ a ⊴ₗ (ρᵣ m).hom) ⊵ᵣ 𝟙_ B =
      (ρᵣ (a ⊙ₗ m)).hom ⊵ᵣ 𝟙_ B := by
    rw [← cancel_epi (αᵣ (a ⊙ₗ m) (𝟙_ B) (𝟙_ B)).hom, ← cancel_mono (mid a m (𝟙_ B)).hom,
      Category.assoc, Category.assoc, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
      naturality_mid nat, ← reassoc_of% pent, ← MonoidalLeftAction.actionHomRight_comp,
      ← MonoidalRightAction.actionHom_leftUnitor, ← naturality_right nat,
      MonoidalRightAction.actionHom_leftUnitor, Category.assoc]
  rw [← cancel_epi (ρᵣ[B] ((a ⊙ₗ m) ⊙ᵣ 𝟙_ B)).hom,
    MonoidalRightAction.actionUnitIso_hom_naturality, key,
    ← MonoidalRightAction.actionUnitIso_hom_naturality]

end Triangles

/-- A bimodule category structure as an instance of the class for its two actions. -/
@[instance_reducible]
def toBimoduleAction (S : TensorCat.BimoduleStructure A B M) :
    @BimoduleAction A B M _ _ _ _ _ S.leftAction S.rightAction :=
  letI := S.leftAction
  letI := S.rightAction
  { middleAssoc := S.middle
    middleAssoc_naturality_left := naturality_left S.middle_hom_naturality
    middleAssoc_naturality_mid := naturality_mid S.middle_hom_naturality
    middleAssoc_naturality_right := naturality_right S.middle_hom_naturality
    pentagon_left := fun a a' m b => (S.pentagon_left a a' m b).symm
    pentagon_right := S.pentagon_right
    triangle_left := triangle_left S.middle_hom_naturality S.pentagon_left
    triangle_right := triangle_right S.middle_hom_naturality S.pentagon_right }

variable (A B M) in
/-- The bimodule category structure of two actions and an instance of the class for them. -/
def ofBimoduleAction [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleAction A B M] :
    TensorCat.BimoduleStructure A B M where
  middle := BimoduleAction.middleAssoc
  middle_hom_naturality {a a' m m' b b'} f g h := by
    rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
      MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def,
      MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc,
      BimoduleAction.middleAssoc_naturality_right,
      reassoc_of% BimoduleAction.middleAssoc_naturality_mid a' g b,
      reassoc_of% BimoduleAction.middleAssoc_naturality_left f m b,
      MonoidalLeftAction.actionHomRight_comp]
  pentagon_left a a' m b := (BimoduleAction.pentagon_left a a' m b).symm
  pentagon_right := BimoduleAction.pentagon_right

/-- The transport of a bimodule category structure along an equivalence of categories. -/
def transport (S : TensorCat.BimoduleStructure A B M) (e : M ≌ N) :
    TensorCat.BimoduleStructure A B N :=
  letI := S.leftAction
  letI := S.rightAction
  letI := toBimoduleAction S
  letI := transportLeftAction (A := A) e
  letI := transportRightAction (B := B) e
  letI := transportBimodule (A := A) (B := B) e
  ofBimoduleAction A B N

/-- A bimodule category structure as an instance of the class `TensorCat.BimoduleCategory`, in which
the three categories lie in the same universes. -/
@[instance_reducible]
def toBimoduleCategory {A B M : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [Category.{v₁} B]
    [MonoidalCategory B] [Category.{v₁} M] (S : TensorCat.BimoduleStructure A B M) :
    @TensorCat.BimoduleCategory A _ _ B _ _ M _ S.leftAction S.rightAction :=
  letI := S.leftAction
  letI := S.rightAction
  { middleAssocIso := S.middle
    middleAssocIso_hom_naturality := S.middle_hom_naturality
    pentagon_left := S.pentagon_left
    pentagon_right := S.pentagon_right
    triangle_left := triangle_left S.middle_hom_naturality S.pentagon_left
    triangle_right := triangle_right S.middle_hom_naturality S.pentagon_right }

end Published3.BimoduleStructure
