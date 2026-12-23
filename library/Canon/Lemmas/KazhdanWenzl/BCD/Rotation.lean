/-
Rotations of endomorphisms of the square of a self-dual object.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Rotations on the endomorphisms of the square of a self-dual object

Let `X` be an object with an exact pairing with itself, with coevaluation `η : 𝟙 ⟶ X ⊗ X` and
evaluation `ε : X ⊗ X ⟶ 𝟙`. Bending the last strand identifies `X ⊗ X ⟶ X ⊗ X` with
`X ⟶ (X ⊗ X) ⊗ X`, so that the endomorphisms `g` of the last two strands act on the
endomorphisms `f` of `X ⊗ X`: this is `TubaWenzl.rot g f`. It is the representation on
`Hom(X, X^⊗3)` that Tuba and Wenzl write as `3 × 3` matrices in their section 6.5, without
a choice of basis.

* `TubaWenzl.rot_comp`, `TubaWenzl.rot_id`: `g ↦ rot g` reverses composition.
* `TubaWenzl.rot_comp_coevaluation_evaluation`: `rot (ε ≫ η) f` is the partial trace of `f`,
  tensored with `X`.
* `TubaWenzl.rot_braiding_braiding`, `TubaWenzl.rot_braiding_cupcap`: in a braided category the
  rotation by the braiding `c` takes `c` to `ε ≫ η` and `ε ≫ η` to `c⁻¹`.
* `TubaWenzl.rotₗ`: the rotation as a bilinear map.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory

universe w v u

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} [ExactPairing X X]

variable (X) in
/-- The composite `ε ≫ η` of the evaluation and the coevaluation of `X`. -/
def cupcap : X ⊗ X ⟶ X ⊗ X := ε_ X X ≫ η_ X X

/-- A morphism `X ⟶ (X ⊗ X) ⊗ X` with its last strand bent down. -/
def bend (h : X ⟶ (X ⊗ X) ⊗ X) : X ⊗ X ⟶ X ⊗ X :=
  h ▷ X ≫ (α_ _ _ _).hom ≫ (X ⊗ X) ◁ ε_ X X ≫ (ρ_ _).hom

/-- An endomorphism of `X ⊗ X` with its last source strand bent up. -/
def unbend (f : X ⊗ X ⟶ X ⊗ X) : X ⟶ (X ⊗ X) ⊗ X :=
  (ρ_ X).inv ≫ X ◁ η_ X X ≫ (α_ X X X).inv ≫ f ▷ X

/-- The action of an endomorphism `g` of the last two of three strands on an endomorphism `f`
of `X ⊗ X`, through bending of the last strand. -/
def rot (g f : X ⊗ X ⟶ X ⊗ X) : X ⊗ X ⟶ X ⊗ X :=
  bend (unbend f ≫ (α_ X X X).hom ≫ X ◁ g ≫ (α_ X X X).inv)

/-- The partial trace over the last strand of an endomorphism of `X ⊗ X`. -/
def contraction (f : X ⊗ X ⟶ X ⊗ X) : X ⟶ X :=
  unbend f ≫ (α_ X X X).hom ≫ X ◁ ε_ X X ≫ (ρ_ X).hom

/-- Bending up and then down gives back an endomorphism of `X ⊗ X`. -/
theorem bend_unbend (f : X ⊗ X ⟶ X ⊗ X) : bend (unbend f) = f := by
  calc bend (unbend f)
      = 𝟙 _ ⊗≫ X ◁ (η_ X X) ▷ X ⊗≫
          (f ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ ε_ X X) ⊗≫ 𝟙 _ := by
        simp only [bend, unbend]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ X X) ▷ X ⊗≫
          ((X ⊗ X) ◁ ε_ X X ≫ f ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ X ◁ (η_ X X ▷ X ⊗≫ X ◁ ε_ X X) ⊗≫ f ⊗≫ 𝟙 _ := by monoidal
    _ = f := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- Bending down and then up gives back a morphism `X ⟶ (X ⊗ X) ⊗ X`. -/
theorem unbend_bend (h : X ⟶ (X ⊗ X) ⊗ X) : unbend (bend h) = h := by
  calc unbend (bend h)
      = 𝟙 _ ⊗≫ (X ◁ η_ X X ≫ h ▷ (X ⊗ X)) ⊗≫ (X ⊗ X) ◁ ε_ X X ▷ X ⊗≫ 𝟙 _ := by
        simp only [bend, unbend]; monoidal
    _ = 𝟙 _ ⊗≫ (h ▷ 𝟙_ C ≫ ((X ⊗ X) ⊗ X) ◁ η_ X X) ⊗≫ (X ⊗ X) ◁ ε_ X X ▷ X ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ h ⊗≫ (X ⊗ X) ◁ (X ◁ η_ X X ⊗≫ ε_ X X ▷ X) ⊗≫ 𝟙 _ := by monoidal
    _ = h := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- The rotation by the identity is the identity map. -/
theorem rot_id (f : X ⊗ X ⟶ X ⊗ X) : rot (𝟙 _) f = f := by
  rw [rot, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id, bend_unbend]

/-- Rotation reverses composition. -/
theorem rot_comp (g h f : X ⊗ X ⟶ X ⊗ X) : rot g (rot h f) = rot (h ≫ g) f := by
  rw [rot, rot, unbend_bend, rot, whiskerLeft_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Bending a composite after `g` on the source puts `g` on the first strand. -/
theorem bend_comp (g : X ⟶ X) (h : X ⟶ (X ⊗ X) ⊗ X) : bend (g ≫ h) = g ▷ X ≫ bend h := by
  simp only [bend, comp_whiskerRight, Category.assoc]

/-- Bending the coevaluation next to a strand gives the cup-cap. -/
theorem bend_coevaluation : bend ((λ_ X).inv ≫ η_ X X ▷ X) = cupcap X := by
  calc bend ((λ_ X).inv ≫ η_ X X ▷ X)
      = 𝟙 _ ⊗≫ (η_ X X ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ ε_ X X) ⊗≫ 𝟙 _ := by
        simp only [bend]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ ε_ X X ≫ η_ X X ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = cupcap X := by simp only [cupcap]; monoidal

/-- Bending up the cup-cap gives the coevaluation next to a strand. -/
theorem unbend_cupcap : unbend (cupcap X) = (λ_ X).inv ≫ η_ X X ▷ X := by
  simp only [unbend, cupcap, comp_whiskerRight]
  rw [ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id_assoc]

/-- Rotation by `ε ≫ η` is the partial trace, tensored with `X`. -/
theorem rot_comp_coevaluation_evaluation (f : X ⊗ X ⟶ X ⊗ X) :
    rot (cupcap X) f = contraction f ▷ X := by
  have e : unbend f ≫ (α_ X X X).hom ≫ X ◁ cupcap X ≫ (α_ X X X).inv =
      contraction f ≫ unbend (𝟙 _) := by
    simp only [contraction, unbend, cupcap, whiskerLeft_comp, id_whiskerRight, Category.comp_id,
      Category.assoc, Iso.hom_inv_id_assoc]
  rw [rot, e, bend_comp, bend_unbend, Category.comp_id]

/-- The partial trace of the cup-cap is the identity of `X`. -/
theorem contraction_cupcap : contraction (cupcap X) = 𝟙 X := by
  rw [contraction, unbend_cupcap, Category.assoc, ExactPairing.evaluation_coevaluation_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- The cup-cap rotated by the cup-cap is the identity of `X ⊗ X`. -/
theorem rot_cupcap_cupcap : rot (cupcap X) (cupcap X) = 𝟙 _ := by
  rw [rot_comp_coevaluation_evaluation, contraction_cupcap, id_whiskerRight]

end Monoidal

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}
  [ExactPairing X X]

/-- Rotation by the braiding takes the braiding to `ε ≫ η`. -/
theorem rot_braiding_braiding : rot (β_ X X).hom (β_ X X).hom = cupcap X := by
  have n := BraidedCategory.braiding_naturality_right X (η_ X X)
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at n
  have e : unbend (β_ X X).hom ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv =
      (λ_ X).inv ≫ η_ X X ▷ X := by
    simp only [unbend, Category.assoc]
    rw [n]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [rot, e, bend_coevaluation]

/-- Rotation by the braiding takes `ε ≫ η` to the inverse braiding. -/
theorem rot_braiding_cupcap : rot (β_ X X).hom (cupcap X) = (β_ X X).inv := by
  have n := BraidedCategory.braiding_naturality_left (η_ X X) X
  rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at n
  have e : ((λ_ X).inv ≫ η_ X X ▷ X) ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv =
      unbend (β_ X X).inv := by
    rw [← cancel_mono ((β_ X X).hom ▷ X), ← cancel_mono (α_ X X X).hom]
    simp only [Category.assoc]
    rw [n]
    simp only [unbend, Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [rot, unbend_cupcap, e, bend_unbend]

/-- The braiding is the rotation of `ε ≫ η` by the inverse braiding. -/
theorem rot_braiding_inv_cupcap : rot (β_ X X).inv (cupcap X) = (β_ X X).hom := by
  conv_lhs => rw [← rot_braiding_braiding]
  rw [rot_comp, Iso.hom_inv_id, rot_id]

/-- The square of the braiding rotates the braiding to the inverse braiding. -/
theorem rot_braiding_comp_braiding :
    rot ((β_ X X).hom ≫ (β_ X X).hom) (β_ X X).hom = (β_ X X).inv := by
  rw [← rot_comp, rot_braiding_braiding, rot_braiding_cupcap]

end Braided

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (X : C) [ExactPairing X X]

/-- Rotation as a bilinear map. -/
def rotₗ : (X ⊗ X ⟶ X ⊗ X) →ₗ[k] (X ⊗ X ⟶ X ⊗ X) →ₗ[k] (X ⊗ X ⟶ X ⊗ X) :=
  LinearMap.mk₂ k rot
    (fun g g' f => by
      simp only [rot, bend, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add,
        Preadditive.add_comp,
        MonoidalPreadditive.add_whiskerRight])
    (fun s g f => by
      simp only [rot, bend, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp,
        MonoidalLinear.smul_whiskerRight])
    (fun g f f' => by
      simp only [rot, bend, unbend, MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add,
        Preadditive.add_comp])
    (fun s g f => by
      simp only [rot, bend, unbend, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
        Linear.smul_comp])

/-- The bilinear map `rotₗ` is the rotation. -/
@[simp]
theorem rotₗ_apply (g f : X ⊗ X ⟶ X ⊗ X) : rotₗ k X g f = rot g f := rfl

variable {k X}

/-- If `g` multiplies the coevaluation by `l`, so does the rotation by `g` with the identity. -/
theorem rot_id_right {g : X ⊗ X ⟶ X ⊗ X} {l : k} (h : η_ X X ≫ g = l • η_ X X) :
    rot g (𝟙 _) = l • 𝟙 _ := by
  have e : unbend (𝟙 (X ⊗ X)) ≫ (α_ X X X).hom ≫ X ◁ g ≫ (α_ X X X).inv =
      l • unbend (𝟙 (X ⊗ X)) := by
    simp only [unbend, id_whiskerRight, Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp_assoc, h, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul]
  rw [rot, e, bend, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
  exact congrArg (l • ·) (bend_unbend (𝟙 (X ⊗ X)))

end Linear

end TubaWenzl
