/-
The opposite of a knowledgeable Frobenius object.
-/
import Canon.CategoryTheory.Monoidal.Frobenius.Knowledgeable

/-!
# The opposite of a knowledgeable Frobenius object

Exchanging the factors of the multiplication and of the comultiplication turns a Frobenius object of
a symmetric monoidal category into another one, and a knowledgeable Frobenius object too.

## Main definitions

* `Published3.OpenClosed.oppositeFrobenius`: the opposite Frobenius object.
* `Published3.OpenClosed.opposite`: the opposite knowledgeable Frobenius object.
-/

universe v u

namespace Published3.OpenClosed

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open scoped CategoryTheory.Obj

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]

/-- Three exchanges reverse three factors, whichever pair begins. -/
theorem braid_assoc (X : V) : (β_ X X).hom ▷ X ≫ (β_ (X ⊗ X) X).hom =
    (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (β_ X (X ⊗ X)).hom ≫ (α_ X X X).hom := by
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← cancel_epi (α_ X X X).inv]
  simpa using yang_baxter X X X

/-- Three exchanges reverse three factors, whichever pair ends. -/
theorem braid_coassoc (X : V) : (β_ (X ⊗ X) X).hom ≫ X ◁ (β_ X X).hom =
    (α_ X X X).hom ≫ (β_ X (X ⊗ X)).hom ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom := by
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [Category.assoc]
  rw [← yang_baxter X X X]

/-- Moving the last factor to the front twice. -/
theorem braid_frobenius (X : V) :
    (β_ (X ⊗ X) X).hom ≫ (α_ X X X).inv ≫ (β_ (X ⊗ X) X).hom =
      (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom := by
  have h : X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫
      X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom =
      (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom := by
    have h := congrArg (fun f => f ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom)
      (yang_baxter X X X)
    simp only [Category.assoc] at h
    rw [← h]
    simp [← comp_whiskerRight_assoc]
  rw [braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, h]

/-- Moving the first factor to the end twice. -/
theorem braid_frobenius' (X : V) :
    (β_ X (X ⊗ X)).hom ≫ (α_ X X X).hom ≫ (β_ X (X ⊗ X)).hom =
      X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X := by
  rw [← cancel_mono ((β_ (X ⊗ X) X).hom ≫ (α_ X X X).inv ≫ (β_ (X ⊗ X) X).hom)]
  trans 𝟙 (X ⊗ X ⊗ X)
  · simp only [Category.assoc, SymmetricCategory.symmetry_assoc, Iso.hom_inv_id_assoc,
      SymmetricCategory.symmetry]
  · rw [braid_frobenius]
    simp [← comp_whiskerRight_assoc, ← whiskerLeft_comp]

/-- The Frobenius object with the factors of the multiplication and of the comultiplication
exchanged. -/
@[instance_reducible]
def oppositeFrobenius (X : V) [FrobeniusObj X] : FrobeniusObj X where
  one := η
  mul := (β_ X X).hom ≫ μ
  counit := ε
  comul := Δ ≫ (β_ X X).hom
  one_mul := by
    rw [braiding_naturality_left_assoc, MonObj.mul_one, braiding_rightUnitor]
  mul_one := by
    rw [braiding_naturality_right_assoc, MonObj.one_mul, braiding_leftUnitor]
  mul_assoc := by
    rw [comp_whiskerRight, whiskerLeft_comp]
    simp only [Category.assoc]
    rw [braiding_naturality_left_assoc, braiding_naturality_right_assoc, MonObj.mul_assoc,
      ← Category.assoc, braid_assoc]
    simp only [Category.assoc]
  counit_comul := by
    rw [Category.assoc, ← braiding_naturality_right, ComonObj.comul_counit_assoc,
      braiding_tensorUnit_right]
    simp
  comul_counit := by
    rw [Category.assoc, ← braiding_naturality_left, ComonObj.counit_comul_assoc,
      braiding_tensorUnit_left]
    simp
  comul_assoc := by
    rw [comp_whiskerRight, whiskerLeft_comp]
    simp only [Category.assoc]
    rw [← braiding_naturality_left_assoc, ← braiding_naturality_right_assoc,
      ComonObj.comul_assoc_assoc, braid_coassoc]
  mul_comul := by
    have h : μ[X] ≫ Δ[X] ≫ (β_ X X).hom =
        X ◁ Δ[X] ≫ (α_ X X X).inv ≫ μ[X] ▷ X ≫ (β_ X X).hom := by
      rw [← Category.assoc, FrobeniusObj.mul_comul']
      simp only [Category.assoc]
    rw [comp_whiskerRight, whiskerLeft_comp]
    simp only [Category.assoc]
    rw [h, ← braiding_naturality_left_assoc, braiding_naturality_left,
      reassoc_of% braid_frobenius X]
  mul_comul' := by
    have h : μ[X] ≫ Δ[X] ≫ (β_ X X).hom =
        Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] ≫ (β_ X X).hom := by
      rw [← Category.assoc, FrobeniusObj.mul_comul]
      simp only [Category.assoc]
    rw [comp_whiskerRight, whiskerLeft_comp]
    simp only [Category.assoc]
    rw [h, ← braiding_naturality_right_assoc, braiding_naturality_right,
      reassoc_of% braid_frobenius' X]

section

variable (P : KnowledgeableFrobenius V)

theorem opposite_mul_hom : μ[P.C] ≫ P.ι = (P.ι ⊗ₘ P.ι) ≫ (β_ P.A P.A).hom ≫ μ[P.A] := by
  rw [braiding_naturality_assoc, ← IsMonHom.mul_hom P.ι, IsCommMonObj.mul_comm_assoc]

theorem opposite_knowledge : P.ι ▷ P.A ≫ (β_ P.A P.A).hom ≫ μ[P.A] =
    P.ι ▷ P.A ≫ (β_ P.A P.A).hom ≫ (β_ P.A P.A).hom ≫ μ[P.A] := by
  rw [← IsKnowledgeable.knowledge P.ιStar]
  simp

theorem opposite_duality : P.C ◁ P.ιStar ≫ μ[P.C] ≫ ε[P.C] =
    P.ι ▷ P.A ≫ ((β_ P.A P.A).hom ≫ μ[P.A]) ≫ ε[P.A] := by
  rw [Category.assoc, IsSymmetricFrobeniusObj.braiding_mul_counit]
  exact IsKnowledgeable.duality

theorem opposite_cardy : (Δ[P.A] ≫ (β_ P.A P.A).hom) ≫ (β_ P.A P.A).hom ≫
    (β_ P.A P.A).hom ≫ μ[P.A] = P.ιStar ≫ P.ι := by
  rw [← IsKnowledgeable.cardy (C := P.C)]
  simp

theorem opposite_symm : (β_ P.A P.A).hom ≫ ((β_ P.A P.A).hom ≫ μ[P.A]) ≫ ε[P.A] =
    ((β_ P.A P.A).hom ≫ μ[P.A]) ≫ ε[P.A] := by
  simp [IsSymmetricFrobeniusObj.braiding_mul_counit]

/-- The knowledgeable Frobenius object with the open multiplication and comultiplication read in the
other order. -/
def opposite : KnowledgeableFrobenius V where
  A := P.A
  C := P.C
  frobA := oppositeFrobenius P.A
  symmA := @IsSymmetricFrobeniusObj.mk _ _ _ _ _ (oppositeFrobenius P.A) (opposite_symm P)
  ι := P.ι
  ιStar := P.ιStar
  isKnowledgeable :=
    letI := oppositeFrobenius P.A
    { one_hom := P.isKnowledgeable.one_hom
      mul_hom := opposite_mul_hom P
      knowledge := opposite_knowledge P
      duality := opposite_duality P
      cardy := opposite_cardy P }

end

end Published3.OpenClosed
