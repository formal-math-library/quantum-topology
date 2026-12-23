/-
The last axiom of a BP Hopf algebra follows from the others.
-/
import Canon.Lemmas.HandleCalculus.BPHopf.Crossing

/-!
# The last axiom of BP Hopf algebras

The axiom `(r9)` expresses the crossing by the inverse crossing between two monodromies.  It follows
from the other axioms.  In the braided square `X ⊗ X`, a monoid, the crossing is the product of the
second factor with the first, and the monodromy of the copairing `w` is the product of the first
factor, `w` and the second.  By `(r8)` the opposite coproduct followed by the monodromy is the
coproduct multiplied by `w`, from either side.  So the inverse crossing between two monodromies and
the product of `w`, the second factor, the first factor and `w` agree after a multiplication by the
opposite coproduct from both sides, which can be undone; and the antipode cancels the two `w`.

## Main results

* `HandleCalculus.BP.monodromy_braiding_monodromy`: the inverse crossing between two monodromies.
* `HandleCalculus.BP.braidingComposite_eq_braiding`: the last axiom follows from the others.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.BP

open CategoryTheory.BPHopfObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Monoid

variable {A Y Z W : C} [MonObj A]

/-- The product of two generalised elements. -/
def elemMul (f : Y ⟶ A) (g : Z ⟶ A) : Y ⊗ Z ⟶ A := (f ⊗ₘ g) ≫ μ[A]

/-- The product of generalised elements is associative. -/
theorem elemMul_assoc (f : Y ⟶ A) (g : Z ⟶ A) (h : W ⟶ A) :
    elemMul (elemMul f g) h = (α_ Y Z W).hom ≫ elemMul f (elemMul g h) := by
  have e : ((f ⊗ₘ g) ≫ μ[A] ⊗ₘ h) = ((f ⊗ₘ g) ⊗ₘ h) ≫ μ[A] ▷ A := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have e' : (f ⊗ₘ (g ⊗ₘ h) ≫ μ[A]) = (f ⊗ₘ g ⊗ₘ h) ≫ A ◁ μ[A] := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [elemMul, elemMul, elemMul, elemMul, e, e', Category.assoc, MonObj.mul_assoc,
    associator_naturality_assoc, Category.assoc]

/-- A morphism before the first factor of a product. -/
theorem whiskerRight_elemMul {Y' : C} (p : Y' ⟶ Y) (f : Y ⟶ A) (g : Z ⟶ A) :
    p ▷ Z ≫ elemMul f g = elemMul (p ≫ f) g := by
  simp [elemMul, tensorHom_def]

/-- A morphism before the second factor of a product. -/
theorem whiskerLeft_elemMul {Z' : C} (q : Z' ⟶ Z) (f : Y ⟶ A) (g : Z ⟶ A) :
    Y ◁ q ≫ elemMul f g = elemMul f (q ≫ g) := by
  simp [elemMul, tensorHom_def']

/-- The unit multiplies trivially from the left. -/
theorem one_elemMul (f : Y ⟶ A) : elemMul η[A] f = (λ_ Y).hom ≫ f := by
  simp [elemMul, tensorHom_def']

/-- The unit multiplies trivially from the right. -/
theorem elemMul_one (f : Y ⟶ A) : elemMul f η[A] = (ρ_ Y).hom ≫ f := by
  simp [elemMul, tensorHom_def]

/-- Multiplication by an element from the left. -/
def mulLeft (w : 𝟙_ C ⟶ A) : A ⟶ A := (λ_ A).inv ≫ elemMul w (𝟙 A)

/-- Multiplication by an element from the right. -/
def mulRight (w : 𝟙_ C ⟶ A) : A ⟶ A := (ρ_ A).inv ≫ elemMul (𝟙 A) w

/-- Multiplication by an element from the left is a product. -/
theorem comp_mulLeft (f : Y ⟶ A) (w : 𝟙_ C ⟶ A) : f ≫ mulLeft w = (λ_ Y).inv ≫ elemMul w f := by
  rw [mulLeft, leftUnitor_inv_naturality_assoc, whiskerLeft_elemMul, Category.comp_id]

/-- Multiplication by an element from the right is a product. -/
theorem comp_mulRight (f : Y ⟶ A) (w : 𝟙_ C ⟶ A) : f ≫ mulRight w = (ρ_ Y).inv ≫ elemMul f w := by
  rw [mulRight, rightUnitor_inv_naturality_assoc, whiskerRight_elemMul, Category.comp_id]

/-- An element multiplies a product from the left through its first factor. -/
theorem elemMul_mulLeft (f : Y ⟶ A) (g : Z ⟶ A) (w : 𝟙_ C ⟶ A) :
    elemMul f g ≫ mulLeft w = elemMul (f ≫ mulLeft w) g := by
  rw [comp_mulLeft, comp_mulLeft, ← whiskerRight_elemMul, elemMul_assoc]
  simp

/-- An element multiplies a product from the right through its second factor. -/
theorem elemMul_mulRight (f : Y ⟶ A) (g : Z ⟶ A) (w : 𝟙_ C ⟶ A) :
    elemMul f g ≫ mulRight w = elemMul f (g ≫ mulRight w) := by
  rw [comp_mulRight, comp_mulRight, ← whiskerLeft_elemMul, elemMul_assoc]
  simp

/-- An element between two factors belongs to either. -/
theorem mulRight_elemMul (f : Y ⟶ A) (g : Z ⟶ A) (w : 𝟙_ C ⟶ A) :
    elemMul (f ≫ mulRight w) g = elemMul f (g ≫ mulLeft w) := by
  rw [comp_mulRight, comp_mulLeft, ← whiskerRight_elemMul, ← whiskerLeft_elemMul, elemMul_assoc]
  simp

end Monoid

section Square

variable [BraidedCategory C] {X Y Z : C}

section

variable [MonObj X]

variable (X) in
/-- The first factor of the square. -/
def inl : X ⟶ X ⊗ X := (ρ_ X).inv ≫ X ◁ η[X]

variable (X) in
/-- The second factor of the square. -/
def inr : X ⟶ X ⊗ X := (λ_ X).inv ≫ η[X] ▷ X

/-- The first factor multiplies the first strand from the left. -/
theorem inl_elemMul (f : Y ⟶ X ⊗ X) : elemMul (inl X) f = X ◁ f ≫ (α_ X X X).inv ≫ μ[X] ▷ X := by
  rw [← Category.comp_id f, ← whiskerLeft_elemMul, Category.comp_id]
  congr 1
  calc elemMul (inl X) (𝟙 (X ⊗ X)) =
        𝟙 _ ⊗≫ (X ◁ (η[X] ▷ X ≫ (β_ X X).hom)) ▷ X ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
        simp only [elemMul, inl, MonObj.tensorObj.mul_def, tensorμ, tensorHom_id]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ (η[X] ▷ X ≫ μ[X]) ⊗≫ μ[X] ▷ X := by
        rw [braiding_naturality_left, braiding_tensorUnit_left, tensorHom_def']
        monoidal
    _ = _ := by
        rw [MonObj.one_mul]
        monoidal

/-- The second factor multiplies the second strand from the right. -/
theorem elemMul_inr (f : Y ⟶ X ⊗ X) : elemMul f (inr X) = f ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] := by
  rw [← Category.comp_id f, ← whiskerRight_elemMul, Category.comp_id]
  congr 1
  calc elemMul (𝟙 (X ⊗ X)) (inr X) =
        𝟙 _ ⊗≫ X ◁ (X ◁ η[X] ≫ (β_ X X).hom) ▷ X ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
        simp only [elemMul, inr, MonObj.tensorObj.mul_def, tensorμ, id_tensorHom]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η[X] ≫ μ[X]) ▷ (X ⊗ X) ⊗≫ X ◁ μ[X] := by
        rw [braiding_naturality_right, braiding_tensorUnit_right, tensorHom_def]
        monoidal
    _ = _ := by
        rw [MonObj.mul_one]
        monoidal

/-- The first factor times the second is the identity of the square. -/
theorem inl_elemMul_inr : elemMul (inl X) (inr X) = 𝟙 (X ⊗ X) := by
  calc _ = 𝟙 _ ⊗≫ (X ◁ η[X] ≫ μ[X]) ▷ X ⊗≫ 𝟙 _ := by
        rw [inl_elemMul, inr]
        monoidal
    _ = _ := by
        rw [MonObj.mul_one]
        monoidal

/-- The first factor is multiplicative. -/
theorem mul_inl : μ[X] ≫ inl X = elemMul (inl X) (inl X) := by
  rw [inl_elemMul, inl]
  calc _ = 𝟙 _ ⊗≫ (μ[X] ▷ 𝟙_ C ≫ X ◁ η[X]) := by monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

/-- The second factor is multiplicative. -/
theorem mul_inr : μ[X] ≫ inr X = elemMul (inr X) (inr X) := by
  rw [elemMul_inr, inr]
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ μ[X] ≫ η[X] ▷ X) := by monoidal
    _ = _ := by
        rw [whisker_exchange]
        monoidal

/-- The second factor times the first is the crossing. -/
theorem inr_elemMul_inl : elemMul (inr X) (inl X) = (β_ X X).hom := by
  have e : (inr X ⊗ₘ inl X) = ((λ_ X).inv ⊗ₘ (ρ_ X).inv) ≫ ((η[X] ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 X ⊗ₘ η[X])) := by
    rw [tensorHom_comp_tensorHom, tensorHom_id, id_tensorHom, inr, inl]
  have e' : ((η[X] ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 X ⊗ₘ η[X])) ≫ (μ[X] ⊗ₘ μ[X]) = ((λ_ X).hom ⊗ₘ (ρ_ X).hom) := by
    rw [tensorHom_comp_tensorHom, tensorHom_id, id_tensorHom, MonObj.one_mul, MonObj.mul_one]
  rw [elemMul, e, MonObj.tensorObj.mul_def, Category.assoc, tensorμ_natural_assoc, e', tensorμ]
  monoidal

/-- The monodromy of a copairing puts it between the two factors. -/
theorem monodromy_eq (w : 𝟙_ C ⟶ X ⊗ X) : monodromy w = elemMul (inl X) (inr X ≫ mulLeft w) := by
  rw [comp_mulLeft, inl_elemMul, elemMul_inr, monodromy, insertCopairing, tensorHom_def']
  monoidal

/-- The monodromy passes multiplication by the first factor from the left. -/
theorem inl_elemMul_monodromy (f : Z ⟶ X ⊗ X) (w : 𝟙_ C ⟶ X ⊗ X) :
    elemMul (inl X) f ≫ monodromy w = elemMul (inl X) (f ≫ monodromy w) := by
  rw [← whiskerLeft_elemMul, monodromy_eq, inl_elemMul, Category.assoc, Category.assoc,
    whiskerRight_elemMul, mul_inl, elemMul_assoc, Iso.inv_hom_id_assoc]

/-- The monodromy passes multiplication by the second factor from the right. -/
theorem elemMul_inr_monodromy (f : Z ⟶ X ⊗ X) (w : 𝟙_ C ⟶ X ⊗ X) :
    elemMul f (inr X) ≫ monodromy w = elemMul (f ≫ monodromy w) (inr X) := by
  rw [← whiskerRight_elemMul, monodromy_eq, ← mulRight_elemMul, elemMul_inr, Category.assoc,
    Category.assoc, whiskerLeft_elemMul, mul_inr, elemMul_assoc]

/-- The inverse crossing carries the second factor on the left to the first. -/
theorem inr_elemMul_braiding (f : Z ⟶ X ⊗ X) :
    elemMul (inr X) f ≫ (β_ X X).inv = elemMul (inl X) (f ≫ (β_ X X).inv) := by
  rw [Iso.comp_inv_eq]
  rw [inl_elemMul, Category.assoc, Category.assoc, ← inr_elemMul_inl, whiskerRight_elemMul, mul_inr,
    elemMul_assoc, Iso.inv_hom_id_assoc, whiskerLeft_elemMul, inr_elemMul_inl, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The inverse crossing carries the first factor on the right to the second. -/
theorem elemMul_inl_braiding (f : Z ⟶ X ⊗ X) :
    elemMul f (inl X) ≫ (β_ X X).inv = elemMul (f ≫ (β_ X X).inv) (inr X) := by
  rw [Iso.comp_inv_eq]
  rw [elemMul_inr, Category.assoc, Category.assoc, ← inr_elemMul_inl, whiskerLeft_elemMul, mul_inl,
    ← elemMul_assoc, whiskerRight_elemMul, inr_elemMul_inl, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- A morphism that passes products from the left, on both factors. -/
theorem elemMul_tensor_left {v : X ⟶ X} (h : v ▷ X ≫ μ[X] = μ[X] ≫ v) (f : Y ⟶ X ⊗ X)
    (g : Z ⟶ X ⊗ X) : elemMul f g ≫ (v ⊗ₘ v) = elemMul (f ≫ (v ⊗ₘ v)) g := by
  have e : μ[X ⊗ X] ≫ (v ⊗ₘ v) = (v ⊗ₘ v) ▷ (X ⊗ X) ≫ μ[X ⊗ X] := by
    rw [MonObj.tensorObj.mul_def, Category.assoc, tensorHom_comp_tensorHom, ← h,
      ← tensorHom_comp_tensorHom, tensorμ_natural_left_assoc]
  rw [elemMul, elemMul, Category.assoc, e, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Category.comp_id]

/-- A morphism that passes products from the right, on both factors. -/
theorem elemMul_tensor_right {v : X ⟶ X} (h : X ◁ v ≫ μ[X] = μ[X] ≫ v) (f : Y ⟶ X ⊗ X)
    (g : Z ⟶ X ⊗ X) : elemMul f g ≫ (v ⊗ₘ v) = elemMul f (g ≫ (v ⊗ₘ v)) := by
  have e : μ[X ⊗ X] ≫ (v ⊗ₘ v) = (X ⊗ X) ◁ (v ⊗ₘ v) ≫ μ[X ⊗ X] := by
    rw [MonObj.tensorObj.mul_def, Category.assoc, tensorHom_comp_tensorHom, ← h,
      ← tensorHom_comp_tensorHom, tensorμ_natural_right_assoc]
  rw [elemMul, elemMul, Category.assoc, e, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.comp_id]

omit [BraidedCategory C] in
/-- A morphism that passes products on both sides passes the monodromy. -/
theorem tensor_monodromy {v : X ⟶ X} (h : v ▷ X ≫ μ[X] = μ[X] ≫ v)
    (h' : X ◁ v ≫ μ[X] = μ[X] ≫ v) (w : 𝟙_ C ⟶ X ⊗ X) :
    (v ⊗ₘ v) ≫ monodromy w = monodromy w ≫ (v ⊗ₘ v) := by
  rw [monodromy, ← Category.assoc, tensorHom_insertCopairing,
    insertCopairing]
  simp only [Category.assoc, tensorHom_comp_tensorHom, h, h']

end

section Hopf

variable [HopfObj X]

variable (X) in
/-- The opposite coproduct: the coproduct followed by the inverse crossing. -/
def comulOp : X ⟶ X ⊗ X := Δ[X] ≫ (β_ X X).inv

/-- The counit on the first strand of the opposite coproduct. -/
theorem comulOp_counit : comulOp X ≫ ε[X] ▷ X = (λ_ X).inv := by
  rw [comulOp, Category.assoc, ← braiding_inv_naturality_right, ComonObj.comul_counit_assoc]
  simp

/-- The counit on the second strand of the opposite coproduct. -/
theorem comulOp_counit' : comulOp X ≫ X ◁ ε[X] = (ρ_ X).inv := by
  rw [comulOp, Category.assoc, ← braiding_inv_naturality_left, ComonObj.counit_comul_assoc]
  simp

/-- The opposite coproduct is coassociative. -/
theorem comulOp_assoc : comulOp X ≫ comulOp X ▷ X ≫ (α_ X X X).hom = comulOp X ≫ X ◁ comulOp X := by
  have h₁ : comulOp X ≫ comulOp X ▷ X ≫ (α_ X X X).hom =
      Δ[X] ≫ X ◁ Δ[X] ≫ (β_ (X ⊗ X) X).inv ≫ (β_ X X).inv ▷ X ≫ (α_ X X X).hom := by
    simp only [comulOp, comp_whiskerRight, Category.assoc]
    rw [← braiding_inv_naturality_right_assoc]
  have h₂ : comulOp X ≫ X ◁ comulOp X =
      Δ[X] ≫ Δ[X] ▷ X ≫ (β_ X X).inv ▷ X ≫ (β_ X (X ⊗ X)).inv := by
    simp only [comulOp, whiskerLeft_comp, Category.assoc]
    rw [← braiding_inv_naturality_left_assoc, ← braiding_inv_naturality_left]
  rw [h₁, h₂, ComonObj.comul_assoc_assoc, braiding_tensor_left_inv, braiding_tensor_right_inv]
  simp

variable {T : X ⟶ X}

/-- The inverse antipode reverses products, the inverse crossing before them. -/
theorem mul_antipodeInv (h : 𝒮[X] ≫ T = 𝟙 X) (h' : T ≫ 𝒮[X] = 𝟙 X) :
    μ[X] ≫ T = (β_ X X).inv ≫ (T ⊗ₘ T) ≫ μ[X] := by
  have e := congrArg (fun f => (β_ X X).inv ≫ (T ⊗ₘ T) ≫ f ≫ T) (HopfObj.mul_antipode X)
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, h', id_tensorHom_id,
    Category.id_comp, Iso.inv_hom_id_assoc, h, Category.comp_id] at e
  exact e.symm

/-- The inverse antipode fixes the unit. -/
theorem one_antipodeInv (h : 𝒮[X] ≫ T = 𝟙 X) : η[X] ≫ T = η[X] :=
  (congrArg (· ≫ T) (HopfObj.one_antipode X).symm).trans
    (by rw [Category.assoc, h, Category.comp_id])

/-- The inverse antipode is an antipode of the opposite coproduct, on the left. -/
theorem comulOp_antipodeInv (h : 𝒮[X] ≫ T = 𝟙 X) (h' : T ≫ 𝒮[X] = 𝟙 X) :
    comulOp X ≫ T ▷ X ≫ μ[X] = ε[X] ≫ η[X] := by
  have e := congrArg (· ≫ T) (HopfObj.antipode_left X)
  simp only [Category.assoc, mul_antipodeInv h h', one_antipodeInv h] at e
  rw [braiding_inv_naturality_left_assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, h, Category.id_comp, tensorHom_id] at e
  rw [comulOp, Category.assoc, e]

/-- The inverse antipode is an antipode of the opposite coproduct, on the right. -/
theorem comulOp_antipodeInv' (h : 𝒮[X] ≫ T = 𝟙 X) (h' : T ≫ 𝒮[X] = 𝟙 X) :
    comulOp X ≫ X ◁ T ≫ μ[X] = ε[X] ≫ η[X] := by
  have e := congrArg (· ≫ T) (HopfObj.antipode_right X)
  simp only [Category.assoc, mul_antipodeInv h h', one_antipodeInv h] at e
  rw [braiding_inv_naturality_right_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, h, Category.id_comp, id_tensorHom] at e
  rw [comulOp, Category.assoc, e]

/-- The first factor of the unit is the unit of the square. -/
theorem one_inl : η[X] ≫ inl X = η[X ⊗ X] := by
  rw [inl, MonObj.tensorObj.one_def, rightUnitor_inv_naturality_assoc, ← tensorHom_def,
    unitors_inv_equal]

/-- The second factor of the unit is the unit of the square. -/
theorem one_inr : η[X] ≫ inr X = η[X ⊗ X] := by
  rw [inr, MonObj.tensorObj.one_def, leftUnitor_inv_naturality_assoc, ← tensorHom_def']

/-- The first factor of a morphism is recovered after a multiplication from the left. -/
theorem leftOp_cancel (h : 𝒮[X] ≫ T = 𝟙 X) (h' : T ≫ 𝒮[X] = 𝟙 X) (F : X ⊗ Y ⟶ X ⊗ X) :
    comulOp X ▷ Y ≫ (α_ X X Y).hom ≫
      elemMul (T ≫ inl X) (comulOp X ▷ Y ≫ (α_ X X Y).hom ≫ elemMul (inl X) F) = F := by
  have e : elemMul (T ≫ inl X) (elemMul (inl X) F) =
      (α_ X X (X ⊗ Y)).inv ≫ (T ▷ X ≫ μ[X]) ▷ (X ⊗ Y) ≫ elemMul (inl X) F := by
    rw [whiskerRight_elemMul, Category.assoc, mul_inl, whiskerRight_elemMul, elemMul_assoc,
      Iso.inv_hom_id_assoc]
  calc _ = (comulOp X ≫ X ◁ comulOp X) ▷ Y ⊗≫ (T ▷ X ≫ μ[X]) ▷ (X ⊗ Y) ≫ elemMul (inl X) F := by
        rw [← whiskerLeft_elemMul, ← whiskerLeft_elemMul, e]
        monoidal
    _ = comulOp X ▷ Y ⊗≫ (comulOp X ≫ T ▷ X ≫ μ[X]) ▷ (X ⊗ Y) ≫ elemMul (inl X) F := by
        rw [← comulOp_assoc]
        monoidal
    _ = (comulOp X ≫ ε[X] ▷ X) ▷ Y ⊗≫ F := by
        rw [comulOp_antipodeInv h h', comp_whiskerRight, Category.assoc, whiskerRight_elemMul,
          one_inl, one_elemMul]
        monoidal
    _ = _ := by
        rw [comulOp_counit]
        monoidal

/-- The second factor of a morphism is recovered after a multiplication from the right. -/
theorem rightOp_cancel (h : 𝒮[X] ≫ T = 𝟙 X) (h' : T ≫ 𝒮[X] = 𝟙 X) (F : Y ⊗ X ⟶ X ⊗ X) :
    Y ◁ comulOp X ≫ (α_ Y X X).inv ≫
      elemMul (Y ◁ comulOp X ≫ (α_ Y X X).inv ≫ elemMul F (inr X)) (T ≫ inr X) = F := by
  have e : elemMul (elemMul F (inr X)) (T ≫ inr X) =
      (α_ (Y ⊗ X) X X).hom ≫ (Y ⊗ X) ◁ (X ◁ T ≫ μ[X]) ≫ elemMul F (inr X) := by
    rw [whiskerLeft_elemMul, Category.assoc, mul_inr, whiskerLeft_elemMul, elemMul_assoc]
  calc _ = Y ◁ (comulOp X ≫ comulOp X ▷ X ≫ (α_ X X X).hom) ⊗≫ (Y ⊗ X) ◁ (X ◁ T ≫ μ[X]) ≫
        elemMul F (inr X) := by
        rw [← whiskerRight_elemMul, ← whiskerRight_elemMul, e]
        monoidal
    _ = Y ◁ comulOp X ⊗≫ (Y ⊗ X) ◁ (comulOp X ≫ X ◁ T ≫ μ[X]) ≫ elemMul F (inr X) := by
        rw [comulOp_assoc]
        monoidal
    _ = Y ◁ (comulOp X ≫ X ◁ ε[X]) ⊗≫ F := by
        rw [comulOp_antipodeInv' h h', whiskerLeft_comp, Category.assoc, whiskerLeft_elemMul,
          one_inr, elemMul_one]
        monoidal
    _ = _ := by
        rw [comulOp_counit']
        monoidal

variable {v : X ≅ X} {w : 𝟙_ C ⟶ X ⊗ X}

/-- The coproduct is multiplicative. -/
theorem mul_comul_elemMul : μ[X] ≫ Δ[X] = elemMul Δ[X] Δ[X] := by
  rw [BimonObj.mul_comul, elemMul, MonObj.tensorObj.mul_def]

/-- The ribbon morphism passes products from the right, too. -/
theorem mul_ribbon (h' : T ≫ 𝒮[X] = 𝟙 X)
    (h3 : v.hom ≫ 𝒮[X] = 𝒮[X] ≫ v.hom) (h5 : v.hom ▷ X ≫ μ[X] = μ[X] ≫ v.hom) :
    X ◁ v.hom ≫ μ[X] = μ[X] ≫ v.hom := by
  have e := congrArg (· ≫ 𝒮[X]) h5
  simp only [Category.assoc, HopfObj.mul_antipode, h3] at e
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, h3, Category.id_comp,
    reassoc_of% (HopfObj.mul_antipode X)] at e
  have e₁ : (𝒮[X] ≫ v.hom ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom ≫ μ[X] =
      (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom ≫ X ◁ v.hom ≫ μ[X] := by
    rw [← braiding_naturality_left_assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [e₁] at e
  have e₂ := congrArg ((T ⊗ₘ T) ≫ ·) e
  simp only [tensorHom_comp_tensorHom_assoc, h', id_tensorHom_id, Category.id_comp] at e₂
  exact (cancel_epi (β_ X X).hom).1 e₂

/-- The coproduct multiplied by the copairing from the left, through the ribbon morphism. -/
theorem comul_mulLeft (h5 : v.hom ▷ X ≫ μ[X] = μ[X] ≫ v.hom)
    (h6 : w = η[X] ≫ v.inv ≫ Δ[X] ≫ (v.hom ⊗ₘ v.hom)) :
    Δ[X] ≫ mulLeft w = v.inv ≫ Δ[X] ≫ (v.hom ⊗ₘ v.hom) := by
  have e : v.inv = (λ_ X).inv ≫ (η[X] ≫ v.inv) ▷ X ≫ μ[X] := by
    have e' : v.inv ▷ X ≫ μ[X] = μ[X] ≫ v.inv := by
      rw [Iso.eq_comp_inv, Category.assoc, ← h5, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
        id_whiskerRight, Category.id_comp]
    rw [comp_whiskerRight, Category.assoc, e', MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]
  have e₂ := congrArg (· ≫ Δ[X] ≫ (v.hom ⊗ₘ v.hom)) e
  simp only [Category.assoc] at e₂
  rw [e₂, ← Category.assoc μ[X], mul_comul_elemMul, elemMul_tensor_left h5, whiskerRight_elemMul,
    comp_mulLeft, h6]
  simp only [Category.assoc]

/-- The coproduct multiplied by the copairing from the right, through the ribbon morphism. -/
theorem comul_mulRight (h5 : X ◁ v.hom ≫ μ[X] = μ[X] ≫ v.hom)
    (h6 : w = η[X] ≫ v.inv ≫ Δ[X] ≫ (v.hom ⊗ₘ v.hom)) :
    Δ[X] ≫ mulRight w = v.inv ≫ Δ[X] ≫ (v.hom ⊗ₘ v.hom) := by
  have e : v.inv = (ρ_ X).inv ≫ X ◁ (η[X] ≫ v.inv) ≫ μ[X] := by
    have e' : X ◁ v.inv ≫ μ[X] = μ[X] ≫ v.inv := by
      rw [Iso.eq_comp_inv, Category.assoc, ← h5, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
        whiskerLeft_id, Category.id_comp]
    rw [whiskerLeft_comp, Category.assoc, e', MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]
  have e₂ := congrArg (· ≫ Δ[X] ≫ (v.hom ⊗ₘ v.hom)) e
  simp only [Category.assoc] at e₂
  rw [e₂, ← Category.assoc μ[X], mul_comul_elemMul, elemMul_tensor_right h5, whiskerLeft_elemMul,
    comp_mulRight, h6]
  simp only [Category.assoc]

/-- The opposite coproduct followed by the monodromy, through the ribbon morphism. -/
theorem comulOp_monodromy (h8 : v.inv ≫ Δ[X] =
      Δ[X] ≫ (β_ X X).inv ≫ monodromy w ≫ (v.inv ⊗ₘ v.inv)) :
    comulOp X ≫ monodromy w = v.inv ≫ Δ[X] ≫ (v.hom ⊗ₘ v.hom) := by
  rw [reassoc_of% h8, tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id,
    Category.comp_id, comulOp, Category.assoc]

/-- The crossing turned between two monodromies. -/
theorem monodromy_braiding_monodromy (h : 𝒮[X] ≫ T = 𝟙 X) (h' : T ≫ 𝒮[X] = 𝟙 X)
    (h5 : v.hom ▷ X ≫ μ[X] = μ[X] ≫ v.hom) (h5' : X ◁ v.hom ≫ μ[X] = μ[X] ≫ v.hom)
    (h6 : w = η[X] ≫ v.inv ≫ Δ[X] ≫ (v.hom ⊗ₘ v.hom))
    (h8 : v.inv ≫ Δ[X] = Δ[X] ≫ (β_ X X).inv ≫ monodromy w ≫ (v.inv ⊗ₘ v.inv)) :
    monodromy w ≫ (β_ X X).inv ≫ monodromy w =
      elemMul (inr X ≫ mulLeft w) (inl X ≫ mulRight w) := by
  have hL := comul_mulLeft h5 h6
  have hR := (comul_mulRight h5' h6).trans hL.symm
  have hD := (comulOp_monodromy h8).trans hL.symm
  have hβ : comulOp X ≫ (β_ X X).hom = Δ[X] := by
    rw [comulOp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hm : monodromy w = elemMul (inl X ≫ mulRight w) (inr X) := by
    rw [mulRight_elemMul, monodromy_eq]
  have k₁ : comulOp X ▷ X ≫ (α_ X X X).hom ≫ elemMul (inr X) (monodromy w) =
      elemMul Δ[X] (inr X ≫ mulLeft w) := by
    rw [monodromy_eq, ← elemMul_assoc, inr_elemMul_inl, whiskerRight_elemMul, hβ]
  have k₂ : X ◁ comulOp X ≫ (α_ X X X).inv ≫ elemMul (elemMul Δ[X] (inr X ≫ mulLeft w)) (inl X) =
      μ[X] ≫ Δ[X] ≫ mulLeft w := by
    rw [elemMul_assoc, Iso.inv_hom_id_assoc, ← elemMul_mulLeft, inr_elemMul_inl,
      whiskerLeft_elemMul, reassoc_of% hβ, ← mulRight_elemMul, hR, ← elemMul_mulLeft,
      ← mul_comul_elemMul, Category.assoc]
  have l₁ : comulOp X ▷ X ≫ (α_ X X X).hom ≫
      elemMul (inl X) (monodromy w ≫ (β_ X X).inv ≫ monodromy w) =
        elemMul Δ[X] (inr X ≫ mulLeft w) ≫ (β_ X X).inv ≫ monodromy w := by
    rw [← Category.assoc (monodromy w), ← inl_elemMul_monodromy, ← inr_elemMul_braiding,
      Category.assoc, reassoc_of% k₁]
  have l₂ : comulOp X ▷ X ≫ (α_ X X X).hom ≫
      elemMul (inl X) (elemMul (inr X ≫ mulLeft w) (inl X ≫ mulRight w)) =
        elemMul (Δ[X] ≫ mulLeft w) (inl X ≫ mulRight w) := by
    rw [← elemMul_assoc, ← monodromy_eq, whiskerRight_elemMul, hD]
  have r₁ : X ◁ comulOp X ≫ (α_ X X X).inv ≫
      elemMul (elemMul Δ[X] (inr X ≫ mulLeft w) ≫ (β_ X X).inv ≫ monodromy w) (inr X) =
        μ[X] ≫ Δ[X] ≫ mulLeft w ≫ (β_ X X).inv ≫ monodromy w := by
    rw [← Category.assoc (elemMul _ _), ← elemMul_inr_monodromy, ← elemMul_inl_braiding,
      Category.assoc, reassoc_of% k₂]
  have r₂ : X ◁ comulOp X ≫ (α_ X X X).inv ≫
      elemMul (elemMul (Δ[X] ≫ mulLeft w) (inl X ≫ mulRight w)) (inr X) =
        μ[X] ≫ Δ[X] ≫ mulLeft w ≫ mulRight w := by
    rw [elemMul_assoc, Iso.inv_hom_id_assoc, ← hm, whiskerLeft_elemMul, hD]
    nth_rw 2 [← hR]
    rw [← elemMul_mulRight, ← elemMul_mulLeft, ← mul_comul_elemMul]
    simp only [Category.assoc]
  have e : Δ[X] ≫ mulLeft w ≫ (β_ X X).inv ≫ monodromy w = Δ[X] ≫ mulLeft w ≫ mulRight w := by
    have hc : (v.hom ⊗ₘ v.hom) ≫ mulRight w = mulRight w ≫ (v.hom ⊗ₘ v.hom) := by
      rw [comp_mulRight, mulRight, Category.assoc, elemMul_tensor_left h5, Category.id_comp]
    have hD' : Δ[X] ≫ (β_ X X).inv ≫ monodromy w = Δ[X] ≫ mulRight w := by
      rw [hR, ← hD, comulOp, Category.assoc]
    rw [reassoc_of% hL, reassoc_of% hL, braiding_inv_naturality_assoc, tensor_monodromy h5 h5', hc,
      reassoc_of% hD']
  rw [← leftOp_cancel h h' (monodromy w ≫ (β_ X X).inv ≫ monodromy w), l₁,
    ← rightOp_cancel h h' (elemMul Δ[X] (inr X ≫ mulLeft w) ≫ (β_ X X).inv ≫ monodromy w), r₁, e,
    ← r₂, rightOp_cancel h h', ← l₂, leftOp_cancel h h']

/-- The antipode on the first strand of the copairing inverts it. -/
theorem copairing_antipode_left (h4 : v.hom ≫ ε[X] = ε[X])
    (h6 : w = η[X] ≫ v.inv ≫ Δ[X] ≫ (v.hom ⊗ₘ v.hom))
    (h7 : w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom = w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫
        (α_ (X ⊗ X) X X).hom ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ X ◁ μ[X]) :
    w ≫ 𝒮[X] ▷ X ≫ monodromy w = η[X ⊗ X] := by
  have hε : w ≫ ε[X] ▷ X = η[X] ≫ (λ_ X).inv := by
    rw [h6]
    simp only [Category.assoc]
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, h4, tensorHom_def,
      ComonObj.counit_comul_assoc, ← leftUnitor_inv_naturality, Iso.inv_hom_id_assoc]
  calc _ = (w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫ (α_ (X ⊗ X) X X).hom ≫
        (α_ X X (X ⊗ X)).hom ≫ X ◁ X ◁ μ[X]) ≫ 𝒮[X] ▷ (X ⊗ X) ≫ (α_ X X X).inv ≫ μ[X] ▷ X := by
        rw [← tensorHom_id, monodromy, reassoc_of% (tensorHom_insertCopairing
          (X := X) 𝒮[X] (𝟙 X) w), tensorHom_comp_tensorHom, whiskerLeft_id, Category.id_comp,
          tensorHom_def']
        monoidal
    _ = w ≫ (Δ[X] ≫ 𝒮[X] ▷ X ≫ μ[X]) ▷ X := by
        rw [← h7]
        monoidal
    _ = _ := by
        rw [HopfObj.antipode_left, comp_whiskerRight, reassoc_of% hε, ← one_inr, inr]

/-- The antipode on the second strand of the copairing inverts it. -/
theorem copairing_antipode_right (h4 : v.hom ≫ ε[X] = ε[X])
    (h6 : w = η[X] ≫ v.inv ≫ Δ[X] ≫ (v.hom ⊗ₘ v.hom))
    (h7 : w ≫ X ◁ Δ[X] = w ≫ insertCopairing w ≫ μ[X] ▷ (X ⊗ X)) :
    w ≫ X ◁ 𝒮[X] ≫ monodromy w = η[X ⊗ X] := by
  have hε : w ≫ X ◁ ε[X] = η[X] ≫ (ρ_ X).inv := by
    rw [h6]
    simp only [Category.assoc]
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, h4, tensorHom_def',
      ComonObj.comul_counit_assoc, ← rightUnitor_inv_naturality, Iso.inv_hom_id_assoc]
  calc _ = (w ≫ insertCopairing w ≫ μ[X] ▷ (X ⊗ X)) ≫ X ◁ (X ◁ 𝒮[X] ≫ μ[X]) := by
        rw [← id_tensorHom, monodromy, reassoc_of% (tensorHom_insertCopairing
          (X := X) (𝟙 X) 𝒮[X] w), tensorHom_comp_tensorHom, id_whiskerRight, Category.id_comp,
          tensorHom_def, insertCopairing]
        monoidal
    _ = w ≫ X ◁ (Δ[X] ≫ X ◁ 𝒮[X] ≫ μ[X]) := by
        rw [← h7]
        monoidal
    _ = _ := by
        rw [HopfObj.antipode_right, whiskerLeft_comp, reassoc_of% hε, ← one_inl, inl]

/-- **The last axiom follows from the others.** -/
theorem braidingComposite_eq_braiding (h : 𝒮[X] ≫ T = 𝟙 X) (h' : T ≫ 𝒮[X] = 𝟙 X)
    (h3 : v.hom ≫ 𝒮[X] = 𝒮[X] ≫ v.hom) (h4 : v.hom ≫ ε[X] = ε[X])
    (h5 : v.hom ▷ X ≫ μ[X] = μ[X] ≫ v.hom)
    (h6 : w = η[X] ≫ v.inv ≫ Δ[X] ≫ (v.hom ⊗ₘ v.hom))
    (h7 : w ≫ X ◁ Δ[X] = w ≫ insertCopairing w ≫ μ[X] ▷ (X ⊗ X))
    (h8 : v.inv ≫ Δ[X] = Δ[X] ≫ (β_ X X).inv ≫ monodromy w ≫ (v.inv ⊗ₘ v.inv)) :
    braidingComposite 𝒮[X] w = (β_ X X).hom := by
  have h5' := mul_ribbon h' h3 h5
  have hrev : w ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom = w := by
    have h3' : v.inv ≫ 𝒮[X] = 𝒮[X] ≫ v.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h3]
    rw [h6]
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, h3]
    rw [← tensorHom_comp_tensorHom_assoc, braiding_naturality, braiding_naturality_assoc,
      ← reassoc_of% (HopfObj.antipode_comul X), reassoc_of% h3', HopfObj.one_antipode_assoc]
  have h7' := comul_left_of_reversal w h7 hrev
  have hl : leftCoaction w ≫ elemMul (𝒮[X] ≫ inl X) (inr X ≫ mulLeft w) = inr X := by
    rw [← whiskerRight_elemMul, ← monodromy_eq]
    calc _ = (λ_ X).inv ≫ elemMul (w ≫ 𝒮[X] ▷ X) (inr X) ≫ monodromy w := by
          rw [elemMul_inr, leftCoaction]
          simp only [Category.assoc]
          rw [whisker_exchange_assoc]
          monoidal
      _ = _ := by
          rw [elemMul_inr_monodromy, Category.assoc, copairing_antipode_left h4 h6 h7', one_elemMul,
            Iso.inv_hom_id_assoc]
  have hr : rightCoaction w ≫ elemMul (inl X ≫ mulRight w) (𝒮[X] ≫ inr X) = inl X := by
    rw [← whiskerLeft_elemMul, mulRight_elemMul, ← monodromy_eq]
    calc _ = (ρ_ X).inv ≫ elemMul (inl X) (w ≫ X ◁ 𝒮[X]) ≫ monodromy w := by
          rw [inl_elemMul, rightCoaction]
          simp only [Category.assoc]
          rw [← whisker_exchange_assoc]
          monoidal
      _ = _ := by
          rw [inl_elemMul_monodromy, Category.assoc, copairing_antipode_right h4 h6 h7, elemMul_one,
            Iso.inv_hom_id_assoc]
  rw [braidingComposite, monodromy_braiding_monodromy h h' h5 h5' h6 h8]
  calc _ = (leftCoaction w ⊗ₘ rightCoaction w) ≫
        elemMul (elemMul (𝒮[X] ≫ inl X) (inr X ≫ mulLeft w))
          (elemMul (inl X ≫ mulRight w) (𝒮[X] ≫ inr X)) := by
        have e (G : X ⊗ X ⟶ X ⊗ X) : (𝒮[X] ⊗ₘ (G ⊗ₘ 𝒮[X])) ≫ X ◁ (α_ X X X).hom ≫
            (α_ X X (X ⊗ X)).inv ≫ (μ[X] ⊗ₘ μ[X]) =
              elemMul (𝒮[X] ≫ inl X) (elemMul G (𝒮[X] ≫ inr X)) := by
          rw [← whiskerRight_elemMul, inl_elemMul, ← whiskerLeft_elemMul, elemMul_inr,
            tensorHom_def 𝒮[X], tensorHom_def' G, tensorHom_def' μ[X]]
          monoidal
        rw [e, elemMul_assoc (inr X ≫ mulLeft w), ← whiskerLeft_elemMul, whiskerLeft_inv_hom_assoc,
          ← elemMul_assoc]
    _ = elemMul (inr X) (inl X) := by
        rw [tensorHom_def, Category.assoc, whiskerLeft_elemMul, whiskerRight_elemMul, hl, hr]
    _ = _ := inr_elemMul_inl

end Hopf

end Square

end HandleCalculus.BP
