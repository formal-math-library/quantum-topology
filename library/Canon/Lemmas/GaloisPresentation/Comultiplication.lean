/-
Multiplication by the homogeneous parts of a central copairing of a graded algebra.
-/
import Canon.Lemmas.Bimod.GradedCopairing

/-!
# The comultiplication of a graded algebra with a central copairing, degree by degree

Let `A` be an algebra of a monoidal category and `w = w' ⊗ w''` an element of `A ⊗ A`, that
is, a morphism `𝟙 ⟶ A ⊗ A`. Right and left multiplication by `w` are the morphisms
`x ↦ x w' ⊗ w''` (`TensorCat.mulElem w`) and `x ↦ w' ⊗ w'' x` (`TensorCat.elemMul w`) from `A`
to `A ⊗ A`; the element is central when they agree, and for a central copairing `b` of a
Frobenius algebra `mulElem b` is the comultiplication.

Now let the category be graded by a group `G`, write `P_g` for the projection of `A`
onto its part of degree `g`, and `b_c` for the part `b ≫ P_c ▷ A` of a central element `b`
whose first factor has degree `c`.

* `TensorCat.Grading.proj_comp_mulElem_eq_of_central`: `x b_c = b_{hc} x` for `x` of
  degree `h`.
* `TensorCat.Grading.whisker_proj_mul_mulElem`: if `b₁ = t • 1 ⊗ 1`, as happens when the part
  of degree `1` of `A` is the unit object, then `(x y) b_{h⁻¹} = t • x ⊗ y` for `x` of degree
  `g` and `y` of degree `h`.
* `TensorCat.Grading.proj_comp_mulElem_comp_whisker`: for `x` of degree `g h`, the element
  `x b_{h⁻¹}` has bidegree `(g, h)`.
* `TensorCat.Grading.whisker_proj_mul_proj`: the product of elements of degrees `g` and `h`
  has degree `g h`.

So, up to the scalar `t`, right multiplication by `b_{h⁻¹}` inverts the multiplication from
the parts of degrees `g` and `h` to the part of degree `g h`.

This file contains lemmas only, with the two auxiliary morphisms above.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonObj

namespace TensorCat

section Elements

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- Right multiplication by an element `w = w' ⊗ w''` of `A ⊗ A`: the morphism
`x ↦ x w' ⊗ w''`. -/
def mulElem (w : 𝟙_ C ⟶ A ⊗ A) : A ⟶ A ⊗ A :=
  (ρ_ A).inv ≫ A ◁ w ≫ (α_ A A A).inv ≫ μ[A] ▷ A

/-- Left multiplication by an element `w = w' ⊗ w''` of `A ⊗ A`: the morphism
`x ↦ w' ⊗ w'' x`. -/
def elemMul (w : 𝟙_ C ⟶ A ⊗ A) : A ⟶ A ⊗ A :=
  (λ_ A).inv ≫ w ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]

omit [MonObj A] in
/-- The morphism `x ↦ φ(x ⊗ w') ⊗ w''`, for an element `w = w' ⊗ w''` of `A ⊗ A` and a
morphism `φ : A ⊗ A ⟶ A`; for the multiplication it is `mulElem w`. -/
def insElem (w : 𝟙_ C ⟶ A ⊗ A) (φ : A ⊗ A ⟶ A) : A ⟶ A ⊗ A :=
  (ρ_ A).inv ≫ A ◁ w ≫ (α_ A A A).inv ≫ φ ▷ A

/-- Right multiplication by `w` is `x ↦ μ(x ⊗ w') ⊗ w''`. -/
theorem mulElem_eq_insElem (w : 𝟙_ C ⟶ A ⊗ A) : mulElem w = insElem w μ[A] := rfl

omit [MonObj A] in
/-- `φ(f(x) ⊗ w') ⊗ w''`. -/
theorem comp_insElem (f : A ⟶ A) (w : 𝟙_ C ⟶ A ⊗ A) (φ : A ⊗ A ⟶ A) :
    f ≫ insElem w φ = insElem w (f ▷ A ≫ φ) := by
  rw [insElem, insElem, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight]

omit [MonObj A] in
/-- `g(φ(x ⊗ w')) ⊗ w''`. -/
theorem insElem_comp_whiskerRight (w : 𝟙_ C ⟶ A ⊗ A) (φ : A ⊗ A ⟶ A) (g : A ⟶ A) :
    insElem w φ ≫ g ▷ A = insElem w (φ ≫ g) := by
  simp only [insElem, Category.assoc, comp_whiskerRight]

omit [MonObj A] in
/-- `φ(x ⊗ f(w')) ⊗ w''`. -/
theorem insElem_comp (w : 𝟙_ C ⟶ A ⊗ A) (f : A ⟶ A) (φ : A ⊗ A ⟶ A) :
    insElem (w ≫ f ▷ A) φ = insElem w (A ◁ f ≫ φ) := by
  rw [insElem, insElem, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight]

omit [MonObj A] in
/-- `φ(x ⊗ w') ⊗ f(w'')`. -/
theorem insElem_comp_whiskerLeft (w : 𝟙_ C ⟶ A ⊗ A) (f : A ⟶ A) (φ : A ⊗ A ⟶ A) :
    insElem (w ≫ A ◁ f) φ = insElem w φ ≫ A ◁ f := by
  simp only [insElem, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange]

/-- `g(w') ⊗ w'' x`. -/
theorem elemMul_comp_whiskerRight (w : 𝟙_ C ⟶ A ⊗ A) (g : A ⟶ A) :
    elemMul w ≫ g ▷ A = elemMul (w ≫ g ▷ A) := by
  simp only [elemMul, Category.assoc, comp_whiskerRight]
  rw [whisker_exchange, ← associator_naturality_left_assoc]

/-- `(x w') w'' = x (w' w'')`. -/
theorem mulElem_mul (w : 𝟙_ C ⟶ A ⊗ A) :
    mulElem w ≫ μ[A] = (ρ_ A).inv ≫ A ◁ (w ≫ μ[A]) ≫ μ[A] := by
  simp only [mulElem, Category.assoc]
  rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]

/-- `(x y) w' ⊗ w'' = x (y w') ⊗ w''`. -/
theorem mul_mulElem (w : 𝟙_ C ⟶ A ⊗ A) :
    μ[A] ≫ mulElem w = A ◁ mulElem w ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
  rw [mulElem, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  monoidal

/-- Left multiplication by `1 ⊗ 1` is `x ↦ 1 ⊗ x`. -/
theorem elemMul_unit_unit :
    elemMul ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A])) = (λ_ A).inv ≫ η[A] ▷ A := by
  rw [elemMul, MonoidalCategory.tensorHom_def]
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, MonObj.one_mul]
  monoidal

/-- `x ⊗ y ↦ x 1 ⊗ y` is the identity. -/
theorem whiskerLeft_unit_mul :
    A ◁ ((λ_ A).inv ≫ η[A] ▷ A) ≫ (α_ A A A).inv ≫ μ[A] ▷ A = 𝟙 (A ⊗ A) := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one]
  monoidal

end Elements

section Linear

variable (k : Type w') [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {A : C} [MonObj A]

/-- Right multiplication by an element `w` with `μ(w) = s • 1`, followed by the
multiplication, is multiplication by `s`. -/
theorem mulElem_mul_of_eq_smul {w : 𝟙_ C ⟶ A ⊗ A} {s : k} (hs : w ≫ μ[A] = s • η[A]) :
    mulElem w ≫ μ[A] = s • 𝟙 A := by
  rw [mulElem_mul, hs, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    MonObj.mul_one, Iso.inv_hom_id]

/-- Left multiplication by a scalar multiple of an element. -/
theorem elemMul_smul (t : k) (w : 𝟙_ C ⟶ A ⊗ A) : elemMul (t • w) = t • elemMul w := by
  rw [elemMul, elemMul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

end Linear

namespace Grading

section Algebra

variable {G : Type w} [Group G] [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C] (γ : Grading G C) {A : C} [MonObj A]

/-- The part of degree `g` of the product of an element of degree `h` with an element is its
product with the part of degree `h⁻¹ * g` of that element. -/
theorem proj_whiskerRight_mul_proj (g h : G) :
    γ.proj h A ▷ A ≫ μ[A] ≫ γ.proj g A = γ.proj h A ▷ A ≫ A ◁ γ.proj (h⁻¹ * g) A ≫ μ[A] := by
  rw [← γ.proj_naturality g μ[A], ← Category.assoc, γ.whiskerRight_proj_comp_proj,
    MonoidalCategory.tensorHom_def, Category.assoc]

/-- For `x` of degree `h`, the part of `x w' ⊗ w''` of degree `g` in the first factor is
`x w'_c ⊗ w''_c` with `c = h⁻¹ * g`. -/
theorem proj_comp_mulElem_comp_proj (g h : G) (w : 𝟙_ C ⟶ A ⊗ A) :
    γ.proj h A ≫ mulElem w ≫ γ.proj g A ▷ A =
      γ.proj h A ≫ mulElem (w ≫ γ.proj (h⁻¹ * g) A ▷ A) := by
  rw [mulElem_eq_insElem, mulElem_eq_insElem, insElem_comp_whiskerRight, comp_insElem,
    insElem_comp, comp_insElem, γ.proj_whiskerRight_mul_proj]

/-- **Centrality by degrees.** For a central element `b` of `A ⊗ A` and `x` of degree `h`:
`x b_c = b_{hc} x`, where `b_c` is the part of `b` whose first factor has degree `c`. -/
theorem proj_comp_mulElem_eq_of_central {b : 𝟙_ C ⟶ A ⊗ A} (hb : elemMul b = mulElem b)
    (h c : G) :
    γ.proj h A ≫ mulElem (b ≫ γ.proj c A ▷ A) =
      γ.proj h A ≫ elemMul (b ≫ γ.proj (h * c) A ▷ A) := by
  have h1 := γ.proj_comp_mulElem_comp_proj (h * c) h b
  rw [inv_mul_cancel_left] at h1
  rw [← h1, ← hb, elemMul_comp_whiskerRight]

/-- For `x` of degree `g * h`, the element `x b_{h⁻¹}` has bidegree `(g, h)`. -/
theorem proj_comp_mulElem_comp_whisker (b : 𝟙_ C ⟶ A ⊗ A) (g h : G) :
    γ.proj (g * h) A ≫ mulElem (b ≫ γ.proj h⁻¹ A ▷ A) ≫ γ.proj g A ▷ A ≫ A ◁ γ.proj h A =
      γ.proj (g * h) A ≫ mulElem (b ≫ γ.proj h⁻¹ A ▷ A) := by
  have e1 : b ≫ γ.proj h⁻¹ A ▷ A = (b ≫ γ.proj h⁻¹ A ▷ A) ≫ A ◁ γ.proj h A := by
    have := γ.comp_whiskerRight_proj A A b h⁻¹
    rwa [inv_inv, MonoidalCategory.tensorHom_def, ← Category.assoc] at this
  have e2 : γ.proj (g * h) A ≫ mulElem (b ≫ γ.proj h⁻¹ A ▷ A) =
      γ.proj (g * h) A ≫ mulElem b ≫ γ.proj g A ▷ A := by
    rw [γ.proj_comp_mulElem_comp_proj g (g * h) b, mul_inv_rev, inv_mul_cancel_right]
  have e3 : γ.proj g A ▷ A ≫ γ.proj g A ▷ A = γ.proj g A ▷ A := by
    rw [← comp_whiskerRight, γ.proj_comp_proj, if_pos rfl]
  calc γ.proj (g * h) A ≫ mulElem (b ≫ γ.proj h⁻¹ A ▷ A) ≫ γ.proj g A ▷ A ≫ A ◁ γ.proj h A
      = (γ.proj (g * h) A ≫ mulElem (b ≫ γ.proj h⁻¹ A ▷ A)) ≫ γ.proj g A ▷ A ≫
          A ◁ γ.proj h A := by rw [Category.assoc]
    _ = (γ.proj (g * h) A ≫ mulElem (b ≫ γ.proj h⁻¹ A ▷ A)) ≫ A ◁ γ.proj h A := by
        rw [e2]
        simp only [Category.assoc]
        rw [reassoc_of% e3]
    _ = γ.proj (g * h) A ≫ mulElem ((b ≫ γ.proj h⁻¹ A ▷ A) ≫ A ◁ γ.proj h A) := by
        rw [mulElem_eq_insElem, mulElem_eq_insElem, insElem_comp_whiskerLeft, Category.assoc]
    _ = γ.proj (g * h) A ≫ mulElem (b ≫ γ.proj h⁻¹ A ▷ A) := by rw [← e1]

/-- The product of elements of degrees `g` and `h` has degree `g * h`. -/
theorem whisker_proj_mul_proj (g h : G) :
    (γ.proj g A ▷ A ≫ A ◁ γ.proj h A) ≫ μ[A] ≫ γ.proj (g * h) A =
      (γ.proj g A ▷ A ≫ A ◁ γ.proj h A) ≫ μ[A] := by
  have e1 := γ.proj_whiskerRight_mul_proj (A := A) (g * h) g
  rw [inv_mul_cancel_left] at e1
  have e2 : A ◁ γ.proj h A ≫ A ◁ γ.proj h A = A ◁ γ.proj h A := by
    rw [← MonoidalCategory.whiskerLeft_comp, γ.proj_comp_proj, if_pos rfl]
  have e3 : γ.proj g A ▷ A ≫ A ◁ γ.proj h A = A ◁ γ.proj h A ≫ γ.proj g A ▷ A :=
    (whisker_exchange _ _).symm
  calc (γ.proj g A ▷ A ≫ A ◁ γ.proj h A) ≫ μ[A] ≫ γ.proj (g * h) A
      = A ◁ γ.proj h A ≫ γ.proj g A ▷ A ≫ μ[A] ≫ γ.proj (g * h) A := by
        rw [e3, Category.assoc]
    _ = A ◁ γ.proj h A ≫ A ◁ γ.proj h A ≫ γ.proj g A ▷ A ≫ μ[A] := by
        rw [e1, reassoc_of% e3]
    _ = (γ.proj g A ▷ A ≫ A ◁ γ.proj h A) ≫ μ[A] := by
        rw [reassoc_of% e2, e3, Category.assoc]

end Algebra

section Scalars

variable (k : Type w') [Field k] {G : Type w} [Group G] [DecidableEq G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (γ : Grading G C) {A : C} [MonObj A]

/-- **Strong grading.** Let `b` be a central element of `A ⊗ A` whose part of degree `1` is
`t • 1 ⊗ 1`. For `x` of degree `g` and `y` of degree `h`: `(x y) b_{h⁻¹} = t • x ⊗ y`. -/
theorem whisker_proj_mul_mulElem {b : 𝟙_ C ⟶ A ⊗ A} (hb : elemMul b = mulElem b) {t : k}
    (hb1 : b ≫ γ.proj 1 A ▷ A = t • ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A]))) (g h : G) :
    (γ.proj g A ▷ A ≫ A ◁ γ.proj h A) ≫ μ[A] ≫ mulElem (b ≫ γ.proj h⁻¹ A ▷ A) =
      t • (γ.proj g A ▷ A ≫ A ◁ γ.proj h A) := by
  have e1 : γ.proj h A ≫ mulElem (b ≫ γ.proj h⁻¹ A ▷ A) =
      t • (γ.proj h A ≫ (λ_ A).inv ≫ η[A] ▷ A) := by
    rw [γ.proj_comp_mulElem_eq_of_central hb h h⁻¹, mul_inv_cancel, hb1, elemMul_smul,
      elemMul_unit_unit, Linear.comp_smul]
  rw [mul_mulElem, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, e1,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_unit_mul, Category.comp_id]

end Scalars

end Grading

end TensorCat
