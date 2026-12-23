/-
The canonical half-braiding of the coend of a braided category and its multiplication.
-/
import Canon.Lyubashenko.Proofs.MappingClass.LegAlgebra
import Canon.Published3.Category.CentralDualCoend

/-!
# The coend as a half-braided algebra

Let `F` be the coend of the objects `b ⊗ b*` of a braided rigid category, with its multiplication
`m`, and let `λ_x : x ⊗ F ⟶ F ⊗ x` be the morphisms that are `Published3.dualCoendSlide` on the
components.

* `Published.Links.Coend.eq_insertMap`: `λ_x` in terms of the multiplication.
* `Published.Links.Coend.isAlgebra`: the coend is an algebra.
* `Published.Links.Coend.isHalfBraidedAlgebra`: an object passes a product of two factors by `λ_x`
  past one factor and by the braiding past the other.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory TensorCat Lyubashenko.MappingClass
open Published3 (dualCoendSlide IsCentralDualCoend)
open TensorCat.DrinfeldCenter (forget halfBraiding)

namespace Published.Links.Coend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]

section Multiplication

variable {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {m : F ⊗ F ⟶ F} (hF : IsDualCoend (𝟭 C) F i)
  (hm : IsDualCoendMul (𝟭 C) hF m) {x : C} {s : x ⊗ F ⟶ F ⊗ x}
  (hs : ∀ b : C, x ◁ i b ≫ s = dualCoendSlide i x b)
include hF hm hs

/-- The half-braiding of the coend in terms of its multiplication. -/
theorem eq_insertMap : s = (ρ_ (x ⊗ F)).inv ≫ (x ⊗ F) ◁ η_ (ᘁx : C) x ≫
    (α_ (x ⊗ F) (ᘁx : C) x).inv ≫ insertMap i m x ▷ x := by
  refine (hF.existsUnique_whiskerLeft_comp (ᘁx : C) x (fun b => x ◁ i b ≫ s) fun a b t => ?_).unique
    (fun _ => rfl) fun b => ?_
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    exact congrArg (fun t => x ◁ t ≫ s) (hF.1 t)
  · rw [hs]
    calc _ = (ρ_ _).inv ≫ (x ⊗ (b ⊗ (ᘁb : C))) ◁ η_ (ᘁx : C) x ≫ (α_ _ (ᘁx : C) x).inv ≫
          ((x ◁ i b) ▷ (ᘁx : C) ≫ insertMap i m x) ▷ x := by
          change x ◁ i b ≫ _ = _
          rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
          monoidal
      _ = _ := by
          rw [leg_insertMap hm.isLegMul, dualCoendSlide, nest]
          monoidal

/-- An object passes the product of two factors by the braiding past the first factor and by the
half-braiding past the second one. -/
theorem whiskerLeft_mul_comp : x ◁ m ≫ s = (α_ x F F).inv ≫ (β_ F x).inv ▷ F ≫ (α_ F x F).hom ≫
    F ◁ s ≫ (α_ F F x).inv ≫ m ▷ x := by
  have key : (x ◁ m) ▷ (ᘁx : C) ≫ insertMap i m x =
      ((α_ x F F).inv ≫ (β_ F x).inv ▷ F ≫ (α_ F x F).hom) ▷ (ᘁx : C) ≫
        (α_ F (x ⊗ F) (ᘁx : C)).hom ≫ F ◁ insertMap i m x ≫ m := by
    calc _ = (x ◁ m ≫ (β_ F x).inv) ▷ (ᘁx : C) ≫ (α_ F x (ᘁx : C)).hom ≫ F ◁ i x ≫ m := by
          rw [insertMap]; monoidal
      _ = (β_ (F ⊗ F) x).inv ▷ (ᘁx : C) ≫ (α_ (F ⊗ F) x (ᘁx : C)).hom ≫
            (m ▷ (x ⊗ (ᘁx : C)) ≫ F ◁ i x) ≫ m := by
          rw [braiding_inv_naturality_right]; monoidal
      _ = (β_ (F ⊗ F) x).inv ▷ (ᘁx : C) ≫ (α_ (F ⊗ F) x (ᘁx : C)).hom ≫ (F ⊗ F) ◁ i x ≫
            (α_ F F F).hom ≫ F ◁ m ≫ m := by
          rw [← whisker_exchange, Category.assoc, hF.isLegFamily.mul_assoc hm.isLegMul]
      _ = _ := by
          rw [braiding_tensor_left_inv, insertMap]; monoidal
  rw [eq_insertMap hF hm hs]
  calc _ = (ρ_ _).inv ≫ (x ⊗ (F ⊗ F)) ◁ η_ (ᘁx : C) x ≫ (α_ _ (ᘁx : C) x).inv ≫
        ((x ◁ m) ▷ (ᘁx : C) ≫ insertMap i m x) ▷ x := by
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
        monoidal
    _ = (ρ_ _).inv ≫ ((x ⊗ (F ⊗ F)) ◁ η_ (ᘁx : C) x ≫
          ((α_ x F F).inv ≫ (β_ F x).inv ▷ F ≫ (α_ F x F).hom) ▷ ((ᘁx : C) ⊗ x)) ≫
          (α_ _ (ᘁx : C) x).inv ≫ ((α_ F (x ⊗ F) (ᘁx : C)).hom ≫ F ◁ insertMap i m x ≫ m) ▷ x := by
        rw [key]; monoidal
    _ = _ := by
        rw [whisker_exchange]; monoidal

/-- An object passes the product of two factors by the half-braiding past the first factor and by
the braiding past the second one. -/
theorem whiskerLeft_mul_comp' : x ◁ m ≫ s = (α_ x F F).inv ≫ s ▷ F ≫ (α_ F x F).hom ≫
    F ◁ (β_ x F).hom ≫ (α_ F F x).inv ≫ m ▷ x := by
  have key : (x ◁ m) ▷ (ᘁx : C) ≫ insertMap i m x =
      (α_ x (F ⊗ F) (ᘁx : C)).hom ≫ x ◁ ((α_ F F (ᘁx : C)).hom ≫ F ◁ (β_ (ᘁx : C) F).inv) ≫
        𝟙 _ ⊗≫ insertMap i m x ▷ F ≫ m := by
    calc _ = (α_ x (F ⊗ F) (ᘁx : C)).hom ≫ x ◁ (m ▷ (ᘁx : C) ≫ (β_ (ᘁx : C) F).inv) ≫
          (α_ x (ᘁx : C) F).inv ≫ i x ▷ F ≫ m := by
          rw [insertMap_eq hF.isLegFamily hm.isLegMul]; monoidal
      _ = (α_ x (F ⊗ F) (ᘁx : C)).hom ≫ x ◁ (β_ (ᘁx : C) (F ⊗ F)).inv ≫
            (α_ x (ᘁx : C) (F ⊗ F)).inv ≫ ((x ⊗ (ᘁx : C)) ◁ m ≫ i x ▷ F) ≫ m := by
          rw [braiding_inv_naturality_left]; monoidal
      _ = (α_ x (F ⊗ F) (ᘁx : C)).hom ≫ x ◁ (β_ (ᘁx : C) (F ⊗ F)).inv ≫
            (α_ x (ᘁx : C) (F ⊗ F)).inv ≫ i x ▷ (F ⊗ F) ≫ (α_ F F F).inv ≫ m ▷ F ≫ m := by
          rw [whisker_exchange, hF.isLegFamily.mul_assoc hm.isLegMul]; simp
      _ = _ := by
          rw [braiding_tensor_right_inv, insertMap_eq hF.isLegFamily hm.isLegMul]; monoidal
  have hη : η_ (ᘁx : C) x ▷ F ≫ (α_ (ᘁx : C) x F).hom ≫ (ᘁx : C) ◁ (β_ x F).hom =
      (λ_ F).hom ≫ (ρ_ F).inv ≫ F ◁ η_ (ᘁx : C) x ≫ (α_ F (ᘁx : C) x).inv ≫
        (β_ (ᘁx : C) F).inv ▷ x ≫ (α_ (ᘁx : C) F x).hom := by
    have h := braiding_naturality_left (η_ (ᘁx : C) x) F
    rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h
    rw [← cancel_mono ((α_ (ᘁx : C) F x).inv ≫ (β_ (ᘁx : C) F).hom ▷ x ≫ (α_ F (ᘁx : C) x).hom)]
    simpa using h
  rw [eq_insertMap hF hm hs]
  calc _ = (ρ_ _).inv ≫ (x ⊗ (F ⊗ F)) ◁ η_ (ᘁx : C) x ≫ (α_ _ (ᘁx : C) x).inv ≫
        ((x ◁ m) ▷ (ᘁx : C) ≫ insertMap i m x) ▷ x := by
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ (x ⊗ F) ◁ ((λ_ F).hom ≫ (ρ_ F).inv ≫ F ◁ η_ (ᘁx : C) x ≫ (α_ F (ᘁx : C) x).inv ≫
          (β_ (ᘁx : C) F).inv ▷ x ≫ (α_ (ᘁx : C) F x).hom) ⊗≫ (insertMap i m x ▷ F ≫ m) ▷ x := by
        rw [key]; monoidal
    _ = 𝟙 _ ⊗≫ (x ⊗ F) ◁ (η_ (ᘁx : C) x ▷ F) ⊗≫ (((x ⊗ F) ⊗ (ᘁx : C)) ◁ (β_ x F).hom ≫
          insertMap i m x ▷ (F ⊗ x)) ⊗≫ m ▷ x := by
        rw [← hη]; monoidal
    _ = _ := by
        rw [whisker_exchange]; monoidal

end Multiplication

variable {Z : DrinfeldCenter C} {i : ∀ b : C, b ⊗ (ᘁb : C) ⟶ (forget C).obj Z}
  {u : 𝟙_ C ⟶ (forget C).obj Z} {m : (forget C).obj Z ⊗ (forget C).obj Z ⟶ (forget C).obj Z}

/-- **The coend is an algebra**: its multiplication is associative and `u` is a unit for it. -/
theorem isAlgebra (h : IsCentralDualCoend Z i u m) :
    u ▷ (forget C).obj Z ≫ m = (λ_ _).hom ∧ (forget C).obj Z ◁ u ≫ m = (ρ_ _).hom ∧
      m ▷ (forget C).obj Z ≫ m = (α_ _ _ _).hom ≫ (forget C).obj Z ◁ m ≫ m := by
  have hi := h.isDualCoend.isLegFamily
  have hm := h.isDualCoendMul.isLegMul
  rw [h.unit_eq]
  exact ⟨hi.coendUnit_mul hm, hi.mul_coendUnit hm, hi.mul_assoc hm⟩

/-- **The equations of a half-braided algebra**: an object `x` passes a product of two factors by
the half-braiding past the first factor and the braiding past the second one, or by the inverse of
the braiding past the first factor and the half-braiding past the second one. -/
theorem isHalfBraidedAlgebra (h : IsCentralDualCoend Z i u m) (x : C) :
    x ◁ m ≫ (halfBraiding Z x).inv =
        (α_ _ _ _).inv ≫ (halfBraiding Z x).inv ▷ (forget C).obj Z ≫ (α_ _ _ _).hom ≫
          (forget C).obj Z ◁ (β_ x ((forget C).obj Z)).hom ≫ (α_ _ _ _).inv ≫ m ▷ x ∧
      x ◁ m ≫ (halfBraiding Z x).inv =
        (α_ _ _ _).inv ≫ (β_ ((forget C).obj Z) x).inv ▷ (forget C).obj Z ≫ (α_ _ _ _).hom ≫
          (forget C).obj Z ◁ (halfBraiding Z x).inv ≫ (α_ _ _ _).inv ≫ m ▷ x :=
  ⟨whiskerLeft_mul_comp' h.isDualCoend h.isDualCoendMul (h.comp_halfBraiding_inv x),
    whiskerLeft_mul_comp h.isDualCoend h.isDualCoendMul (h.comp_halfBraiding_inv x)⟩

end Published.Links.Coend
