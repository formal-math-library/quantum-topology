/-
The structure morphisms of a BP Hopf algebra are linear for the adjoint action.
-/
import Canon.Lemmas.HandleCalculus.BPHopf.Cocommutative
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Action

/-!
# Linearity for the adjoint action

The adjoint action composes right multiplication through the antipode with left multiplication, so
counit, ribbon morphism and integral element are linear by their linearity on the two sides.
Braided cocommutativity makes the crossing with any module linear, and with it the coproduct, so
also the copairing; the integral form is invariant as the integral of the form is
unique up to its value at the integral element.

## Main results

* `HandleCalculus.BP.braiding_linear`: the crossing with a module.
* `HandleCalculus.BP.comul_linear`, `copairing_linear`, `ribbon_linear`,
  `cointegral_linear`, `integral_linear`.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.ActionAlgebra
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {X : C} [HopfObj X] {Y Z : C}

omit [BraidedCategory C] [HopfObj X] in
/-- A map linear after a linear split epimorphism is linear. -/
theorem IsLinear.of_epi {V : C} {a : X ⊗ Y ⟶ Y} {b : X ⊗ Z ⟶ Z} {c : X ⊗ V ⟶ V} {e : Y ⟶ Z}
    {f : Z ⟶ V} (he : IsLinear a b e) (s : Z ⟶ Y) (hs : s ≫ e = 𝟙 Z)
    (h : IsLinear a c (e ≫ f)) : IsLinear b c f := by
  simp only [IsLinear] at he h ⊢
  calc X ◁ f ≫ c = X ◁ s ≫ X ◁ (e ≫ f) ≫ c := by
        rw [← whiskerLeft_comp_assoc, ← Category.assoc s, hs, Category.id_comp]
    _ = X ◁ (s ≫ e) ≫ b ≫ f := by
        rw [h, ← reassoc_of% he]
        simp
    _ = b ≫ f := by rw [hs, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- A tensor action next to an element placed on the right. -/
theorem tensorAct_insert_right (b : X ⊗ Y ⟶ Y) (c : X ⊗ Z ⟶ Z) (e : 𝟙_ C ⟶ Z) :
    X ◁ ((ρ_ Y).inv ≫ Y ◁ e) ≫ tensorAct b c =
      Δ[X] ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ (β_ X Y).hom ≫ (α_ X Y X).inv ≫
        (b ⊗ₘ ((ρ_ X).inv ≫ X ◁ e ≫ c)) := by
  simp only [tensorAct, compAct, actRight, actLeft, tensorHom_def']
  calc _ = 𝟙 _ ⊗≫ (X ◁ (Y ◁ e) ≫ Δ[X] ▷ (Y ⊗ Z)) ⊗≫
        X ◁ (β_ X Y).hom ▷ Z ⊗≫ (X ⊗ Y) ◁ c ⊗≫ b ▷ Z := by monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ X ◁ ((X ⊗ Y) ◁ e ≫ (β_ X Y).hom ▷ Z) ⊗≫
        (X ⊗ Y) ◁ c ⊗≫ b ▷ Z := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [whisker_exchange]
        monoidal

/-- A tensor action with a free factor next to its unit on the left. -/
theorem tensorAct_unitNext (b : X ⊗ Y ⟶ Y) :
    X ◁ unitNext X Y ≫ tensorAct μ[X] b = Δ[X] ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ b := by
  simp only [unitNext, tensorAct, compAct, actRight, actLeft]
  calc _ = 𝟙 _ ⊗≫ (X ◁ η[X] ≫ Δ[X] ▷ X) ▷ Y ⊗≫
        X ◁ (β_ X X).hom ▷ Y ⊗≫ (X ⊗ X) ◁ b ⊗≫ μ[X] ▷ Y := by monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ X ◁ (X ◁ η[X] ≫ (β_ X X).hom) ▷ Y ⊗≫
        ((X ⊗ X) ◁ b ≫ μ[X] ▷ Y) := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ (X ◁ η[X] ≫ μ[X]) ▷ (X ⊗ Y) ⊗≫ X ◁ b := by
        rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right,
          whisker_exchange]
        monoidal
    _ = _ := by
        rw [MonObj.mul_one]
        monoidal

/-- Convolution of a map of two arguments with one of the first argument. -/
def convRight {A : C} [MonObj A] (F : X ⊗ Y ⟶ A) (g : X ⟶ A) : X ⊗ Y ⟶ A :=
  Δ[X] ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ (β_ X Y).hom ≫ (α_ X Y X).inv ≫ (F ⊗ₘ g) ≫ μ[A]

/-- Convolution with an invertible map can be undone. -/
theorem convRight_cancel {A : C} [MonObj A] (F : X ⊗ Y ⟶ A) {g g' : X ⟶ A}
    (hg : Δ[X] ≫ (g ⊗ₘ g') ≫ μ[A] = ε[X] ≫ η[A]) : convRight (convRight F g) g' = F := by
  have m : μ[A] ▷ A ≫ μ[A] = (α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A] := MonObj.mul_assoc A
  calc _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ (X ◁ (β_ X Y).hom ≫ Δ[X] ▷ (Y ⊗ X)) ⊗≫
        X ◁ (β_ X Y).hom ▷ X ⊗≫ F ▷ (X ⊗ X) ⊗≫ A ◁ g ▷ X ⊗≫
        (μ[A] ▷ X ≫ A ◁ g') ⊗≫ μ[A] := by
        simp only [convRight, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ Δ[X] ▷ X ≫ (α_ X X X).hom) ▷ Y ⊗≫
        X ◁ (X ◁ (β_ X Y).hom ⊗≫ (β_ X Y).hom ▷ X) ⊗≫ F ▷ (X ⊗ X) ⊗≫ A ◁ g ▷ X ⊗≫
        (μ[A] ▷ X ≫ A ◁ g') ⊗≫ μ[A] := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ X ◁ (Δ[X] ▷ Y ≫ (β_ (X ⊗ X) Y).hom) ⊗≫ F ▷ (X ⊗ X) ⊗≫
        A ◁ (g ▷ X ≫ A ◁ g') ⊗≫ (μ[A] ▷ A ≫ μ[A]) := by
        rw [← ComonObj.comul_assoc, ← whisker_exchange μ[A] g',
          BraidedCategory.braiding_tensor_left_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ X ◁ (β_ X Y).hom ⊗≫ ((X ⊗ Y) ◁ Δ[X] ≫ F ▷ (X ⊗ X)) ⊗≫
        A ◁ ((g ⊗ₘ g') ≫ μ[A]) ⊗≫ μ[A] := by
        rw [BraidedCategory.braiding_naturality_left, m, tensorHom_def g g']
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ X ◁ (β_ X Y).hom ⊗≫ F ▷ X ⊗≫
        A ◁ (Δ[X] ≫ (g ⊗ₘ g') ≫ μ[A]) ⊗≫ μ[A] := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ X ◁ (β_ X Y).hom ⊗≫ (F ▷ X ≫ A ◁ ε[X]) ⊗≫
        (A ◁ η[A] ≫ μ[A]) := by
        rw [hg]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ X ◁ ((β_ X Y).hom ≫ Y ◁ ε[X]) ⊗≫ F := by
        rw [← whisker_exchange, MonObj.mul_one]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ ε[X]) ▷ Y ⊗≫ F := by
        rw [← BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]
        monoidal
    _ = _ := by
        rw [ComonObj.comul_counit]
        monoidal

/-- An action composed with a map can be undone by acting with the antipode. -/
theorem IsModule.act_cancel {a : X ⊗ Z ⟶ Z} (ha : IsModule a) (K : X ⊗ Y ⟶ Z) :
    Δ[X] ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ (Δ[X] ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ K ≫ a) ≫ 𝒮[X] ▷ Z ≫ a =
      K := by
  have e : X ◁ a ≫ a = (α_ X X Z).inv ≫ μ[X] ▷ Z ≫ a := by
    rw [ha.mul_act, Iso.inv_hom_id_assoc]
  calc _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ Δ[X]) ▷ Y ⊗≫ X ◁ (X ◁ K) ⊗≫ (X ◁ a ≫ 𝒮[X] ▷ Z) ⊗≫ a := by
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ Δ[X]) ▷ Y ⊗≫ (X ◁ (X ◁ K) ≫ 𝒮[X] ▷ (X ⊗ Z)) ⊗≫
        (X ◁ a ≫ a) := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ Δ[X]) ▷ Y ⊗≫ 𝒮[X] ▷ (X ⊗ (X ⊗ Y)) ⊗≫
        ((X ⊗ X) ◁ K ≫ μ[X] ▷ Z) ≫ a := by
        rw [whisker_exchange, e]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ (Δ[X] ≫ 𝒮[X] ▷ X ≫ μ[X]) ▷ X) ▷ Y ⊗≫ X ◁ K ≫ a := by
        rw [whisker_exchange, ComonObj.comul_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ ε[X] ▷ X) ▷ Y ⊗≫ (η[X] ▷ (X ⊗ Y) ≫ X ◁ K) ≫ a := by
        rw [HopfObj.antipode_left]
        monoidal
    _ = 𝟙 _ ⊗≫ K ⊗≫ (η[X] ▷ Z ≫ a) := by
        rw [← whisker_exchange, ComonObj.counit_comul]
        monoidal
    _ = _ := by
        rw [ha.one_act]
        monoidal

/-- The counit is linear for the adjoint action. -/
theorem counit_linear : IsLinear (adjointAct X) (trivialAct X (𝟙_ C)) ε[X] := by
  have hl : IsLinear μ[X] (trivialAct X (𝟙_ C)) ε[X] := by
    simp only [IsLinear, trivialAct, Bimon.mul_counit, tensorHom_def']
    monoidal
  have hr : IsLinear (rightAct X) (trivialAct X (𝟙_ C)) ε[X] := by
    simp only [IsLinear, trivialAct, rightAct, Category.assoc, Bimon.mul_counit]
    rw [← id_tensorHom X 𝒮[X], tensorHom_comp_tensorHom_assoc, Category.id_comp,
      HopfObj.antipode_counit, ← BraidedCategory.braiding_naturality_assoc, tensorHom_def']
    simp [unitors_equal, unitors_inv_equal]
  simpa only [adjointAct, compAct_trivial_left] using hr.compose hl

/-- The antipode is linear for the adjoint action if the coproduct is. -/
theorem IsLinear.antipode
    (h : IsLinear (adjointAct X) (tensorAct (adjointAct X) (adjointAct X)) Δ[X]) :
    IsLinear (adjointAct X) (adjointAct X) 𝒮[X] := by
  let f := Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X]
  let g := Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (𝒮[X] ▷ X ≫ μ[X])
  have hf : IsLinear (tensorAct (adjointAct X) (adjointAct X))
      (tensorAct (adjointAct X) (adjointAct X)) f := by
    simp only [f, ← tensorHom_id, ← id_tensorHom]
    exact ((h.tensor (IsLinear.id _)).comp (associator_linear.comp
      ((IsLinear.id _).tensor mul_linear_adjoint_adjoint)))
  have hgf : g ≫ f = 𝟙 _ := by
    have h₁ := generate_left (X := X) IsModule.mul
    rw [tensorAct_unitNext] at h₁
    exact h₁
  have hfg : f ≫ g = 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ (X ◁ μ[X] ≫ Δ[X] ▷ X) ⊗≫ X ◁ (𝒮[X] ▷ X ≫ μ[X]) := by monoidal
      _ = 𝟙 _ ⊗≫ (Δ[X] ≫ Δ[X] ▷ X ≫ (α_ X X X).hom) ▷ X ⊗≫
          X ◁ (X ◁ μ[X] ≫ 𝒮[X] ▷ X) ⊗≫ X ◁ μ[X] := by
          rw [whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ Δ[X]) ▷ X ⊗≫ X ◁ (𝒮[X] ▷ (X ⊗ X)) ⊗≫
          X ◁ ((α_ X X X).hom ≫ X ◁ μ[X] ≫ μ[X]) := by
          rw [← ComonObj.comul_assoc, whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ (Δ[X] ≫ 𝒮[X] ▷ X ≫ μ[X])) ▷ X ⊗≫ X ◁ μ[X] := by
          rw [← MonObj.mul_assoc]
          monoidal
      _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ ε[X]) ▷ X ⊗≫ X ◁ (η[X] ▷ X ≫ μ[X]) := by
          rw [HopfObj.antipode_left]
          monoidal
      _ = _ := by
          rw [ComonObj.comul_counit, MonObj.one_mul]
          monoidal
  have e : 𝒮[X] = (ρ_ X).inv ≫ (𝟙 X ⊗ₘ η[X]) ≫ g ≫ (ε[X] ⊗ₘ 𝟙 X) ≫ (λ_ X).hom := by
    symm
    calc _ = 𝟙 _ ⊗≫ (X ◁ η[X] ≫ Δ[X] ▷ X) ⊗≫
          (X ◁ (𝒮[X] ▷ X ≫ μ[X]) ≫ ε[X] ▷ X) ⊗≫ 𝟙 _ := by
          simp only [g, id_tensorHom, tensorHom_id]
          monoidal
      _ = 𝟙 _ ⊗≫ (Δ[X] ≫ ε[X] ▷ X) ⊗≫ (X ◁ η[X] ≫ 𝒮[X] ▷ X) ⊗≫ μ[X] := by
          rw [whisker_exchange, whisker_exchange]
          calc _ = 𝟙 _ ⊗≫ Δ[X] ⊗≫ ((X ⊗ X) ◁ η[X] ≫ ε[X] ▷ X ▷ X) ⊗≫
                𝒮[X] ▷ X ⊗≫ μ[X] := by monoidal
            _ = _ := by
                rw [whisker_exchange]
                monoidal
      _ = 𝟙 _ ⊗≫ (Δ[X] ≫ ε[X] ▷ X) ⊗≫ 𝒮[X] ⊗≫ (X ◁ η[X] ≫ μ[X]) := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by
          rw [ComonObj.counit_comul, MonObj.mul_one]
          monoidal
  rw [e]
  exact (rightUnitor_linear.inverse (Iso.hom_inv_id _) (Iso.inv_hom_id _)).comp
    (((IsLinear.id _).tensor one_linear).comp ((hf.inverse hfg hgf).comp
      ((counit_linear.tensor (IsLinear.id _)).comp leftUnitor_linear)))

end HandleCalculus.FreeBP

namespace HandleCalculus.BP

open HandleCalculus.FreeBP CategoryTheory.BPHopfObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}
  (H : BPHopfObj X)

/-- The inverse crossing of a free factor and the adjoint one is linear. -/
theorem braidingInv_linear_mul : letI := H.hopf
    IsLinear (tensorAct μ[X] (adjointAct X)) (tensorAct (adjointAct X) μ[X]) (β_ X X).inv := by
  let := H.hopf
  refine IsLinear.of_generate_left IsModule.adjoint (IsModule.adjoint.tensor IsModule.mul) ?_
  have e : unitNext X X ≫ (β_ X X).inv = nextUnit X X := by
    simp only [unitNext, nextUnit, Category.assoc]
    rw [BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right]
    simp
  have h := adOp_cocomm H
  rw [adOp_eq] at h
  rw [e, nextUnit, tensorAct_insert_right, reassoc_of% (tensorAct_unitNext (adjointAct X)),
    MonObj.mul_one, Iso.inv_hom_id, tensorHom_id]
  exact h

/-- The crossing of the adjoint factor with any module is linear. -/
theorem braiding_linear {Z : C} (b : letI := H.hopf; X ⊗ Z ⟶ Z) : letI := H.hopf
    IsModule b → IsLinear (tensorAct (adjointAct X) b) (tensorAct b (adjointAct X))
      (β_ X Z).hom := by
  let := H.hopf
  intro hb
  set a := adjointAct X
  have hβ := (braidingInv_linear_mul H).inverse (Iso.inv_hom_id _) (Iso.hom_inv_id _)
  have hq : IsLinear (tensorAct μ[X] (trivialAct X Z)) b b := by
    simp only [IsLinear, tensorAct_trivial_right, actLeft, Category.assoc, hb.mul_act,
      Iso.inv_hom_id_assoc]
  have hz : IsLinear (tensorAct a (trivialAct X Z)) (tensorAct (trivialAct X Z) a)
      (β_ X Z).hom := by
    simp only [IsLinear, tensorAct_trivial_left, tensorAct_trivial_right, actLeft, actRight,
      Category.assoc]
    rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
    simp
  have s : ((ρ_ X).inv ≫ X ◁ η[X]) ▷ Z ≫ (α_ X X Z).hom ≫ X ◁ b = 𝟙 (X ⊗ Z) := by
    simp only [comp_whiskerRight, whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp, hb.one_act]
    monoidal
  refine IsLinear.of_epi ((IsLinear.id a).tensor hq)
    (((ρ_ X).inv ≫ X ◁ η[X]) ▷ Z ≫ (α_ X X Z).hom) (by simpa [id_tensorHom] using s) ?_
  rw [id_tensorHom, BraidedCategory.braiding_naturality_right,
    BraidedCategory.braiding_tensor_right_hom, ← tensorHom_id, ← id_tensorHom, ← tensorHom_id]
  simp only [Category.assoc]
  exact (associator_linear.inverse (Iso.hom_inv_id _) (Iso.inv_hom_id _)).comp
    ((hβ.tensor (IsLinear.id _)).comp (associator_linear.comp
      (((IsLinear.id _).tensor hz).comp
        ((associator_linear.inverse (Iso.hom_inv_id _) (Iso.inv_hom_id _)).comp
          (hq.tensor (IsLinear.id a))))))

/-- The coproduct is linear for the adjoint action. -/
theorem comul_linear : letI := H.hopf
    IsLinear (adjointAct X) (tensorAct (adjointAct X) (adjointAct X)) Δ[X] := by
  let := H.hopf
  set a := adjointAct X
  have hμ : IsLinear (tensorAct a μ[X]) μ[X] μ[X] := IsModule.mul.act_linear
  have hm : IsLinear (tensorAct (tensorAct a a) (tensorAct μ[X] μ[X]))
      (tensorAct μ[X] μ[X]) μ[X ⊗ X] := by
    rw [MonObj.tensorObj.mul_def, tensorμ]
    simp only [← tensorHom_id, ← id_tensorHom, Category.assoc]
    exact associator_linear.comp
      (((IsLinear.id a).tensor (associator_linear.inverse (Iso.hom_inv_id _) (Iso.inv_hom_id _))).comp
        (((IsLinear.id a).tensor ((braiding_linear H μ[X] IsModule.mul).tensor
          (IsLinear.id _))).comp
          (((IsLinear.id a).tensor associator_linear).comp
            ((associator_linear.inverse (Iso.hom_inv_id _) (Iso.inv_hom_id _)).comp
              (hμ.tensor hμ)))))
  have hΔ : X ◁ Δ[X] ≫ tensorAct μ[X] μ[X] = μ[X] ≫ Δ[X] := by
    simp only [tensorAct_eq, BimonObj.mul_comul, pairAct, tensorHom_def', Category.assoc]
  have hg : Δ[X] ≫ (Δ[X] ⊗ₘ (𝒮[X] ≫ Δ[X])) ≫ μ[X ⊗ X] = ε[X] ≫ η[X ⊗ X] := by
    rw [← Category.id_comp (Δ[X]), ← tensorHom_comp_tensorHom, MonObj.tensorObj.mul_def]
    simp only [Category.id_comp, Category.assoc, ← BimonObj.mul_comul, id_tensorHom]
    rw [reassoc_of% (HopfObj.antipode_right X), BimonObj.one_comul]
  have hu : (ρ_ X).inv ≫ X ◁ η[X ⊗ X] ≫ tensorAct μ[X] μ[X] = Δ[X] := by
    rw [← BimonObj.one_comul, MonoidalCategory.whiskerLeft_comp, Category.assoc, hΔ,
      MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]
  have h₁ : convRight (a ≫ Δ[X]) Δ[X] = μ[X] ≫ Δ[X] := by
    rw [← Category.id_comp Δ[X], convRight, ← tensorHom_comp_tensorHom,
      MonObj.tensorObj.mul_def]
    simp only [Category.id_comp, Category.assoc, ← BimonObj.mul_comul]
    have := congrArg (X ◁ ((ρ_ X).inv ≫ X ◁ η[X]) ≫ ·) hμ
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, MonObj.mul_one,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp] at this
    rw [← Category.assoc (X ◁ _), tensorAct_insert_right, MonObj.mul_one, Iso.inv_hom_id] at this
    simpa using (congrArg (· ≫ Δ[X]) this).symm
  have h₂ : convRight (X ◁ Δ[X] ≫ tensorAct a a) Δ[X] = μ[X] ≫ Δ[X] := by
    have e : Δ[X] ≫ (ρ_ (X ⊗ X)).inv ≫ (X ⊗ X) ◁ η[X ⊗ X] ≫ μ[X ⊗ X] = Δ[X] := by
      rw [MonObj.mul_one, Iso.inv_hom_id, Category.comp_id]
    conv_rhs => rw [← hΔ, ← e]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hm, ← MonoidalCategory.whiskerLeft_comp_assoc (f := (ρ_ (X ⊗ X)).inv),
      reassoc_of% (tensorAct_insert_right (tensorAct a a) (tensorAct μ[X] μ[X]) η[X ⊗ X]), hu,
      convRight, ← Category.id_comp Δ[X], ← tensorHom_comp_tensorHom]
    calc _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫ (X ◁ Δ[X]) ▷ X ⊗≫
          (tensorAct a a ⊗ₘ Δ[X]) ≫ μ[X ⊗ X] := by
          simp only [Category.id_comp, tensorHom_id]
          monoidal
      _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ X ◁ ((β_ X X).hom ≫ Δ[X] ▷ X) ⊗≫
          (tensorAct a a ⊗ₘ Δ[X]) ≫ μ[X ⊗ X] := by monoidal
      _ = 𝟙 _ ⊗≫ (Δ[X] ▷ X ≫ (X ⊗ X) ◁ Δ[X]) ⊗≫ X ◁ (β_ X (X ⊗ X)).hom ⊗≫
          (tensorAct a a ⊗ₘ Δ[X]) ≫ μ[X ⊗ X] := by
          rw [← BraidedCategory.braiding_naturality_right]
          monoidal
      _ = _ := by
          rw [← whisker_exchange]
          monoidal
  have := congrArg (convRight · (𝒮[X] ≫ Δ[X])) (h₁.trans h₂.symm)
  simp only [convRight_cancel _ hg] at this
  exact this.symm

/-- The ribbon morphism is linear for the adjoint action. -/
theorem ribbon_linear : letI := H.hopf
    IsLinear (adjointAct X) (adjointAct X) H.ribbon.hom := by
  let := H.hopf
  have hl : IsLinear μ[X] μ[X] H.ribbon.hom := mul_ribbon' H
  have hr : IsLinear (rightAct X) (rightAct X) H.ribbon.hom := by
    simp only [IsLinear, rightAct, Category.assoc]
    rw [BraidedCategory.braiding_naturality_right_assoc, ← whisker_exchange_assoc, H.ribbon_mul]
  exact hr.compose hl

/-- The inverse ribbon morphism is linear for the adjoint action. -/
theorem ribbonInv_linear : letI := H.hopf
    IsLinear (adjointAct X) (adjointAct X) H.ribbon.inv :=
  letI := H.hopf
  (ribbon_linear H).inverse (Iso.hom_inv_id _) (Iso.inv_hom_id _)

/-- The copairing is invariant under the adjoint action. -/
theorem copairing_linear : letI := H.hopf
    IsLinear (trivialAct X (𝟙_ C)) (tensorAct (adjointAct X) (adjointAct X)) H.copairing := by
  let := H.hopf
  rw [H.copairing_eq]
  exact one_linear.comp ((ribbonInv_linear H).comp
    ((comul_linear H).comp ((ribbon_linear H).tensor (ribbon_linear H))))

/-- The integral element is invariant under the adjoint action. -/
theorem cointegral_linear : letI := H.hopf
    IsLinear (trivialAct X (𝟙_ C)) (adjointAct X) H.cointegral := by
  let := H.hopf
  have hl : IsLinear (trivialAct X (𝟙_ C)) μ[X] H.cointegral := by
    have h := (integrals H).mul_Lam
    simp only [IsLinear, trivialAct]
    rw [← cancel_epi (ρ_ X).inv]
    simpa [integrals, unitors_equal] using h
  have hr : IsLinear (trivialAct X (𝟙_ C)) (rightAct X) H.cointegral := by
    simp only [IsLinear, trivialAct, rightAct]
    rw [BraidedCategory.braiding_naturality_right_assoc, braiding_tensorUnit_right,
      ← whisker_exchange_assoc, ← cancel_epi (ρ_ X).inv]
    calc _ = 𝒮[X] ≫ (λ_ X).inv ≫ H.cointegral ▷ X ≫ μ[X] := by simp
      _ = _ := by
          rw [H.cointegral_mul, reassoc_of% (HopfObj.antipode_counit X)]
          simp [unitors_equal]
  simpa only [adjointAct, compAct_trivial_left] using hr.compose hl

/-- The integral form is invariant under the adjoint action. -/
theorem integral_linear : letI := H.hopf
    IsLinear (adjointAct X) (trivialAct X (𝟙_ C)) H.integral := by
  let := H.hopf
  set a := adjointAct X
  set G := a ≫ H.integral with hG
  have hone : ∀ K : X ⊗ X ⟶ 𝟙_ C, Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (K ≫ η[X]) ≫ a =
      K ≫ η[X] := fun K => by
    have h := one_linear (X := X)
    simp only [IsLinear] at h
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h, trivialAct]
    calc _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ (X ◁ K ≫ ε[X] ▷ 𝟙_ C) ⊗≫ η[X] := by monoidal
      _ = 𝟙 _ ⊗≫ (Δ[X] ≫ ε[X] ▷ X) ▷ X ⊗≫ K ⊗≫ η[X] := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by
          rw [ComonObj.counit_comul]
          monoidal
  have hP : X ◁ Δ[X] ⊗≫ (β_ X X).hom ▷ X ⊗≫ X ◁ G ≫ (ρ_ X).hom = G ≫ η[X] := by
    have h₁ : Δ[X] ▷ X ≫ (α_ X X X).hom ≫
        X ◁ (X ◁ Δ[X] ⊗≫ (β_ X X).hom ▷ X ⊗≫ X ◁ G ≫ (ρ_ X).hom) ≫ a = G ≫ η[X] := by
      calc _ = 𝟙 _ ⊗≫ (Δ[X] ▷ X ≫ (X ⊗ X) ◁ Δ[X]) ⊗≫ X ◁ ((β_ X X).hom ▷ X) ⊗≫
            ((X ⊗ X) ◁ G ≫ a ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ (X ◁ Δ[X] ≫ Δ[X] ▷ (X ⊗ X)) ⊗≫ X ◁ ((β_ X X).hom ▷ X) ⊗≫
            a ▷ (X ⊗ X) ⊗≫ X ◁ (a ≫ H.integral) ⊗≫ 𝟙 _ := by
            rw [whisker_exchange, ← whisker_exchange Δ[X] Δ[X]]
            monoidal
        _ = (X ◁ Δ[X] ≫ tensorAct a a) ≫ X ◁ H.integral ≫ (ρ_ X).hom := by
            rw [tensorAct_eq, pairAct, tensorμ, tensorHom_def]
            monoidal
        _ = _ := by
            have h : X ◁ Δ[X] ≫ tensorAct a a = a ≫ Δ[X] := comul_linear H
            rw [h, Category.assoc, H.comul_integral, hG, Category.assoc]
    have h₂ := congrArg
      (fun K => Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ K ≫ 𝒮[X] ▷ X ≫ a) (h₁.trans (hone G).symm)
    rwa [IsModule.adjoint.act_cancel, IsModule.adjoint.act_cancel] at h₂
  have hΛ : (ρ_ X).inv ≫ X ◁ H.cointegral ≫ G = ε[X] := by
    have h : X ◁ H.cointegral ≫ a = trivialAct X (𝟙_ C) ≫ H.cointegral := cointegral_linear H
    rw [hG, reassoc_of% h, H.cointegral_integral, trivialAct]
    monoidal
  have hz := (integrals H).zigzag_left
  rw [IsLinear, ← hG]
  symm
  calc G = X ◁ ((ρ_ X).inv ≫ X ◁ (integrals H).coev ≫ (α_ X X X).inv ≫
        (integrals H).ev ▷ X ≫ (λ_ X).hom) ≫ G := by
        rw [hz, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = 𝟙 _ ⊗≫ X ◁ X ◁ (H.cointegral ≫ Δ[X]) ⊗≫ X ◁ (X ◁ 𝒮[X]) ▷ X ⊗≫
        (X ◁ (μ[X] ≫ H.integral) ≫ (β_ X (𝟙_ C)).hom) ▷ X ⊗≫ G := by
        simp only [Integrals.ev, Integrals.coev, integrals, braiding_tensorUnit_right]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ X ◁ (H.cointegral ≫ Δ[X]) ⊗≫ X ◁ (X ◁ 𝒮[X]) ▷ X ⊗≫
        (β_ X (X ⊗ X)).hom ▷ X ⊗≫ ((μ[X] ≫ H.integral) ▷ (X ⊗ X) ≫ 𝟙_ C ◁ G) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_right]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ X ◁ (H.cointegral ≫ Δ[X]) ⊗≫
        (X ◁ (X ◁ 𝒮[X]) ≫ (β_ X (X ⊗ X)).hom) ▷ X ⊗≫ (X ⊗ X) ◁ G ⊗≫ μ[X] ≫ H.integral := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ X ◁ (H.cointegral ≫ Δ[X]) ⊗≫ (β_ X X).hom ▷ (X ⊗ X) ⊗≫
        X ◁ (β_ X X).hom ▷ X ⊗≫ X ◁ (𝒮[X] ▷ (X ⊗ X) ≫ X ◁ G) ⊗≫ μ[X] ≫ H.integral := by
        rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ X) ◁ (H.cointegral ≫ Δ[X]) ≫ (β_ X X).hom ▷ (X ⊗ X)) ⊗≫
        X ◁ ((β_ X X).hom ▷ X) ⊗≫ X ◁ (X ◁ G) ⊗≫ X ◁ 𝒮[X] ⊗≫ μ[X] ≫ H.integral := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (β_ X X).hom ⊗≫ X ◁ (X ◁ H.cointegral ≫
        (X ◁ Δ[X] ⊗≫ (β_ X X).hom ▷ X ⊗≫ X ◁ G ≫ (ρ_ X).hom) ≫ 𝒮[X]) ≫
          μ[X] ≫ H.integral := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (β_ X X).hom ⊗≫ X ◁ (((ρ_ X).inv ≫ X ◁ H.cointegral ≫ G) ≫ η[X]) ≫
          μ[X] ≫ H.integral := by
        rw [hP]
        simp only [Category.assoc, HopfObj.one_antipode]
        monoidal
    _ = 𝟙 _ ⊗≫ ((β_ X X).hom ≫ X ◁ ε[X]) ⊗≫ (X ◁ η[X] ≫ μ[X]) ≫ H.integral := by
        rw [hΛ]
        monoidal
    _ = 𝟙 _ ⊗≫ (ε[X] ▷ X ≫ 𝟙_ C ◁ H.integral) ⊗≫ 𝟙 _ := by
        rw [← BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left, MonObj.mul_one]
        monoidal
    _ = _ := by
        rw [← whisker_exchange, trivialAct]
        monoidal

end HandleCalculus.BP
