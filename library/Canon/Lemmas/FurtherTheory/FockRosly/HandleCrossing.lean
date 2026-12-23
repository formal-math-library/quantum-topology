/-
The crossings of handles for a braiding and for its inverse.
-/
import Canon.Lemmas.CoendAlgebra.LevelBraiding
import Canon.Lemmas.FurtherTheory.Evaluation
import Canon.Lemmas.Pivotal.BraidedMate

/-!
# Crossings of handles

The algebra of a gluing pattern exchanges two handles by the crossing of two pairs of strands, and
multiplies two elements of one handle by the braid of the coend algebra. For the inverse braiding
these braids are the crossings of nested, linked and unlinked handles that exchange the holonomies
of a ciliated graph, and the braid that carries both legs of a second holonomy past the target leg
of the first.

## Main results

* `FurtherTheory.FockRosly.inversePairCrossing_unlinked`, `inversePairCrossing_nested` and
  `inversePairCrossing_linked`: the crossings for the inverse braiding.
* `FurtherTheory.FockRosly.dualMap_braiding_tensorForm`: the transpose of the braiding of weight
  representations is the braiding of their duals.
-/

open PowerSeries CategoryTheory MonoidalCategory BraidedCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep

noncomputable section

namespace FurtherTheory.FockRosly

section Braids

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] (X X' Y Y' : C)

/-- The crossing of nested handles with legs `X`, `X'` and `Y`, `Y'`. -/
def nestedCrossing : (X ⊗ X') ⊗ (Y ⊗ Y') ⟶ (Y ⊗ Y') ⊗ (X ⊗ X') :=
  𝟙 _ ⊗≫ X ◁ (β_ (Y ⊗ Y') X').inv ⊗≫ (β_ X (Y ⊗ Y')).hom ▷ X' ⊗≫ 𝟙 _

/-- The crossing of linked handles with legs `X`, `X'` and `Y`, `Y'`. -/
def linkedCrossing : (X ⊗ X') ⊗ (Y ⊗ Y') ⟶ (Y ⊗ Y') ⊗ (X ⊗ X') :=
  𝟙 _ ⊗≫ X ◁ (β_ Y X').inv ▷ Y' ⊗≫ X ◁ Y ◁ (β_ X' Y').hom ⊗≫ (β_ X (Y ⊗ Y')).hom ▷ X' ⊗≫ 𝟙 _

/-- The legs `Y`, `Y'` of the second factor pass the second leg of the first. -/
def loopCrossing : (X ⊗ X') ⊗ (Y ⊗ Y') ⟶ (X ⊗ Y) ⊗ (Y' ⊗ X') :=
  𝟙 _ ⊗≫ X ◁ (β_ (Y ⊗ Y') X').inv ⊗≫ 𝟙 _

/-- The first leg of the second factor passes the second leg of the first. -/
def innerCrossing : (X ⊗ X') ⊗ (Y ⊗ Y') ⟶ (X ⊗ Y) ⊗ (X' ⊗ Y') :=
  𝟙 _ ⊗≫ X ◁ (β_ Y X').inv ▷ Y' ⊗≫ 𝟙 _

theorem loopCrossing_eq : loopCrossing X X' Y Y' =
    (α_ X X' (Y ⊗ Y')).hom ≫ X ◁ (β_ (Y ⊗ Y') X').inv ≫ X ◁ (α_ Y Y' X').hom ≫
      (α_ X Y (Y' ⊗ X')).inv := by
  simp only [loopCrossing, monoidalComp]
  monoidal

theorem nestedCrossing_eq : nestedCrossing X X' Y Y' =
    (α_ X X' (Y ⊗ Y')).hom ≫ X ◁ (β_ (Y ⊗ Y') X').inv ≫ (α_ X (Y ⊗ Y') X').inv ≫
      (β_ X (Y ⊗ Y')).hom ▷ X' ≫ (α_ (Y ⊗ Y') X X').hom := by
  simp only [nestedCrossing, monoidalComp]
  monoidal

theorem linkedCrossing_eq : linkedCrossing X X' Y Y' =
    (α_ X X' (Y ⊗ Y')).hom ≫ X ◁ ((α_ X' Y Y').inv ≫ (β_ Y X').inv ▷ Y' ≫ (α_ Y X' Y').hom ≫
      Y ◁ (β_ X' Y').hom ≫ (α_ Y Y' X').inv) ≫ (α_ X (Y ⊗ Y') X').inv ≫
        (β_ X (Y ⊗ Y')).hom ▷ X' ≫ (α_ (Y ⊗ Y') X X').hom := by
  simp only [linkedCrossing, monoidalComp]
  monoidal

theorem loopCrossing_eq_comp :
    loopCrossing X X' Y Y' = innerCrossing X X' Y Y' ≫ (X ⊗ Y) ◁ (β_ Y' X').inv := by
  rw [loopCrossing, braiding_tensor_left_inv, innerCrossing]
  monoidal

/-- The braid of the product of the coend algebra, for the inverse braiding. -/
abbrev inverseCoendBraid : (X ⊗ X') ⊗ (Y ⊗ Y') ⟶ (Y ⊗ X) ⊗ (X' ⊗ Y') :=
  @coendBraid C _ _ (reverseBraiding C) X X' Y Y'

theorem inverseCoendBraid_eq :
    inverseCoendBraid X X' Y Y' = innerCrossing X X' Y Y' ≫ (β_ Y X).inv ▷ (X' ⊗ Y') := by
  refine Eq.trans (b := (α_ (X ⊗ X') Y Y').inv ≫ (β_ Y (X ⊗ X')).inv ▷ Y' ≫
    (α_ Y (X ⊗ X') Y').hom ≫ Y ◁ (α_ X X' Y').hom ≫ (α_ Y X (X' ⊗ Y')).inv) rfl ?_
  rw [braiding_tensor_right_inv, innerCrossing]
  monoidal

variable {L : Type*} [LinearOrder L]

/-- The crossing of two pairs of strands at the levels `p` and `q`, for the inverse braiding. -/
abbrev inversePairCrossing (p q : L × L) : (X ⊗ X') ⊗ (Y ⊗ Y') ≅ (Y ⊗ Y') ⊗ (X ⊗ X') :=
  @pairCrossing C _ _ (reverseBraiding C) L _ p q X X' Y Y'

variable {p q : L × L}

theorem inversePairCrossing_unlinked (h₁ : p.1 < p.2) (h₂ : p.2 < q.1) (h₃ : q.1 < q.2) :
    (inversePairCrossing X X' Y Y' p q).hom = (β_ (X ⊗ X') (Y ⊗ Y')).hom := by
  rw [inversePairCrossing, ← @pairCrossing_symm C _ _ (reverseBraiding C) L _ q p
    ⟨(h₁.trans h₂).ne', h₂.ne', (h₁.trans (h₂.trans h₃)).ne', (h₂.trans h₃).ne'⟩,
    @pairCrossing_eq_braiding C _ _ (reverseBraiding C) L _ q p h₁ h₂ h₃]
  rfl

theorem inversePairCrossing_nested (h₁ : p.1 < q.1) (h₂ : q.1 < q.2) (h₃ : q.2 < p.2) :
    (inversePairCrossing X X' Y Y' p q).hom = nestedCrossing X X' Y Y' := by
  rw [inversePairCrossing, ← @pairCrossing_symm C _ _ (reverseBraiding C) L _ q p
    ⟨h₁.ne', (h₂.trans h₃).ne, (h₁.trans h₂).ne', h₃.ne⟩,
    @pairCrossing_eq_nestedBraid C _ _ (reverseBraiding C) L _ q p h₁ h₂ h₃, nestedCrossing_eq]
  simp only [nestedBraid, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc]
  rfl

theorem inversePairCrossing_linked (h₁ : p.1 < q.1) (h₂ : q.1 < p.2) (h₃ : p.2 < q.2) :
    (inversePairCrossing X X' Y Y' p q).hom = linkedCrossing X X' Y Y' := by
  rw [inversePairCrossing, ← @pairCrossing_symm C _ _ (reverseBraiding C) L _ q p
    ⟨h₁.ne', h₂.ne, (h₁.trans (h₂.trans h₃)).ne', h₃.ne'⟩,
    @pairCrossing_eq_linkedBraid C _ _ (reverseBraiding C) L _ q p h₁ h₂ h₃, linkedCrossing_eq]
  refine Eq.trans (b := (α_ X X' (Y ⊗ Y')).hom ≫ X ◁ ((α_ X' Y Y').inv ≫ (β_ Y X').inv ▷ Y' ≫
    (α_ Y X' Y').hom) ≫ (α_ X Y (X' ⊗ Y')).inv ≫ ((β_ X Y).hom ⊗ₘ (β_ X' Y').hom) ≫
      (α_ Y X (Y' ⊗ X')).hom ≫ Y ◁ ((α_ X Y' X').inv ≫ (β_ X Y').hom ▷ X' ≫ (α_ Y' X X').hom) ≫
        (α_ Y Y' (X ⊗ X')).inv) ?_ ?_
  · simp only [linkedBraid, Iso.symm_hom, Category.assoc, tensorμ, tensorδ,
      MonoidalCategory.whiskerLeft_comp]
    rfl
  · rw [braiding_tensor_right_hom, tensorHom_def']
    monoidal

/-- The crossings of two pairs undo each other. -/
theorem inversePairCrossing_comp (h : IsApart p q) :
    (inversePairCrossing X X' Y Y' p q).hom ≫ (inversePairCrossing Y Y' X X' q p).hom = 𝟙 _ := by
  rw [inversePairCrossing, inversePairCrossing,
    ← @pairCrossing_symm C _ _ (reverseBraiding C) L _ p q h, Iso.symm_hom, Iso.hom_inv_id]

omit [LinearOrder L] in
theorem braiding_inv_comp_cap (A B Y : C) (e : A ⊗ B ⟶ 𝟙_ C) :
    (β_ Y A).inv ▷ B ≫ (α_ Y A B).hom ≫ Y ◁ e ≫ (ρ_ Y).hom =
      (α_ A Y B).hom ≫ A ◁ (β_ Y B).hom ≫ (α_ A B Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom := by
  have h1 : e ▷ Y ≫ (λ_ Y).hom = (β_ Y (A ⊗ B)).inv ≫ Y ◁ e ≫ (ρ_ Y).hom := by
    rw [← braiding_inv_naturality_left_assoc]
    simp
  rw [h1, braiding_tensor_right_inv]
  simp

omit [LinearOrder L] in
/-- Two nested pairings agree when the outer and the inner legs are braided. -/
theorem braiding_inv_comp_nested (A B A' B' : C) (e : A ⊗ B ⟶ 𝟙_ C) (e' : A' ⊗ B' ⟶ 𝟙_ C) :
    (A ⊗ A') ◁ (β_ B' B).inv ≫ (α_ A A' (B' ⊗ B)).hom ≫ A ◁ (α_ A' B' B).inv ≫ A ◁ e' ▷ B ≫
        A ◁ (λ_ B).hom ≫ e =
      (β_ A' A).inv ▷ (B ⊗ B') ≫ (α_ A' A (B ⊗ B')).hom ≫ A' ◁ (α_ A B B').inv ≫ A' ◁ e ▷ B' ≫
        A' ◁ (λ_ B').hom ≫ e' := by
  calc
    _ = 𝟙 _ ⊗≫ A ◁ ((α_ A' B B').hom ≫ A' ◁ (β_ B' B).inv ≫ (α_ A' B' B).inv ≫ e' ▷ B ≫
          (λ_ B).hom) ⊗≫ e := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (β_ A' B).hom ▷ B' ⊗≫ ((A ⊗ B) ◁ e' ≫ e ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [← Pivotal.braiding_whiskerRight_comp_cap]; monoidal
    _ = 𝟙 _ ⊗≫ ((α_ A A' B).hom ≫ A ◁ (β_ A' B).hom ≫ (α_ A B A').inv ≫ e ▷ A' ≫
          (λ_ A').hom) ▷ B' ⊗≫ e' := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [← braiding_inv_comp_cap]; monoidal

end Braids

section Forms

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The forms of two representations, as a form of their tensor product in the other order. -/
def tensorForm (W W' : HadicWeightRep Λ B α) :
    (dual W ⊗ dual W').M →ₗ[ℂ⟦X⟧] Module.Dual ℂ⟦X⟧ (W' ⊗ W).M :=
  TensorProduct.dualDistrib ℂ⟦X⟧ W'.M W.M ∘ₗ
    (TensorProduct.comm ℂ⟦X⟧ (dual W).M (dual W').M).toLinearMap

theorem nested_apply {W W' : HadicWeightRep Λ B α} (y : (dual W ⊗ dual W').M) (t : (W' ⊗ W).M) :
    (((α_ (dual W) (dual W') (W' ⊗ W)).hom ≫ dual W ◁ (α_ (dual W') W' W).inv ≫
      dual W ◁ evaluation W' ▷ W ≫ dual W ◁ (λ_ W).hom ≫ evaluation W).hom (y ⊗ₜ[ℂ⟦X⟧] t) :
        ℂ⟦X⟧) = tensorForm W W' y t := by
  let f : ((dual W).M ⊗[ℂ⟦X⟧] (dual W').M) ⊗[ℂ⟦X⟧] (W'.M ⊗[ℂ⟦X⟧] W.M) →ₗ[ℂ⟦X⟧] ℂ⟦X⟧ :=
    ((α_ (dual W) (dual W') (W' ⊗ W)).hom ≫ dual W ◁ (α_ (dual W') W' W).inv ≫
      dual W ◁ evaluation W' ▷ W ≫ dual W ◁ (λ_ W).hom ≫ evaluation W).hom
  refine LinearMap.congr_fun (f := f) (g := TensorProduct.lift (tensorForm W W'))
    (TensorProduct.ext_fourfold' fun (φ : Module.Dual ℂ⟦X⟧ W.M) (φ' : Module.Dual ℂ⟦X⟧ W'.M)
      w' w => ?_) (y ⊗ₜ[ℂ⟦X⟧] t)
  exact φ.map_smul (φ' w') w

/-- The transpose of the braiding is the braiding of the duals. -/
theorem dualMap_braiding_tensorForm [BraidedCategory (HadicWeightRep Λ B α)]
    (W W' : HadicWeightRep Λ B α) (y : (dual W ⊗ dual W').M) :
    LinearMap.dualMap (β_ W' W).inv.hom (tensorForm W W' y) =
      tensorForm W' W ((β_ (dual W') (dual W)).inv.hom y) := by
  have key := congrArg HadicWeightRep.Hom.hom
    (braiding_inv_comp_nested (dual W) W (dual W') W' (evaluation W) (evaluation W'))
  refine LinearMap.ext fun z => ?_
  exact (nested_apply y _).symm.trans ((LinearMap.congr_fun key (y ⊗ₜ[ℂ⟦X⟧] z)).trans
    (nested_apply _ z))

end Forms

end FurtherTheory.FockRosly
