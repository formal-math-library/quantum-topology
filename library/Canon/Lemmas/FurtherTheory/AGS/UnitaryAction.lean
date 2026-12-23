import Canon.Lemmas.AGS.GenusAction
import Canon.Lemmas.FurtherTheory.AGS.GraphStarExists
import Canon.Lemmas.FurtherTheory.AGS.UnitaryLoops

/-!
# Existence and positivity of the `*` of the graph algebra

The graph algebra over a unitary modular category acts without kernel in such a way that the loops
have unitary operators, and so it has a positive `*`.

## Main results

* `FurtherTheory.AGS.exists_isUnitaryAction`: the action.
* `FurtherTheory.AGS.exists_isGraphStar`: in a unitary modular category the matrices with entries in
  the graph algebra have a `*` for which the matrices of the loops are unitary.
* `FurtherTheory.AGS.eq_zero_of_matrixMul_star`: it is positive.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BraidedCategory TensorCat DaggerCategory MonObj
open _root_.AGS

attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor

namespace FurtherTheory.AGS

section Transport

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A W : C} {act : A ⊗ W ⟶ W}

/-- The operators of an action transported along an automorphism. -/
theorem matrixOperator_conj (u : W ≅ W) {V : C} [HasRightDual V] (x : (Vᘁ : C) ⊗ V ⟶ A) :
    matrixOperator (A ◁ u.inv ≫ act ≫ u.hom) x =
      V ◁ u.inv ≫ matrixOperator act x ≫ V ◁ u.hom := by
  refine matrixOperator_eq _ _ ?_
  rw [← whisker_exchange_assoc, reassoc_of% whiskerRight_comp_eq act x, dualEval_comp,
    tensor_whiskerLeft_assoc, Iso.inv_hom_id_assoc, whiskerLeft_dualEval]

/-- An action transported along an automorphism is an action. -/
theorem mul_comp_conj [MonObj A] (u : W ≅ W)
    (hmul : μ[A] ▷ W ≫ act = (α_ A A W).hom ≫ A ◁ act ≫ act) :
    μ[A] ▷ W ≫ A ◁ u.inv ≫ act ≫ u.hom =
      (α_ A A W).hom ≫ A ◁ (A ◁ u.inv ≫ act ≫ u.hom) ≫ A ◁ u.inv ≫ act ≫ u.hom := by
  rw [← whisker_exchange_assoc, reassoc_of% hmul]
  simp

/-- An action along a map of algebras. -/
theorem mul_comp_restrict {B : C} [MonObj A] [MonObj B] (a : B ⟶ A) [IsMonHom a]
    (hmul : μ[A] ▷ W ≫ act = (α_ A A W).hom ≫ A ◁ act ≫ act) :
    μ[B] ▷ W ≫ a ▷ W ≫ act = (α_ B B W).hom ≫ B ◁ (a ▷ W ≫ act) ≫ a ▷ W ≫ act := by
  rw [← comp_whiskerRight_assoc, IsMonHom.mul_hom, comp_whiskerRight_assoc, hmul,
    MonoidalCategory.tensorHom_def', comp_whiskerRight_assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc]
  simp

end Transport

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
  [IsUnitaryBraidedFusion C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [HasFiniteBiproducts C]
  [Fintype (TensorCat.SimpleClass C)] [∀ X : C, (tensorLeft X).IsLeftAdjoint] {κ : 𝟭 C ≅ 𝟭 C}

/-- **The graph algebra acts without kernel and with unitary loops.** -/
theorem exists_isUnitaryAction (h : IsModular ℂ (κ ≪≫ κ).symm) (F : CoendAlgebra C) (g m : ℕ) :
    ∃ (W : C) (act : (graphAlgebra F g m).X ⊗ W ⟶ W), IsUnitaryAction κ F g m act := by
  obtain ⟨e, he⟩ := exists_biproduct_iso_coend ℂ F
  obtain ⟨φ, hφ⟩ := exists_handleFamily F
    (t := fun V => (κ ≪≫ κ).symm.hom.app V ≫ (κ ≪≫ κ).symm.hom.app V)
    (coevaluation_comp_twist_sq h.1.2)
    (fun loop ω hloop hω => bijective_linkPairing h F e he loop ω hloop hω) (g + m)
  obtain ⟨act, hmul, hone, hfaith, hop⟩ := exists_loopAction F hφ
  replace hop : ∀ (i : Fin (2 * (g + m))) (V : C),
    matrixOperator act (generator (graphPattern (g + m) 0) F i V) = φ i V := hop
  obtain ⟨a, r, har, ha⟩ := exists_graphAlgebra_inclusion F g m
  generalize GluingPattern.tensorPow F.X (g + m) = W at *
  obtain ⟨u, hu⟩ := exists_isUnitaryFor (φ := φ) (q := fun i j U V =>
    if i / 2 = j / 2 then β_ U V ≪≫ β_ V U else Iso.refl (U ⊗ V)) (fun i j U V => by
      split_ifs
      exacts [IsUnitaryBraidedFusion.dagger_braiding_comp_braiding U V, dagger_id _])
    (2 * (g + m)) hφ.action fun i j hij hj => by
      have hx := hφ.exchange i j hij hj
      split_ifs at hx ⊢ <;> exact hx
  let b := (graphAlgebra F (g + m)).X ◁ u.inv ≫ act ≫ u.hom
  have hgen : ∀ i V, matrixOperator (a.hom ▷ W ≫ b) (loopMonodromy κ (graphPattern g m) F i V) =
      κ.inv.app V ▷ W ≫ V ◁ u.inv ≫ φ (handleIndex g m i) V ≫ V ◁ u.hom := fun i V => by
    let M : (Vᘁ : C) ⊗ V ⟶ (graphAlgebra F g m).X := generator (graphPattern g m) F i V
    have hM : loopMonodromy κ (graphPattern g m) F i V = (Vᘁ : C) ◁ κ.inv.app V ≫ M :=
      loopMonodromy_apply h.1.2 _ F i V
    have hr : ∀ x : (Vᘁ : C) ⊗ V ⟶ (graphAlgebra F g m).X,
        matrixOperator (a.hom ▷ W ≫ b) x = matrixOperator b (x ≫ a.hom) := fun x => by
      rw [matrixOperator, matrixOperator, comp_whiskerRight_assoc]
    rw [hM, hr, Category.assoc, matrixOperator_whiskerLeft, matrixOperator_conj, ← hop, ← ha]
  refine ⟨W, a.hom ▷ W ≫ b, mul_comp_restrict a.hom (mul_comp_conj u hmul), ?_,
    fun Z x y hxy => ?_, fun i V => ?_⟩
  · rw [← comp_whiskerRight_assoc, IsMonHom.one_hom]
    simp only [b]
    rw [← whisker_exchange_assoc, reassoc_of% hone]
    simp
  · simp only [← comp_whiskerRight_assoc, b, ← whisker_exchange_assoc] at hxy
    have h := (hfaith.bijective Z).1 ((cancel_mono u.hom).1 ((cancel_epi (Z ◁ u.inv)).1
      (by simpa only [Category.assoc] using hxy)))
    rw [← Category.comp_id x, ← har, ← Category.assoc, h, Category.assoc, har, Category.comp_id]
  · rw [hgen]
    simp only [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_whiskerRight,
      Category.assoc]
    have e := hu _ (handleIndex g m i).isLt V
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at e
    rw [reassoc_of% e, whiskerLeft_inv_hom_assoc, show dagger (V ◁ u.inv) = V ◁ dagger u.inv from
      IsUnitaryFusion.dagger_whiskerLeft V u.inv, ← MonoidalCategory.whiskerLeft_comp_assoc,
      dagger_hom_comp_dagger_inv, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      ← comp_whiskerRight, show dagger (κ.inv.app V) = κ.hom.app V from
        dagger_inv_of_dagger_hom (κ.app V) (dagger_root h V), Iso.inv_hom_id_app]
    exact id_whiskerRight _ _

/-- **The `*` of the graph algebra.** In a unitary modular category the matrices with entries in the
graph algebra have a `*`. -/
theorem exists_isGraphStar (h : IsModular ℂ (κ ≪≫ κ).symm) (F : CoendAlgebra C) (g m : ℕ) :
    ∃ s, IsGraphStar κ F g m s := by
  obtain ⟨W, act, hA⟩ := exists_isUnitaryAction h F g m
  exact hA.exists_isGraphStar.imp fun _ hs => hs.1

variable {F : CoendAlgebra C} {g m : ℕ}

/-- **The `*` of the graph algebra is positive**: a matrix `x` with `x x^* = 0` is `0`. -/
theorem eq_zero_of_matrixMul_star (h : IsModular ℂ (κ ≪≫ κ).symm)
    {s : ∀ X Y : C, (X ⟶ Y ⊗ (graphAlgebra F g m).X) → (Y ⟶ X ⊗ (graphAlgebra F g m).X)}
    (hs : IsGraphStar κ F g m s) {X Y : C} {x : X ⟶ Y ⊗ (graphAlgebra F g m).X}
    (hx : matrixMul x (s X Y x) = 0) : x = 0 := by
  obtain ⟨W, act, hA⟩ := exists_isUnitaryAction h F g m
  obtain ⟨s', hs', hop⟩ := hA.exists_isGraphStar
  obtain rfl := isGraphStar_ext hs hs'
  have h0 : ∀ X Y : C, operator act (0 : X ⟶ Y ⊗ (graphAlgebra F g m).X) = 0 := fun X Y =>
    (isLinearMap_operator ℂ).map_zero
  refine operator_injective hA.injective ((IsUnitaryFusion.eq_zero_of_comp_dagger_self _ ?_).trans
    (h0 X Y).symm)
  rw [← hop, ← operator_matrixMul hA.mul, hx, h0]

end FurtherTheory.AGS
