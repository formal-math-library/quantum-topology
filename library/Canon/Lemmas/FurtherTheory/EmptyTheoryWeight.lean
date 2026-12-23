/-
The graph functor that lives on the cobordisms without points, with an anomaly.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.DGGPR.EmptyTheory
import Canon.Lemmas.FurtherTheory.PlainRepresentatives

/-!
# The theory of the cobordisms without points with an anomaly

* `FurtherTheory.isGraphFunctor_emptyTheory_weight κ`: the theory of the cobordisms without points
  stays a symmetric monoidal functor when a cobordism of weight `n` is multiplied by `κ ^ n`.
* `FurtherTheory.emptyTheory_map_eq_id`: a cobordism without points has the identity.
* `FurtherTheory.exists_extendedTheory_weight κ`: the theory on extended surfaces that it gives.
-/

open scoped Manifold ContDiff TensorProduct
open BordismB CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe v u

namespace FurtherTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' S'' : DecoratedSurface C}

/-- Along a surface without points the weights add up. -/
theorem weight_of_isGluing [IsEmpty S'.surface.carrier] {M₁ : DecoratedCobordism S S'}
    {M₂ : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''} (h : M₁.IsGluing M₂ X) :
    X.weight = M₁.weight + M₂.weight := by
  obtain ⟨-, -, -, -, -, -, β, -, hw⟩ := h
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ S'.surface.carrier ℝ 1) := by
    have := AlgebraicTopology.isEmpty_singularSimplex (X := S'.surface.carrier) 1
    unfold AlgebraicTopology.singularCohomologyB
    infer_instance
  rw [hw, LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero]

/-- A cobordism of weight zero keeps its map. -/
theorem weight_smul_of_weight_eq_zero (κ : ℂˣ) (M : DecoratedCobordism S S') (h : M.weight = 0) :
    ((κ ^ M.weight : ℂˣ) : ℂ) • EmptyTheory.map M = EmptyTheory.map M := by
  rw [h, zpow_zero, Units.val_one, one_smul]

/-- The theory of the cobordisms without points stays a symmetric monoidal functor when a cobordism
of weight `n` is multiplied by `κ ^ n`. -/
theorem isGraphFunctor_emptyTheory_weight (κ : ℂˣ) :
    IsGraphFunctor (C := C) EmptyTheory.obj
      (fun M => ((κ ^ M.weight : ℂˣ) : ℂ) • EmptyTheory.map M) EmptyTheory.mul
      EmptyTheory.unit := by
  have h := EmptyTheory.isGraphFunctor (C := C)
  have h0 : ∀ {S T : DecoratedSurface C} {M : DecoratedCobordism S T}
      {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}, M.IsMappingCylinder f →
      ((κ ^ M.weight : ℂˣ) : ℂ) • EmptyTheory.map M = EmptyTheory.map M := fun hM => by
    obtain ⟨-, -, -, hw⟩ := hM
    exact weight_smul_of_weight_eq_zero κ _ hw
  exact
    { map_comp := fun M₁ M₂ X hX => by
        rw [h.map_comp _ _ _ hX, Linear.smul_comp, Linear.comp_smul, smul_smul]
        by_cases h₁ : IsEmpty M₂.toBordismB.carrier
        · have := EmptyTheory.isEmpty_in M₂ h₁
          rw [weight_of_isGluing hX, zpow_add, Units.val_mul]
        · have : Nonempty M₂.toBordismB.carrier := not_isEmpty_iff.1 h₁
          rw [EmptyTheory.map_eq_zero M₂, Limits.comp_zero, smul_zero, smul_zero]
      μ_natural := fun M M' X hX => by
        have hw : X.weight = M.weight + M'.weight := by
          obtain ⟨-, -, -, -, hw⟩ := hX
          exact hw
        rw [Linear.comp_smul, ← h.μ_natural _ _ _ hX, hw, zpow_add, Units.val_mul,
          ← Linear.smul_comp]
        congr 1
        refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
        simp only [ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.hom_smul,
          LinearMap.smul_apply, TensorProduct.smul_tmul_smul]
      map_congr := fun M M' hM => by
        have hw : M.weight = M'.weight := by
          obtain ⟨-, -, -, hw⟩ := hM
          exact hw
        rw [h.map_congr _ _ hM, hw]
      map_id := fun S I hI => (h0 hI).trans (h.map_id S I hI)
      associativity := fun S T U A hA => by rw [h0 hA]; exact h.associativity S T U A hA
      left_unitality := fun S L hL => by rw [h0 hL]; exact h.left_unitality S L hL
      right_unitality := fun S R hR => by rw [h0 hR]; exact h.right_unitality S R hR
      braided := fun S T B hB => by rw [h0 hB]; exact h.braided S T B hB }

/-- A cobordism without points from a surface to itself has the identity. -/
theorem emptyTheory_map_eq_id (M : DecoratedCobordism S S) (h : IsEmpty M.toBordismB.carrier) :
    EmptyTheory.map M = 𝟙 (EmptyTheory.obj S) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => funext fun hS =>
    EmptyTheory.linMap_of_isEmpty M h x hS hS)

variable (C) in
/-- The theory on extended surfaces that the cobordisms without points give, with `κ ^ n` for the
weight `n`. -/
theorem exists_extendedTheory_weight (κ : ℂˣ) :
    ∃ Z : ExtendedTQFTB fun S => EmptyTheory.obj (DecoratedSurface.ofExtended (C := C) S),
      Z.unit.symm.toLinearMap = EmptyTheory.unit.hom.hom ∧
      (∀ (S S' : ExtendedSurface) (X : ExtendedBordismB S S'),
        Z.map X = ((κ ^ X.weight : ℂˣ) : ℂ) • (EmptyTheory.map (DecoratedCobordism.plain
          (S := .ofExtended S) (S' := .ofExtended S') rfl rfl X.toBordismB 0)).hom) ∧
      ∀ S S' : ExtendedSurface,
        (Z.tensor S S').toLinearMap = ((EmptyTheory.mul (.ofExtended S) (.ofExtended S')).hom ≫
          EmptyTheory.map (DecoratedCobordism.plain
            (S := (DecoratedSurface.ofExtended S).sum (.ofExtended S'))
            (S' := .ofExtended (S.sum S'))
            (Set.union_empty_iff.2 ⟨Set.image_empty _, Set.image_empty _⟩) rfl
            (BordismB.cylinder (S.sum S').surface) 0)).hom := by
  obtain ⟨Z, hu, hm, ht⟩ :=
    GraphRestriction.exists_restriction (isGraphFunctor_emptyTheory_weight (C := C) κ)
  refine ⟨Z, LinearMap.ext_ring hu, hm, fun S S' => TensorProduct.ext' fun v w => ?_⟩
  have h0 := ht S S' _ (isMappingCylinder_plain_sum (C := C) S S'
    (Set.union_empty_iff.2 ⟨Set.image_empty _, Set.image_empty _⟩)) v w
  rw [weight_smul_of_weight_eq_zero κ _ rfl] at h0
  exact h0

end FurtherTheory

end
