/-
Simple colours for the common face of the cells of `{1, 4}`.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.Reduction
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.OneFourBalls
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# Simple colours for the pattern `{1, 4}`

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.hasReduction_oneFour`: the colour of the common face can be
  exchanged for simple objects.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.MoveBall (triangleColours)

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

omit [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [IsIdempotentComplete C] in
/-- The colour of the common face of the tetrahedra of `{1, 4}` is at no other tetrahedron. -/
theorem eq_of_notMem_oneFour {β : Type*} (a b b' e f g q s t v z : C) (x₀ x₁ x₂ x₃ x₄ y₁ y₄ : β)
    {c : Fin 5} (hc : c ∉ ({1, 4} : Finset (Fin 5))) :
    triangleColours a b e f g q s t v z c = triangleColours a b' e f g q s t v z c ∧
      (![x₀, x₁, x₂, x₃, x₄] : Fin 5 → β) c = (![x₀, y₁, x₂, x₃, y₄] : Fin 5 → β) c := by
  obtain rfl | rfl | rfl : c = 0 ∨ c = 2 ∨ c = 3 := by
    revert c
    decide
  exacts [⟨.trans (b := ![v, s, t, q]) rfl rfl, .trans (b := x₀) rfl rfl⟩,
    ⟨.trans (b := ![s, a, g, f]) rfl rfl, .trans (b := x₂) rfl rfl⟩,
    ⟨.trans (b := ![t, e, g, z]) rfl rfl, .trans (b := x₃) rfl rfl⟩]

/-- **The common face of the cells of `{1, 4}` can have a simple colour.** -/
theorem hasReduction_oneFour (hθ : TensorCat.IsRibbon θ)
    (hθ' : TensorCat.IsRibbon (orbifoldTwist D))
    (hdec : ∀ X : D.CrossingObject, Nonempty
      (Semisimple.Decomposition (fun a : TensorCat.SimpleClass D.CrossingObject => a.out) X))
    (σ : Bool) : HasReduction hθ hθ' σ 1 4 := by
  cases σ
  · refine ⟨oneFourBall, fun X g₀ h => ?_⟩
    obtain ⟨a, b, e, f, q, v, z, h1, h4⟩ := h.exists_two
    obtain ⟨u₂ : a ⊗ b ⟶ e ⊗ v, k1⟩ := h.exists_eq (l := 1) (by decide) h1
    obtain ⟨u₁ : f ⊗ q ⟶ b ⊗ z, k4⟩ := h.exists_eq (l := 4) (by decide) h4
    obtain ⟨E⟩ := hdec b
    refine ⟨E.n, a ⊗ b, e ⊗ v, fun i => a ◁ (E.π i ≫ E.ι i) ≫ u₂, ?_, fun i => ?_⟩
    · rw [k1, ← Preadditive.sum_comp, ← whiskerLeft_sum, E.total, whiskerLeft_id, Category.id_comp]
      rfl
    obtain ⟨g, s, t, t₁, t₂, t₃, hF⟩ := exists_three
      (a ◁ u₁ ≫ (α_ _ _ _).inv ≫ (a ◁ (E.π i ≫ E.ι i) ≫ u₂) ▷ z ≫ (α_ _ _ _).hom ≫
        e ◁ (β_ z v).inv)
    refine ⟨_, _, _, _, E.idx i, isStrandValue_oneFour hθ hθ' hF,
      isStrandValue_oneFour hθ hθ' (t₁ := t₁) (t₂ := t₂) (t₃ := t₃) (u₁ := u₁ ≫ E.π i ▷ z)
        (u₂ := a ◁ E.ι i ≫ u₂) (hF.trans (by simp)),
      fun c hc => eq_of_notMem_oneFour _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc, h1.symm, h4.symm,
      rfl, k4.symm, ?_, ?_⟩
    · rw [h1, show place 1 4 = 3 by decide]
      funext j
      fin_cases j <;> rfl
    · rw [h4, show place 4 1 = 1 by decide]
      funext j
      fin_cases j <;> rfl
  · refine ⟨oneFourBallMirror, fun X g₀ h => ?_⟩
    obtain ⟨a, b, e, f, q, v, z, h1, h4⟩ := h.exists_two
    obtain ⟨u₁ : e ⊗ v ⟶ a ⊗ b, k1⟩ := h.exists_eq (l := 1) (by decide) h1
    obtain ⟨u₂ : b ⊗ z ⟶ f ⊗ q, k4⟩ := h.exists_eq (l := 4) (by decide) h4
    obtain ⟨E⟩ := hdec b
    refine ⟨E.n, e ⊗ v, a ⊗ b, fun i => u₁ ≫ a ◁ (E.π i ≫ E.ι i), ?_, fun i => ?_⟩
    · rw [k1, ← Preadditive.comp_sum, ← whiskerLeft_sum, E.total, whiskerLeft_id, Category.comp_id]
      rfl
    obtain ⟨g, t, s, t₁, t₂, t₃, hF⟩ := exists_three
      (e ◁ (β_ z v).hom ≫ (α_ _ _ _).inv ≫ (u₁ ≫ a ◁ (E.π i ≫ E.ι i)) ▷ z ≫ (α_ _ _ _).hom ≫
        a ◁ u₂)
    refine ⟨_, _, _, _, E.idx i, isStrandValue_oneFour_opposite hθ hθ' hF,
      isStrandValue_oneFour_opposite hθ hθ' (t₁ := t₁) (t₂ := t₂) (t₃ := t₃) (u₁ := u₁ ≫ a ◁ E.π i)
        (u₂ := E.ι i ▷ z ≫ u₂) (hF.trans (by simp)),
      fun c hc => eq_of_notMem_oneFour _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc, h1.symm, h4.symm,
      rfl, k4.symm, ?_, ?_⟩
    · rw [h1, show place 1 4 = 3 by decide]
      funext j
      fin_cases j <;> rfl
    · rw [h4, show place 4 1 = 1 by decide]
      funext j
      fin_cases j <;> rfl

end FurtherTheorems.GeneralisedOrbifolds

end
