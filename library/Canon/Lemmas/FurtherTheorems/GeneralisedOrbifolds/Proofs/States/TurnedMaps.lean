/-
Automorphisms of the lines of turned patterns.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleLoop
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.TurnedColours
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.BendSlides

/-!
# Automorphisms of the lines of turned patterns

An automorphism of a line and the inverse of its dual cancel on a turn.  So the identities of the
turned patterns are kept by automorphisms of their lines.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.IsTurned.map`, `IsTurnedBack.map`: automorphisms of the lines.
-/

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {ov : Bool} {A B E F G Q R S V Z : C}

section Mates

variable (θ) (r : R ≅ R)

omit [BraidedCategory C] in
/-- An automorphism of a line on a turn. -/
theorem coevaluation_conj : η_ R (Rᘁ : C) ≫ (r.hom ⊗ₘ (r.invᘁ)) = η_ R (Rᘁ : C) := by
  rw [MonoidalCategory.tensorHom_def', reassoc_of% coevaluation_comp_rightAdjointMate r.inv,
    ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]

omit [BraidedCategory C] in
/-- An automorphism of a line on a turn back. -/
theorem evaluation_conj : ((r.invᘁ) ⊗ₘ r.hom) ≫ ε_ R (Rᘁ : C) = ε_ R (Rᘁ : C) := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- An automorphism of a line on a turn back of the second duality. -/
theorem evaluationTwisted_conj :
    (r.hom ⊗ₘ (r.invᘁ)) ≫ evaluationTwisted θ R = evaluationTwisted θ R := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, ← whiskerRight_evaluationTwisted,
    ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- An automorphism of a line on a turn of the second duality. -/
theorem coevaluationTwisted_conj :
    TensorCat.coevaluationTwisted θ R ≫ ((r.invᘁ) ⊗ₘ r.hom) =
      TensorCat.coevaluationTwisted θ R := by
  rw [MonoidalCategory.tensorHom_def, ← Category.assoc,
    ← FieldTheoryResults.Orbifold.coevaluationTwisted_whiskerLeft θ r.inv, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

end Mates

variable {a : A ≅ A} {b : B ≅ B} {e : E ≅ E} {f : F ≅ F} {g : G ≅ G} {q : Q ≅ Q} {r : R ≅ R}
  {s : S ≅ S} {v : V ≅ V} {z : Z ≅ Z}

/-- **The identity of a turned pattern** is kept by automorphisms of the lines. -/
theorem IsTurned.map {f₁ g₁ : E ⊗ Z ⟶ G ⊗ R} {f₃ g₃ : G ⊗ S ⟶ A ⊗ F} {f₄ g₄ : F ⊗ Q ⟶ B ⊗ Z}
    {f₅ g₅ : S ⊗ Q ⟶ R ⊗ V} {f₆ g₆ : E ⊗ V ⟶ A ⊗ B} (h : IsTurned θ ov f₁ f₃ f₄ f₅ f₆)
    (h₁ : (e.hom ⊗ₘ z.hom) ≫ g₁ = f₁ ≫ (g.hom ⊗ₘ r.hom))
    (h₃ : (g.hom ⊗ₘ s.hom) ≫ g₃ = f₃ ≫ (a.hom ⊗ₘ f.hom))
    (h₄ : (f.hom ⊗ₘ q.hom) ≫ g₄ = f₄ ≫ (b.hom ⊗ₘ z.hom))
    (h₅ : (s.hom ⊗ₘ q.hom) ≫ g₅ = f₅ ≫ (r.hom ⊗ₘ v.hom))
    (h₆ : (e.hom ⊗ₘ v.hom) ≫ g₆ = f₆ ≫ (a.hom ⊗ₘ b.hom)) : IsTurned θ ov g₁ g₃ g₄ g₅ g₆ := by
  have k := turnedThree_map ov (evaluationTwisted_conj θ r) (coevaluation_conj z)
    (evaluationTwisted_conj θ z) (coevaluation_conj q) h₁ h₃ h₄
  have k' := turnedTwo_map (evaluation_conj r) (coevaluation_conj q) h₅ h₆
  have hr : IsIso (r.invᘁ) := ⟨r.homᘁ, by rw [← comp_rightAdjointMate]; simp, by
    rw [← comp_rightAdjointMate]; simp⟩
  rw [IsTurned] at h ⊢
  rw [← cancel_epi (e.hom ⊗ₘ ((r.invᘁ) ⊗ₘ s.hom)), k, k', h]

/-- **The identity of a turned pattern, the other way up,** is kept by automorphisms of the
lines. -/
theorem IsTurnedBack.map {f₄ g₄ : B ⊗ Z ⟶ F ⊗ Q} {f₃ g₃ : A ⊗ F ⟶ G ⊗ S} {f₁ g₁ : G ⊗ R ⟶ E ⊗ Z}
    {f₆ g₆ : A ⊗ B ⟶ E ⊗ V} {f₅ g₅ : R ⊗ V ⟶ S ⊗ Q} (h : IsTurnedBack θ ov f₄ f₃ f₁ f₆ f₅)
    (h₄ : (b.hom ⊗ₘ z.hom) ≫ g₄ = f₄ ≫ (f.hom ⊗ₘ q.hom))
    (h₃ : (a.hom ⊗ₘ f.hom) ≫ g₃ = f₃ ≫ (g.hom ⊗ₘ s.hom))
    (h₁ : (g.hom ⊗ₘ r.hom) ≫ g₁ = f₁ ≫ (e.hom ⊗ₘ z.hom))
    (h₆ : (a.hom ⊗ₘ b.hom) ≫ g₆ = f₆ ≫ (e.hom ⊗ₘ v.hom))
    (h₅ : (r.hom ⊗ₘ v.hom) ≫ g₅ = f₅ ≫ (s.hom ⊗ₘ q.hom)) :
    IsTurnedBack θ ov g₄ g₃ g₁ g₆ g₅ := by
  have k := turnedBackThree_map ov (evaluationTwisted_conj θ q) (coevaluation_conj z)
    (evaluationTwisted_conj θ z) (coevaluation_conj r) h₄ h₃ h₁
  have k' := turnedBackTwo_map (evaluationTwisted_conj θ q) (coevaluationTwisted_conj θ r) h₆ h₅
  have hq : IsIso (q.invᘁ) := ⟨q.homᘁ, by rw [← comp_rightAdjointMate]; simp, by
    rw [← comp_rightAdjointMate]; simp⟩
  rw [IsTurnedBack] at h ⊢
  rw [← cancel_epi (a.hom ⊗ₘ (b.hom ⊗ₘ (q.invᘁ))), k, k', h]

end FurtherTheorems.GeneralisedOrbifolds
