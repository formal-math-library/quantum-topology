/-
Labels with strands are linear in the morphism of the strands.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.Weights

/-!
# Labels with strands are linear

The label of a point of a graph with strands is made from a morphism of `C_A` by compositions and
products with other morphisms.  So it is linear in it.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.sum_smul_strandPoint`: linear relations are kept.
-/

universe w' w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject FieldTheoryResults.Orbifold

variable {k : Type w} [Field k] {ι : Type w'} [Fintype ι] {c : ι → k}

section Relations

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] {P Q R S T : C}

theorem sum_smul_comp {g : ι → (P ⟶ Q)} (hg : ∑ i, c i • g i = 0) (b : Q ⟶ R) :
    ∑ i, c i • (g i ≫ b) = 0 := by
  simp only [← Linear.smul_comp, ← Preadditive.sum_comp, hg, Limits.zero_comp]

theorem sum_smul_comp_left {g : ι → (P ⟶ Q)} (hg : ∑ i, c i • g i = 0) (a : R ⟶ P) :
    ∑ i, c i • (a ≫ g i) = 0 := by
  simp only [← Linear.comp_smul, ← Preadditive.comp_sum, hg, Limits.comp_zero]

/-- A dressed coupon is linear in the coupon of the strands. -/
theorem sum_smul_dressed [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {P' Q' : C} (b : T ⊗ Q ⟶ Q ⊗ T) {g : ι → (P ⊗ Q ⟶ P' ⊗ Q')} (v : T ⊗ T ⟶ T ⊗ T)
    (s : Q' ⊗ T ⟶ T ⊗ Q') (hg : ∑ i, c i • g i = 0) : ∑ i, c i • dressed b (g i) v s = 0 := by
  have h : ∑ i, c i • g i ▷ (T ⊗ T) = 0 := by
    simp only [← MonoidalLinear.smul_whiskerRight, ← sum_whiskerRight, hg,
      MonoidalPreadditive.zero_whiskerRight]
  simp only [dressed, monoidalComp, MonoidalCategory.tensorHom_def]
  exact sum_smul_comp_left (sum_smul_comp_left (sum_smul_comp_left (sum_smul_comp_left
    (sum_smul_comp (sum_smul_comp h _) _) _) _) _) _

end Relations

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} {X Y X' Y' : D.CrossingObject}

attribute [local instance] CrossingObject.monoidalCategory

/-- **The label of a point with strands is linear** in the morphism of the strands. -/
theorem sum_smul_strandPoint {f : ι → (X ⊗ Y ⟶ X' ⊗ Y')} (hf : ∑ i, c i • f i = 0) (p : Bool)
    (m : Fin 4 → Fin 4 → ℤ) : ∑ i, c i • strandPoint (f i) p m = 0 := by
  have h : ∑ i, c i • (f i).1 = 0 :=
    (map_sum (homSubmodule (D := D) _ _).subtype (fun i => c i • f i) Finset.univ).symm.trans
      (congrArg Subtype.val hf)
  exact sum_smul_comp_left (sum_smul_comp (sum_smul_dressed _ _ _
    (sum_smul_comp_left (sum_smul_comp h _) _)) _) _

end FurtherTheorems.GeneralisedOrbifolds

end
