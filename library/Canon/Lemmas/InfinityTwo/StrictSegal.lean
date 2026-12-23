import Canon.Lemmas.InfinityTwo.ConstantPaths
import Canon.Lemmas.InfinityTwo.StrictModel

/-!
# The Segal condition of a strict model

The Segal condition of a strict model of an (∞,2)-category says that a level is equivalent to a
pullback. Since the level `0` is a space, this pullback is the comma object in the definition of an
(∞,2)-category.

## Main results

* `AdditionalLemmas.InfinityTwo.IsStrictModel.segal_comma`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  SimplicialCategory Opposite SSet HigherCat HigherFusion Limits

namespace AdditionalLemmas.InfinityTwo

variable {H : SimplicialObject SSet.{u}}

/-- The action of an arrow whose shape is a subshape is an isofibration. -/
theorem IsReedyFibrant.isIsofibration_map (hH : IsReedyFibrant H) {a b : SimplexCategoryᵒᵖ}
    (f : a ⟶ b) [Epi f] : InfinityCat.IsIsofibration (H.map f) := by
  have : Mono (corepresented.map.{u} f) := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (mono_iff_injective _).2 (injective_corepresented_map f d)
  have := hH.quasicategory a
  have := hH.quasicategory b
  have := hH.quasicategory_shapeSpace
  rw [shapeSpace.map_eq]
  exact (InfinityCat.isIsofibration_isoMap _).trans ((hH.isIsofibration _).trans
    (InfinityCat.isIsofibration_isoMap _))

/-- **The Segal condition of a strict model** is the one of an (∞,2)-category. -/
theorem IsStrictModel.segal_comma (hH : IsStrictModel H) (n₁ n₂ : ℕ) :
    ∃ s : H _⦋n₁ + n₂⦌ ⟶ comma
        (H.map (SimplexCategory.const ⦋0⦌ ⦋n₁⦌ (Fin.last n₁)).op)
          (H.map (SimplexCategory.const ⦋0⦌ ⦋n₂⦌ 0).op),
      s ≫ comma.toProd _ _ = lift
        (H.map (SimplexCategory.subinterval (n := n₁ + n₂) 0 n₁ (by omega)).op)
        (H.map (SimplexCategory.subinterval (n := n₁ + n₂) n₁ n₂ le_rfl).op) ∧
      s ≫ comma.toArrow _ _ = H.map (SimplexCategory.const ⦋0⦌ ⦋n₁ + n₂⦌
        (Fin.natAdd n₁ (0 : Fin (n₂ + 1)))).op ≫ (H _⦋0⦌).toEHomStdSimplexZero ≫
          eHomWhiskerRight SSet
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) _ ∧
      SSet.IsCategoricalEquivalence s := by
  have := hH.kanComplex_zero
  have := hH.quasicategory
  let g := (SimplexCategory.const ⦋0⦌ ⦋n₁⦌ (Fin.last n₁)).op
  have : Mono (SimplexCategory.const ⦋0⦌ ⦋n₁⦌ (Fin.last n₁)) :=
    SimplexCategory.mono_iff_injective.2 fun x y _ => Subsingleton.elim (α := Fin 1) x y
  have hs := (rlp_gap_iff (H := H) (SimplexCategory.subinterval (n := n₁ + n₂) 0 n₁ (by omega)).op
    (SimplexCategory.subinterval (n := n₁ + n₂) n₁ n₂ le_rfl).op
    (g₁ := g) (g₂ := (SimplexCategory.const ⦋0⦌ ⦋n₂⦌ 0).op) (by
      rw [← op_comp, ← op_comp]
      congr 1
      ext t
      change (Fin.last n₁).val + 0 = 0 + n₁
      simp)
    (Checks.FunctorSpace.op_meet (subinterval_meet n₁ n₂))).2 (by
      rw [← Checks.FunctorSpace.splitShape_empty n₁ n₂ (by omega)]
      exact hH.segal _)
  obtain ⟨s, hs₁, hs₂, hs₃⟩ := exists_isEquivalence_comma (hH.isIsofibration_map g)
    (IsPullback.of_hasPullback _ _) hs
  refine ⟨s, ?_, ?_, isCategoricalEquivalence_of_isEquivalence hs₃⟩
  · rw [hs₁, pullback.lift_fst, pullback.lift_snd]
  · rw [hs₂, pullback.lift_fst_assoc, ← H.map_comp]
    congr 3

end AdditionalLemmas.InfinityTwo
