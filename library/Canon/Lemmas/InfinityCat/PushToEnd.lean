import Canon.Lemmas.InfinityCat.SupSquare

/-!
# Pushing a cylinder to its end

## Main results

* `InfinityCat.exists_pushToEnd`: a cylinder contracts to its end, relative to the end.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- A cylinder contracts to its end, relative to the end. -/
theorem exists_pushToEnd (K : SSet.{u}) : ∃ m : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ K ⊗ Δ[1],
    ι₀ ≫ m = 𝟙 _ ∧ ι₁ ≫ m = fst _ _ ≫ ι₁ ∧ ι₀ ▷ Δ[1] ≫ m = 𝟙 _ ∧
      ι₁ ▷ Δ[1] ≫ m = fst _ _ ≫ ι₁ := by
  refine ⟨lift (fst _ _ ≫ fst _ _) (snd K Δ[1] ▷ Δ[1] ≫ supSquare), ?_, ?_, ?_, ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [Category.assoc, lift_snd, ι₀_comp_assoc, ι₀_supSquare, Category.comp_id, Category.id_comp]
  · refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [Category.assoc, lift_snd, ι₁_comp_assoc, ι₁_supSquare]
    simp
  · refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [Category.assoc, lift_snd, ← comp_whiskerRight_assoc, Category.id_comp,
      ← lift_zero_const_supSquare (snd K Δ[1])]
    rfl
  · refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [Category.assoc, lift_snd, ← comp_whiskerRight_assoc]
    exact (lift_one_const_supSquare (snd K Δ[1])).trans (by simp)

end InfinityCat
