import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase

/-!
# Composing a homotopy over a constant one with a coCartesian one

A homotopy over a constant homotopy of the base, followed by a homotopy over any, has a
composite over the second, with coCartesian components if both have.

## Main results

* `InfinityCat.exists_composite_over_fibre`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K X S T : SSet.{u}} {φ : X ⟶ S} {p : S ⟶ T}

/-- The composite of a homotopy over a constant one and a homotopy, over the second. -/
theorem exists_composite_over_fibre [InnerFibration φ] [Quasicategory T]
    (hp : InnerFibration (φ ≫ p)) (a b : K ⊗ Δ[1] ⟶ X) (hab : ι₁ ≫ a = ι₀ ≫ b)
    (haφ : a ≫ φ = fst K Δ[1] ≫ ι₀ ≫ b ≫ φ)
    (ha : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge (φ ≫ p) (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a)))
    (hb : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge (φ ≫ p) (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b))) :
    ∃ c : K ⊗ Δ[1] ⟶ X, ι₀ ≫ c = ι₀ ≫ a ∧ ι₁ ≫ c = ι₁ ≫ b ∧ c ≫ φ = b ≫ φ ∧
      ∀ k : K _⦋0⦌,
        IsCoCartesianEdge (φ ≫ p) (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c)) := by
  have h2 : K ◁ (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2)) =
      fst K (Δ[1] : SSet.{u}) ≫ ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    ext d ⟨k, x⟩
    apply SSet.stdSimplex.ext
    intro l
    change (0 : Fin 2).predAbove ((2 : Fin 3).succAbove (stdSimplex.asOrderHom x l)) = (0 : Fin 2)
    generalize stdSimplex.asOrderHom x l = z
    revert z
    decide
  let π : K ⊗ Δ[2] ⟶ S := K ◁ stdSimplex.σ (0 : Fin 2) ≫ b ≫ φ
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_prism_over (q := φ) a b hab π
    (by rw [← whiskerLeft_comp_assoc, h2, Category.assoc, haφ])
    (by rw [← whiskerLeft_comp_assoc, show stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) from
        SSet.stdSimplex.δ_comp_σ_self (i := (0 : Fin 2)), MonoidalCategory.whiskerLeft_id,
      Category.id_comp])
  refine ⟨K ◁ stdSimplex.δ 1 ≫ σ, ?_, ?_, ?_, fun k => ?_⟩
  · rw [← hσ₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext ⟨⟨m⟩⟩ x i
    rfl
  · rw [← hσ₀, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext ⟨⟨m⟩⟩ x i
    rfl
  · rw [Category.assoc, hσ, ← whiskerLeft_comp_assoc, show stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) from
        SSet.stdSimplex.δ_comp_σ_succ (i := (0 : Fin 2)),
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · have hface : ∀ (i : Fin 3), X.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)) =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) := fun i => by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← lift_const_comp_whiskerLeft_δ,
        Category.assoc]
    rw [← hface 1]
    exact IsCoCartesianEdge.long_of_triangle hp _
      (by rw [hface 2, hσ₂]; exact ha k) (by rw [hface 0, hσ₀]; exact hb k)

end InfinityCat
