import Canon.Lemmas.FurtherTheory.RelativeTensor.LocalizedBar
import Canon.Lemmas.FurtherTheory.RelativeTensor.UnitFunctor

/-!
# Balanced functors on `M ×_A A` are determined by their values on pairs

The bar construction `M ×_A A` of a right tensored infinity-category is localised at its
coCartesian edges by the action, which has a section with values in the pairs `(m, 1)`.  So two
functors that invert the coCartesian edges and agree over `[0]` are naturally equivalent.

## Main results

* `FurtherTheory.areNaturallyEquivalent_of_pairs`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory

variable {A M E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- **Balanced functors agree if they do on pairs.**  Two functors out of the bar construction
`M ×_A A` that invert the coCartesian edges and are naturally equivalent over `[0]` are naturally
equivalent. -/
theorem areNaturallyEquivalent_of_pairs [Quasicategory E]
    (h : IsLeftTensored (reversedMonoidal p) r)
    {F G : pullback r (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ⟶ E}
    (hF : ∀ e, IsCoCartesianEdge (barToBase p r (leftModuleOfFunctor.toAlgebra p (𝟙 A))) e →
      InfinityCat.IsInvertibleEdge (Edge.mk' (F.app _ e)))
    (hG : ∀ e, IsCoCartesianEdge (barToBase p r (leftModuleOfFunctor.toAlgebra p (𝟙 A))) e →
      InfinityCat.IsInvertibleEdge (Edge.mk' (G.app _ e)))
    (hFG : AreNaturallyEquivalent
      ((fibre (barToBase p r (leftModuleOfFunctor.toAlgebra p (𝟙 A)))
        (NDelta.pt fun _ => ⦋0⦌)).ι ≫ F)
      ((fibre (barToBase p r (leftModuleOfFunctor.toAlgebra p (𝟙 A)))
        (NDelta.pt fun _ => ⦋0⦌)).ι ≫ G)) : AreNaturallyEquivalent F G := by
  obtain ⟨P, σ, hP, hσ, -⟩ := UnitBar.exists_unitFunctor h
  rw [← Category.assoc] at hσ
  have h₁ := areNaturallyEquivalent_of_section hP hσ hF
  have h₂ := areNaturallyEquivalent_of_section hP hσ hG
  have h₃ := hFG.comp_left (P ≫ σ)
  simp only [Category.assoc] at h₁ h₂ h₃
  exact h₁.symm.trans (h₃.trans h₂)

end FurtherTheory
