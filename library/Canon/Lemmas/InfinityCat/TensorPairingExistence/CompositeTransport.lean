import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.NerveQCat

/-!
# Transport along two composable edges

For a coCartesian fibration over `N(D)`, transport along an edge followed by transport along a
second one is naturally equivalent, in the fibre at the end, to transport along their composite.

## Main results

* `InfinityCat.IsCoCartesianFibration.areNaturallyEquivalent_transport_composite`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {D : Type u} [Category.{0} D] {K X : SSet.{u}} {p : X ⟶ nerve D}

/-- Ends of coCartesian transformations over two composable edges and over their composite, with
one start, are naturally equivalent in the fibre at the end. -/
theorem IsCoCartesianFibration.areNaturallyEquivalent_transport_composite
    (hp : IsCoCartesianFibration p) {s t o : (nerve D) _⦋0⦌} {e : Edge s t} {c : Edge t o}
    {d : Edge s o} (hecd : Edge.CompStruct e c d) {h₁ h₂ h₃ : K ⊗ Δ[1] ⟶ X}
    (hh₁ : IsCoCartesianTransformation p e.edge h₁) (hh₂ : IsCoCartesianTransformation p c.edge h₂)
    (hh₃ : IsCoCartesianTransformation p d.edge h₃) (h₁₂ : ι₁ ≫ h₁ = ι₀ ≫ h₂)
    (h₁₃ : ι₀ ≫ h₁ = ι₀ ≫ h₃) {g g' : K ⟶ fibre p o} (hg : ι₁ ≫ h₂ = g ≫ (fibre p o).ι)
    (hg' : ι₁ ≫ h₃ = g' ≫ (fibre p o).ι) : AreNaturallyEquivalent g g' := by
  have := hp.1
  let τ : Δ[2] ⟶ nerve D := SSet.yonedaEquiv.symm hecd.simplex
  have hτ : ∀ (i : Fin 3) (f : (nerve D) _⦋1⦌), (nerve D).δ i hecd.simplex = f →
      K ◁ stdSimplex.δ i ≫ snd K Δ[2] ≫ τ = snd K Δ[1] ≫ SSet.yonedaEquiv.symm f := fun i f h => by
    rw [whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, h]
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_prism_over (q := p) h₁ h₂ h₁₂ (snd K Δ[2] ≫ τ)
    ((hτ 2 _ hecd.d₂).trans hh₁.1.symm) ((hτ 0 _ hecd.d₀).trans hh₂.1.symm)
  let h := K ◁ stdSimplex.δ 1 ≫ σ
  have hh : IsCoCartesianTransformation p d.edge h := by
    refine ⟨by rw [Category.assoc, hσ]; exact hτ 1 _ hecd.d₁, fun k => ?_⟩
    have hface : ∀ (i : Fin 3), X.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)) =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) := fun i => by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← lift_const_comp_whiskerLeft_δ,
        Category.assoc]
    rw [← hface 1]
    exact IsCoCartesianEdge.long_of_triangle hp.1 _
      (by rw [hface 2, hσ₂]; exact hh₁.2 k) (by rw [hface 0, hσ₀]; exact hh₂.2 k)
  have e₀ : (ι₀ : K ⟶ K ⊗ Δ[1]) ≫ K ◁ stdSimplex.δ (1 : Fin 3) =
      ι₀ ≫ K ◁ stdSimplex.δ (2 : Fin 3) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    ext ⟨⟨m⟩⟩ x i
    rfl
  have e₁ : (ι₁ : K ⟶ K ⊗ Δ[1]) ≫ K ◁ stdSimplex.δ (1 : Fin 3) =
      ι₁ ≫ K ◁ stdSimplex.δ (0 : Fin 3) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    ext ⟨⟨m⟩⟩ x i
    rfl
  refine hp.areNaturallyEquivalent_transport d hh hh₃ ?_ ?_ hg'
  · rw [← h₁₃, ← hσ₂, ← Category.assoc, e₀, Category.assoc]
  · rw [← hg, ← hσ₀, ← Category.assoc, e₁, Category.assoc]

end InfinityCat
