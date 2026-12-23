/-
Homotopies of maps into spaces of maps over a base.
-/
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver

/-!
# Homotopies of maps into spaces of maps over a base

Two maps into a space of maps over the base are homotopic when their adjuncts are homotopic over
constant paths of the base.

## Main results

* `InfinityCat.mapOver.exists_homotopy_of_ev`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet

noncomputable section

namespace InfinityCat.mapOver

variable {S T X M : SSet.{u}} {p : S ⟶ T} {q : X ⟶ T}

/-- **A homotopy of adjuncts over constant paths of the base** gives one of the maps. -/
theorem exists_homotopy_of_ev {g g' : M ⟶ mapOver p q} (H : (S ⊗ M) ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ H = (S ◁ g) ≫ ev p q) (h₁ : ι₁ ≫ H = (S ◁ g') ≫ ev p q)
    (hH : H ≫ q = fst _ _ ≫ fst _ _ ≫ p) :
    ∃ K : M ⊗ Δ[1] ⟶ mapOver p q, ι₀ ≫ K = g ∧ ι₁ ≫ K = g' := by
  have hΦ : ((α_ S M Δ[1]).inv ≫ H) ≫ q = fst _ _ ≫ p := by
    rw [Category.assoc, hH]
    simp
  refine ⟨curry p q ((α_ S M Δ[1]).inv ≫ H) hΦ, hom_ext p q ?_, hom_ext p q ?_⟩
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_curry_ev, ← h₀,
      ← Category.assoc]
    exact congrArg (· ≫ H) rfl
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_curry_ev, ← h₁,
      ← Category.assoc]
    exact congrArg (· ≫ H) rfl

end InfinityCat.mapOver

end
