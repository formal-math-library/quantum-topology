import Canon.Lemmas.InfinityCat.DescendsSmallModel
import Canon.Lemmas.InfinityCat.LeftAnodyneDescent
import Canon.Lemmas.InfinityCat.LocalAlongTransformation

/-!
# Descent is invariant under natural equivalence

CoCartesian sections descend to both ends of an invertible homotopy, so they descend along a map
exactly when they descend along a naturally equivalent one.

## Main results

* `InfinityCat.MarkedPair.Descends.of_areNaturallyEquivalent`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.MarkedPair

variable {X S K C : SSet.{u}} [Quasicategory S] {q : X ⟶ S} {v : K ⟶ S} {a b : C ⟶ K}

/-- **Descent is invariant under natural equivalence.** -/
theorem Descends.of_areNaturallyEquivalent (hq : IsCoCartesianFibration q)
    (h : Descends q v a) (hab : AreNaturallyEquivalent a b) : Descends q v b := by
  obtain ⟨H, rfl, rfl, hH⟩ := hab
  have hHv : IsInvertibleTransformation (H ≫ v) := fun c => isInvertibleEdge_of_edge_eq (by
    show v.app _ (SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ H)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc]
    rfl) ((hH c).map v)
  have : Mono (ι₀ : C ⟶ C ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst C)
  exact ((descends_of_leftAnodyne hq (leftAnodyne_ι₀ C) (H ≫ v)).of_comp_right h).comp
    (descends_of_isLocalAlong hq (H ≫ v) ι₁ fun V hV =>
      SSet.isLocalAlong_ι₁_of_isInvertibleTransformation hV _ hHv rfl)

end InfinityCat.MarkedPair
