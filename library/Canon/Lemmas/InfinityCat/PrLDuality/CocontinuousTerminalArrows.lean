import Canon.Lemmas.InfinityCat.PrLDuality.Mate
import Canon.Lemmas.InfinityCat.PresentableLimits.OverObjects

/-!
# Terminal arrows of cocontinuous functors

A strongly final object over `d` is an arrow to `d`, so a cocontinuous functor out of a presentable
infinity-category into another has terminal arrows to all objects.

## Main results

* `InfinityCat.hasTerminalArrows_of_isStronglyFinal`.
* `InfinityCat.hasTerminalArrows_of_preservesSmallColimits`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D : SSet.{u}}

/-- A functor has terminal arrows if the objects over each object have a strongly final one. -/
theorem hasTerminalArrows_of_isStronglyFinal {f : C ⟶ D}
    (h : ∀ d, ∃ u : (overObjects f d) _⦋0⦌, IsStronglyFinal u) : HasTerminalArrows f := by
  intro d
  obtain ⟨u, hu⟩ := h d
  let H := overObjects.homotopy (SSet.yonedaEquiv.symm u)
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hα : ∀ i : Fin 2, arrowAt (lift (snd Δ[1] Δ[0]) (fst Δ[1] Δ[0]) ≫ H) pt =
      homotopyTrace H pt := fun _ => by
    rw [arrowAt, homotopyTrace, ← Category.assoc, comp_lift, lift_snd, lift_fst]
  refine ⟨(overObjects.base f d).app _ u,
    arrowAt (lift (snd Δ[1] Δ[0]) (fst Δ[1] Δ[0]) ≫ H) pt, ?_, ?_,
    isTerminalArrow_of_isStronglyFinal u hu⟩
  · rw [hα 1]
    refine (δ_one_component H pt).trans ?_
    rw [overObjects.ι₀_homotopy, SSet.yonedaEquiv_symm_zero, const_comp, const_comp,
      const_app_zero]
  · rw [hα 0]
    refine (δ_zero_component H pt).trans ?_
    rw [overObjects.ι₁_homotopy, const_app_zero]

/-- A cocontinuous functor between presentable infinity-categories has terminal arrows. -/
theorem hasTerminalArrows_of_preservesSmallColimits [Quasicategory C] [Quasicategory D]
    (hC : IsPresentable.{w} C) (hD : IsPresentable.{w} D) {f : C ⟶ D}
    (hf : PreservesSmallColimits.{w} f) : HasTerminalArrows f :=
  hasTerminalArrows_of_isStronglyFinal (exists_isStronglyFinal_overObjects hC
    (hasSmallFillers_of_locallySmall hD.2.1) f ((preservesSmallColimits_iff f).1 hf))

end InfinityCat
