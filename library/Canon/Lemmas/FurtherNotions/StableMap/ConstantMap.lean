import Canon.AlgebraicGeometry.GromovWitten.StableMap
import Canon.Lemmas.FurtherTheory.ProjectiveLine.Points
import Canon.Lemmas.FurtherNotions.StableMap.LineCharts

/-!
# Constant maps from the projective line are not stable

The projective line has infinitely many automorphisms, and all of them commute with a constant map.

## Main results

* `FurtherNotions.StableMap.infinite_automorphisms_line`
* `FurtherNotions.StableMap.not_isStableMap_constant`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial
open StatementNotions.GromovWitten

universe u

namespace FurtherNotions.StableMap

variable (k : Type u) [Field k]

/-- Translations by different scalars are different. -/
theorem shearMap_injective (i : Fin 2) :
    Function.Injective fun c : k => projectiveLine.shearMap c i := fun c d h => by
  have h' := (cancel_mono (projectiveLine.chart k i)).1
    ((chart_shearMap k c i).symm.trans ((congrArg (_ ≫ ·) h).trans (chart_shearMap k d i)))
  have := congr($(Spec.map_injective h').hom (X 0))
  simpa using this

/-- The projective line over an infinite field has infinitely many automorphisms over the base. -/
theorem infinite_automorphisms_line [Infinite k] :
    Infinite {e : (projectiveLine k).left ≅ (projectiveLine k).left //
      e.hom ≫ (projectiveLine k).hom = (projectiveLine k).hom} :=
  .of_injective
    (fun c : k => ⟨asIso (projectiveLine.shearMap c 0), projectiveLine.shearMap_hom c 0⟩)
    fun _ _ h => shearMap_injective k 0 (congrArg (fun e => e.1.hom) h)

/-- **A constant map from the projective line is not stable.** -/
theorem not_isStableMap_constant (y : Spec (CommRingCat.of ℂ) ⟶ (projectiveLine ℂ).left) (g d : ℕ) :
    ¬ IsStableMap ((projectiveLine ℂ).hom ≫ y) g d := fun h => by
  have := h.finite_automorphisms
  refine (infinite_automorphisms_line ℂ).not_finite (.of_injective (fun e => (⟨e.1, ?_⟩ :
    {e : (projectiveLine ℂ).left ≅ (projectiveLine ℂ).left //
      e.hom ≫ (projectiveLine ℂ).hom ≫ y = (projectiveLine ℂ).hom ≫ y})) fun e e' he => ?_)
  · rw [← Category.assoc, e.2]
  · exact Subtype.ext (congrArg (fun e => e.1) he)

end FurtherNotions.StableMap
