/-
Crossing maps on other fibres of the product of a surface and a circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CircleProduct
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.SeamSheets

/-!
# Crossing maps

In the product of a surface and a circle a map which crosses another one on one surface does so on
all.

## Main results

* `FurtherProofs.PropertyP.IsCircleProduct.isCrossing`
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {g : S → ℂ}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {b : N → ℂ}
  {J : S × ℝ → N}

/-- **A crossing map on one surface** of the product with a circle is one on all. -/
theorem IsCircleProduct.isCrossing (hJ : IsCircleProduct J) (hb : IsCircleMap b) {t : ℝ}
    (h : IsCrossing g fun s => b (J (s, t))) (t' : ℝ) : IsCrossing g fun s => b (J (s, t')) :=
  .of_homotopy (B := fun p => b (J (p.2, p.1)))
    (hb.contMDiff.continuous.comp (hJ.isLocalDiffeomorph.contMDiff.continuous.comp
      continuous_swap)) (fun _ => hb.norm_eq_one _) h t'

end FurtherProofs.PropertyP
