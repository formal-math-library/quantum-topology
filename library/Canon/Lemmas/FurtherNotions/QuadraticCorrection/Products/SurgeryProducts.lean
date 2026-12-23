/-
The products of formula (27) from the values on the discs of a 2-handlebody.
-/
import Canon.CGP.QuadraticLinking
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.Linking

/-!
# The products of a surgery presentation

Let `B` be the linking matrix of the framed link of a 2-handlebody, `β` the values of a complex
relative class `x` of degree two on the discs across the tubes and `s` the values of an integral
class `c` on the closed cores.  Then `x · x = βᵀ B β` and `x · c = βᵀ s`.

## Main results

* `FurtherNotions.QuadraticCorrection.linearCombination_cochainCup_self`.
* `FurtherNotions.QuadraticCorrection.linearCombination_cochainCup_intCast`.
-/

open Metric AlgebraicTopology CGP.IsQuadraticLinkingValue
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.QuadraticCorrection

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] {φ : Kirby.Trace (Kirby.attachingMap T) ≃ₜ W}
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {b : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  {z : singularChain W (2 + 2)}

/-- **The square of a relative class.** -/
theorem linearCombination_cochainCup_self
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (hz : Manifold.IsFundamentalCycle oW z)
    (x : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x.1 x.1) z =
      ∑ j, ∑ i, crossValue φ x.1 j * (framedLinkingMatrix T j i : ℂ) * crossValue φ x.1 i := by
  rw [linearCombination_cochainCup_eq_sum hT hW hz x (mem_relativeCocycles_iff.1 x.2).2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [capValue_eq_sum hT hW, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [zsmul_eq_mul, mul_assoc]

/-- **The product of a relative and an integral class.** -/
theorem linearCombination_cochainCup_intCast
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hW : Kirby.IsTwoHandlebodyData oW T φ b η) (hz : Manifold.IsFundamentalCycle oW z)
    (x : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2) {c : singularCochain W ℤ 2}
    (hc : singularCoboundary ℤ W ℤ 2 c = 0) :
    Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x.1 fun s => ((c s : ℤ) : ℂ)) z =
      ∑ j, ((capValue φ c j : ℤ) : ℂ) * crossValue φ x.1 j := by
  have h := singularCoboundary_comp_addMonoidHom_ringChange ℤ ℂ (Int.castAddHom ℂ) c
  rw [hc] at h
  refine (linearCombination_cochainCup_eq_sum hT hW hz x
    (h.trans (funext fun _ => Int.cast_zero))).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_comm, capValue, capValue, Int.cast_sub]
  exact congrArg (· * _) (congrArg₂ _ (discValue_comp (Int.castAddHom ℂ) c _)
    (discValue_comp (Int.castAddHom ℂ) c _))

end FurtherNotions.QuadraticCorrection

end
