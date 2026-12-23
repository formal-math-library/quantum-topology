/-
Linking numbers of closed curves under symmetry, homotopy and bounding.
-/
import Canon.Lemmas.Knot.CurveLoop
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Knot.HalfSolvable.LinkingCocycle

/-!
# Linking numbers when curves move

The Gauss linking number of two disjoint closed curves is symmetric, is constant while one of them
moves off the other, and is zero if one of them bounds a chain off the other.

## Main results

* `Knot.HalfSolvable.curveLinkingNumber_symm`.
* `Knot.HalfSolvable.curveLinkingNumber_eq_of_homotopy`.
* `Knot.HalfSolvable.curveLinkingNumber_eq_zero_of_boundary`.
-/

open AlgebraicTopology Set
open scoped ContDiff

noncomputable section

namespace Knot.HalfSolvable

/-- The linking number does not depend on the order of two disjoint curves. -/
theorem curveLinkingNumber_symm {z w : ℝ → EuclideanSpace ℝ (Fin 3)} (hz : ContDiff ℝ 1 z)
    (hw : ContDiff ℝ 1 w)
    (hne : ∀ s t, z s ≠ w t) : curveLinkingNumber z w = curveLinkingNumber w z := by
  rw [curveLinkingNumber, curveLinkingNumber, linkingIntegral_symm hz hw hne]

/-- The linking number with a fixed curve is constant along a homotopy that misses it. -/
theorem curveLinkingNumber_eq_of_homotopy {z γ₀ γ₁ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hz : ContDiff ℝ 1 z)
    (hp : Function.Periodic z (2 * Real.pi)) (h₀ : ContDiff ℝ 1 γ₀) (h₁ : ContDiff ℝ 1 γ₁)
    (H : C(unitInterval × Circle, EuclideanSpace ℝ (Fin 3))) (hH : ∀ q, H q ∉ range z)
    (H₀ : ∀ t, H (0, Circle.exp t) = γ₀ t) (H₁ : ∀ t, H (1, Circle.exp t) = γ₁ t) :
    curveLinkingNumber z γ₀ = curveLinkingNumber z γ₁ := by
  let ℓ₀ : C(Circle, EuclideanSpace ℝ (Fin 3)) := H.comp ⟨fun w => (0, w), by fun_prop⟩
  let ℓ₁ : C(Circle, EuclideanSpace ℝ (Fin 3)) := H.comp ⟨fun w => (1, w), by fun_prop⟩
  have e₀ : ∀ w, ℓ₀ w ∉ range z := fun w => hH (0, w)
  have e₁ : ∀ w, ℓ₁ w ∉ range z := fun w => hH (1, w)
  rw [curveLinkingNumber_eq_linkingWith hz hp h₀ ℓ₀ e₀ H₀,
    curveLinkingNumber_eq_linkingWith hz hp h₁ ℓ₁ e₁ H₁]
  exact linkingWith_eq_of_homotopy hz hp e₀ e₁ H hH (fun w => rfl) fun w => rfl

/-- A curve which bounds a chain off a closed curve has linking number zero with it. -/
theorem curveLinkingNumber_eq_zero_of_boundary {z γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hz : ContDiff ℝ 1 z)
    (hp : Function.Periodic z (2 * Real.pi)) (hγ : ContDiff ℝ 1 γ)
        (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3)))
    (hℓγ : ∀ t, ℓ (Circle.exp t) = γ t) {w : singularChain (EuclideanSpace ℝ (Fin 3)) 2}
    (hw : w ∈ singularChainsIn (EuclideanSpace ℝ (Fin 3)) (range z)ᶜ 2)
    (hbd : singularChainBoundary (EuclideanSpace ℝ (Fin 3)) 2 w = loopChain ℓ)
        (hℓ : ∀ u, ℓ u ∉ range z) :
    curveLinkingNumber z γ = 0 := by
  obtain ⟨μ, hμ, hμv⟩ := exists_linkingCocycle hz hp
  have h := linearCombination_singularCoboundary_eq (R := ℤ) 1 μ w
  rw [hμ.linearCombination_eq_zero hw, hbd,
    hμv ℓ (by rw [funext hℓγ]; exact hγ) hℓ, funext hℓγ] at h
  exact h.symm

end Knot.HalfSolvable
