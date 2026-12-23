import Canon.Lemmas.Manifold.HalfLine

/-!
# The half plane parametrises the half cylinder over the circle

The map `(θ, t) ↦ (θ mod 1, t)` from the plane to `ℝ / ℤ × [0, ∞)` is smooth on the closed half
plane `t ≥ 0` and its derivative there sends the coordinate vectors to the horizontal and the
vertical unit vector, also at the boundary `t = 0`. So a differentiable function on the half
cylinder becomes, in the parameters, a function of two real variables that is differentiable
within the half plane, and first-order statements on the half cylinder near its boundary reduce
to calculus in the plane.

## Main results

* `FurtherProofs.DInvariant.Manifold.hasMFDerivWithinAt_halfLineMk`: the derivative of `t ↦
  halfLineMk t` within `[0, ∞)`. -/

open Set Topology Manifold

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

/-- Within `[0, ∞)` the parametrisation `t ↦ halfLineMk t` of the half line has the derivative
`s ↦ s • single 0 1`, also at the end point. -/
theorem hasMFDerivWithinAt_halfLineMk {t : ℝ} (ht : 0 ≤ t) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 1) halfLineMk (Ici 0) t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
  refine ⟨continuous_halfLineMk.continuousWithinAt, ?_⟩
  have h1 : HasFDerivWithinAt (fun s : ℝ => s • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
      (Ici 0) t := ((hasFDerivAt_id t).smul_const _).hasFDerivWithinAt
  simp only [mfld_simps, chartAt_self_eq]
  have key : ∀ s ∈ Ici (0 : ℝ), ((𝓡∂ 1) ∘ halfLineMk) s =
      s • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
    intro s hs
    change (EuclideanSpace.single (0 : Fin 1) (max s 0) : EuclideanSpace ℝ (Fin 1)) = _
    rw [max_eq_left hs]
    ext i
    rw [Subsingleton.elim i 0]
    simp
  exact h1.congr key (key t ht)

end FurtherProofs.DInvariant.Manifold
