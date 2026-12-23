import Canon.Bridge.Proofs.SpinModular.Pair.ParallelCores
import Canon.Lemmas.Links2.Proofs.FramedLink.TubeFraming
import Canon.Published2.MeridianBand

/-!
# Meridians of components framed along the components

The proofs on modular categories with spin structures colour a meridian of each chosen component of
a link of `ℝ³`, framed along the component, `Canon.RibbonValue.meridians`.  These are the official
meridians `Published2.MeridianBand.framedMeridians`.

## Main statement

* `Published2.Links.MeridianBand.ofPeriodOneFramed_meridians`
-/

open scoped Manifold

namespace Published2.Links.MeridianBand

open Published2.MeridianBand OpenTubeFamily

variable {n m : ℕ} {L : Canon.Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- The point of the unit circle that the proofs read in period one. -/
theorem unitPoint_eq (t : ℝ) :
    Canon.unitPoint ((2 * Real.pi)⁻¹ * t) = Complex.exp (t * Complex.I) := by
  rw [Canon.unitPoint, mul_inv_cancel_left₀ (by positivity), Circle.coe_exp]

/-- **Meridians framed along the components.**  For all tubes about a link of `ℝ³` and every choice
of distinct components, the framed meridians of the proofs, read in period `2π`, are the official
framed meridians for the same tubes and the same components, numbered by `e`. -/
theorem ofPeriodOneFramed_meridians (hτ : L.IsOpenTubeFamily τ) (e : Fin n ≃ Fin L.numComponents)
    (ι : Fin m ↪ Fin L.numComponents) :
    Knot.FramedLink.ofPeriodOneFramed (Canon.RibbonValue.meridians hτ ι ι.injective)
        (Equiv.refl (Fin m)) =
      framedMeridians ((tubeEquiv L e).symm ⟨τ, hτ⟩) (ι.trans e.symm.toEmbedding) := by
  refine Knot.FramedLink.ext' (fun j t => ?_) fun j t => ?_
  · change τ (ι j) (0, Canon.unitPoint _) = τ (e (e.symm (ι j))) ((2 * Real.pi)⁻¹ * 0, _)
    rw [unitPoint_eq, e.apply_symm_apply, mul_zero]
  · have h : ((tubeEquiv L e).symm ⟨τ, hτ⟩).toFun (e.symm (ι j)) =
        τ (ι j) ∘ ((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℂ) :=
      congrArg (fun i (p : ℝ × ℂ) => τ i ((2 * Real.pi)⁻¹ * p.1, p.2)) (e.apply_symm_apply (ι j))
    change fderiv ℝ (τ (ι j)) (0, Canon.unitPoint _) ((2 * Real.pi)⁻¹, 0) =
      fderiv ℝ (((tubeEquiv L e).symm ⟨τ, hτ⟩).toFun (e.symm (ι j))) _ _
    rw [h, fderiv_comp _ ((hτ.smooth _).differentiable (by simp) _)
      (ContinuousLinearMap.differentiableAt _), ContinuousLinearMap.fderiv, unitPoint_eq]
    simp

end Published2.Links.MeridianBand
