/-
The meridian and the longitude of the boundary torus of the truncated model of a cusp.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTorus
import Canon.Published2.HyperbolicDeformation.PeripheralPair

/-!
# The peripheral pair of the truncated model of a cusp

* `Hyperbolic.TruncatedCusp.isPeripheralPair`: in the truncated model of a cusp, the quotient of
  hyperbolic 3-space by the translations by `w₁` and `w₂`, these translations are the meridian and
  the longitude of the boundary torus.
-/

namespace Hyperbolic

/-- The translations by `w₁` and `w₂` are the meridian and the longitude of the boundary torus of
the truncated model of a cusp. -/
theorem TruncatedCusp.isPeripheralPair {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂])
    {m l : (cuspModel w₁ w₂ h).Γ} (hm : (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) = translation w₁)
    (hl : (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) = translation w₂) :
    Published2.HyperbolicDeformation.IsPeripheralPair (cuspModel w₁ w₂ h).universalCovering
      (incl : _ → TruncatedCusp w₁ w₂ h) torus m l := by
  refine ⟨⟨fun q => UpperHalfSpace.mk (q.1 * w₁ + q.2 * w₂) 1 one_pos,
    Continuous.subtype_mk (by fun_prop) _⟩, ⟨fun q => collapse (torus q.1, unitInterval.symm q.2),
      collapse.continuous.comp ((continuous_torus.comp continuous_fst).prodMk
        (unitInterval.continuous_symm.comp continuous_snd))⟩, fun x y => ⟨?_, ?_⟩, fun z => ?_,
    fun x y => ?_⟩
  · change _ = (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) _
    rw [hm, translation_apply]
    refine UpperHalfSpace.ext ?_ rfl
    change ((x + 1 : ℝ) : ℂ) * w₁ + (y : ℂ) * w₂ = (x : ℂ) * w₁ + (y : ℂ) * w₂ + w₁
    push_cast
    ring
  · change _ = (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) _
    rw [hl, translation_apply]
    refine UpperHalfSpace.ext ?_ rfl
    change (x : ℂ) * w₁ + ((y + 1 : ℝ) : ℂ) * w₂ = (x : ℂ) * w₁ + (y : ℂ) * w₂ + w₂
    push_cast
    ring
  · rw [ContinuousMap.coe_mk, unitInterval.symm_zero, collapse_one]
  · rw [ContinuousMap.coe_mk, unitInterval.symm_one, collapse_zero, torus_exp]
    rfl

end Hyperbolic
