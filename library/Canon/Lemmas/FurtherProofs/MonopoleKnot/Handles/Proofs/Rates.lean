/-
Turn rates of maps to the circle in coordinates and along curves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.TurnRate

/-!
# Turn rates in coordinates and along curves

## Main results

* `MonopoleKnot.exists_rates_of_isLocalDiffeomorphAt`: rates in coordinates.
* `MonopoleKnot.exists_turnRate_eq`: turn rates along a curve.
-/

noncomputable section

open Set Function Topology Filter Complex Canon.Sutured
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.MonopoleKnot

open PropertyP

variable {N Y : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A curve has a velocity, along which maps to the circle turn as on the curve. -/
theorem exists_turnRate_eq {γ : ℝ → N} {s : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ s) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ∀ {f : N → ℂ} {k : ℝ},
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) f (γ s) → ‖f (γ s)‖ = 1 →
        HasDerivAt (fun t => f (γ t)) (k * I * f (γ s)) s → turnRate (fun _ => v) f (γ s) = k := by
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), v = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s (1 : ℝ) :=
    ⟨_, rfl⟩
  refine ⟨v, fun {f k} hf hn h => ?_⟩
  have h1 : complexRate (fun _ => v) f (γ s) = k * I * f (γ s) := by
    obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (f ∘ γ) s := ⟨_, rfl⟩
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (f ∘ γ) s L := hL ▸ (hf.comp s hγ).hasMFDerivAt
    have h3 : HasFDerivAt (f ∘ γ) L s := h2.hasFDerivAt
    rw [← h3.hasDerivAt.unique h, hL, mfderiv_comp s hf hγ, complexRate, hv]
    rfl
  have h2 : conj (f (γ s)) * (k * I * f (γ s)) = k * I := by
    rw [mul_left_comm, mul_comm (conj _), mul_conj, normSq_eq_norm_sq, hn]
    simp
  rw [turnRate_eq_im hf, h1, h2]
  simp

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- Derivatives and turn rates in coordinates. -/
theorem exists_rates_of_isLocalDiffeomorphAt {g : N → Y} {x : N}
    (hg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x) :
    ∃ D : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ {f : Y → ℝ} {f' : N → ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (g x) → f' =ᶠ[𝓝 x] f ∘ g →
        ∀ v, rateAlong (fun _ => v) f' x = rateAlong (fun _ => D v) f (g x)) ∧
      ∀ {E : Y → ℂ} {E' : N → ℂ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) E (g x) → E' =ᶠ[𝓝 x] E ∘ g →
        ∀ v, turnRate (fun _ => v) E' x = turnRate (fun _ => D v) E (g x) := by
  obtain ⟨D, hD⟩ : ∃ D : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ {f : Y → ℝ} {f' : N → ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (g x) → f' =ᶠ[𝓝 x] f ∘ g →
        ∀ v, rateAlong (fun _ => v) f' x = rateAlong (fun _ => D v) f (g x) :=
    ⟨hg.mfderivToContinuousLinearEquiv (by simp), fun hf h v => by
      rw [rateAlong, h.mfderiv_eq, mfderiv_comp x hf (hg.mdifferentiableAt (by simp))]
      rfl⟩
  refine ⟨D, hD, fun {E E'} hE h v => ?_⟩
  have h1 := hD (f := fun y => (E y).re) (reCLM.differentiableAt.mdifferentiableAt.comp _ hE)
    (h.mono fun y hy => congrArg re hy) v
  have h2 := hD (f := fun y => (E y).im) (imCLM.differentiableAt.mdifferentiableAt.comp _ hE)
    (h.mono fun y hy => congrArg im hy) v
  have h3 : E' x = E (g x) := h.self_of_nhds
  rw [turnRate, turnRate, ← h1, ← h2, h3]

end FurtherProofs.MonopoleKnot
