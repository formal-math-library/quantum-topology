/-
The connection form of the ghost vacua does not depend on the family of preferred frames.
-/
import Canon.Lemmas.FurtherNotions.Ghost.Line

/-!
# Uniqueness of the connection form

Two families of preferred frames along a path of pointed curves agree up to signs.  Where both are
differentiable on each vector these signs are locally constant, so that both frames have the same
connection form.

## Main results

* `FurtherNotions.Ghost.IsConnectionForm.unique`: the uniqueness.
-/

open Filter Topology AlgebraicTopology BordismB FarTopology.ConformalBlocks

noncomputable section

namespace FurtherNotions.Ghost

variable {S : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve S m}
  {L : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)} {t : ℝ}
  {ℓ : PointIndex S m → LaurentSeries ℂ} {e e' : ℝ → Module.Dual ℂ (Fock (PointIndex S m))}
  {θ θ' : ℂ}

/-- **The connection form is the same for all families of preferred frames.** -/
theorem IsConnectionForm.unique (hL : S.surface.IsCupLagrangian L)
    (he : ∀ᶠ τ in 𝓝 t, IsPreferredFrame (c τ) L (e τ))
    (he' : ∀ᶠ τ in 𝓝 t, IsPreferredFrame (c τ) L (e' τ))
    (h : IsConnectionForm e t ℓ θ) (h' : IsConnectionForm e' t ℓ θ') : θ = θ' := by
  obtain ⟨v, hv⟩ := he'.self_of_nhds.exists_apply_eq_one
  obtain ⟨ε, hε, hεt⟩ : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ e t = ε • e' t := by
    rcases he.self_of_nhds.eq_or_eq_neg he'.self_of_nhds hL with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_smul]⟩
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hsum : Tendsto (fun τ => e τ v + ε * e' τ v) (𝓝 t) (𝓝 (2 * ε)) := by
    have h1 := (h v).continuousAt.tendsto.add ((h' v).continuousAt.tendsto.const_mul ε)
    rwa [hεt, LinearMap.smul_apply, hv, smul_eq_mul, mul_one, ← two_mul] at h1
  have hev : (fun τ => e τ v) =ᶠ[𝓝 t] fun τ => ε * e' τ v := by
    filter_upwards [he, he', hsum.eventually_ne (mul_ne_zero two_ne_zero hε0)] with τ hτ hτ' hne
    rcases hτ.eq_or_eq_neg hτ' hL with h1 | h1 <;> rcases hε with rfl | rfl <;>
      simp_all
  have hd := ((h v).congr_of_eventuallyEq hev.symm).unique ((h' v).const_mul ε)
  rw [hεt, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hv, mul_one,
    mul_one, mul_add, mul_comm θ] at hd
  exact mul_left_cancel₀ hε0 (add_left_cancel hd)

end FurtherNotions.Ghost

end
