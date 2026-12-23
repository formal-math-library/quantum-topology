/-
The direction of a fan as a field on a handlebody.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.FanLines

/-!
# The field of directions of a fan

The direction of a fan is a continuous field on the handlebody without the discs. Along the surface
it is continued by the normal, but not at the base points and where the fan starts.

## Main results

* `FurtherProofs.KuperbergFramed.exists_fanField`: the field.
-/

open Set Metric Filter Function Topology Kuperberg Manifold Manifold3.KKT
open IsPresentedFraming (IsFan fanVelocity)
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {σ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ Θ : VecThree → M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {c : VecThree}

/-- **The direction of a fan** is a continuous field on the handlebody without the discs, up to the
surface, where it is the normal. -/
theorem exists_fanField (hσ : σ = 1 ∨ σ = -1) (hF : IsFraming o F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hχ : ContinuousAt χ c)
    (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (c + q)) Θ) :
    ∃ V : M → VecThree,
      (∀ v, 0 < σ * v 2 → V (Θ v) = ‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v) ∧
      (∀ p, h p = 0 → V p = unitNormal F h p) ∧
      ∀ p, p ∈ Θ '' {v | 0 < σ * v 2} ∨ (h p = 0 ∧ p ≠ χ c ∧ ∀ j, p ≠ γ j 1) →
        ContinuousWithinAt V (Θ '' {v | 0 < σ * v 2} ∪ {p | h p = 0}) p := by
  classical
  obtain ⟨w, hw, hws, hwt, hwΘ⟩ := exists_fanChart hΘ
  have hpos : ∀ p ∈ Θ '' {v | 0 < σ * v 2}, h p ≠ 0 := fun p hp hp0 => by
    obtain ⟨-, -, -, -, ⟨d, -, -, hop, -⟩, -⟩ := id hΘ
    exact (hop.subset hp).1.2 (by simp [hp0])
  have hwv : ∀ v, 0 < σ * v 2 → w (Θ v) = v := fun v hv => by
    rw [← hwΘ]
    exact w.right_inv (hwt.ge hv)
  obtain ⟨V, hV, hV0⟩ : ∃ V : M → VecThree,
      (∀ v, 0 < σ * v 2 → V (Θ v) = ‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v) ∧
        ∀ p, h p = 0 → V p = unitNormal F h p :=
    ⟨fun p => if h p = 0 then unitNormal F h p else
      ‖fanVelocity F Θ (w p)‖⁻¹ • fanVelocity F Θ (w p),
      fun v hv => (if_neg (hpos _ ⟨v, hv, rfl⟩)).trans (by rw [hwv v hv]), fun p hp => if_pos hp⟩
  refine ⟨V, hV, hV0, fun p hp => ?_⟩
  rcases hp with hp | ⟨hp0, hpc, hpγ⟩
  · obtain ⟨v₀, hv₀, rfl⟩ := hp
    have h1 : ContinuousAt w (Θ v₀) := w.continuousAt (hws.ge ⟨v₀, hv₀, rfl⟩)
    have h2 := continuousAt_fanVelocity hF hΘ hv₀
    rw [← hwv v₀ hv₀] at h2
    have h3 : fanVelocity F Θ (w (Θ v₀)) ≠ 0 := by
      rw [hwv v₀ hv₀]
      exact fanVelocity_ne_zero (hΘ.2.2.2.1 v₀ hv₀).1
    have h4 := h2.comp (f := w) h1
    refine (((h4.norm.inv₀ (norm_ne_zero_iff.2 h3)).smul h4).congr ?_).continuousWithinAt
    filter_upwards [w.open_source.mem_nhds (hws.ge ⟨v₀, hv₀, rfl⟩)] with q hq
    obtain ⟨v, hv, rfl⟩ := hws.le hq
    exact (hV v hv).symm ▸ by simp [hwv v hv]
  · have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hN : gradVec F h p ≠ 0 := gradVec_ne_zero (hreg p hp0)
    have hNc : ContinuousAt (unitNormal F h) p :=
      ((continuous_gradVec hF hh).continuousAt.norm.inv₀ (norm_ne_zero_iff.2 hN)).smul
        (continuous_gradVec hF hh).continuousAt
    intro O hO
    rw [hV0 p hp0] at hO
    obtain ⟨ψ, hψ, hψp⟩ := exists_isSurfaceChart o hh hp0 (hreg p hp0)
    have h1 := eventually_of_notMem_fan hσ0 hχ hΘ (fun hb => hpos p hb hp0) hpc
      (P := fun v => ‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v ∈ O) fun x hx hxp => by
        have h2 := tendsto_fanVelocity hF hh hσ hψ hΘ (y := 0) (by simp)
          (by rw [hψp]; exact hpγ) (by rw [hψp]; exact hN) hx (hxp.trans hψp.symm)
        rw [hψp] at h2
        exact h2 hO
    have h3 : ∀ᶠ q in 𝓝 p, unitNormal F h q ∈ O := hNc hO
    change ∀ᶠ q in 𝓝[_] p, V q ∈ O
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h3.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with q hq hqN hqU
    rcases hqU with ⟨v, hv, rfl⟩ | hq0
    · exact (hV v hv).symm ▸ hq v hv rfl
    · exact (hV0 q hq0).symm ▸ hqN

end FurtherProofs.KuperbergFramed
