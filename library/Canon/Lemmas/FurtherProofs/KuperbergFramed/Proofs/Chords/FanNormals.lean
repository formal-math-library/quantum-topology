/-
A fan arrives at the surface along the normal, seen in the coordinates of another framing.
-/
import Mathlib.Analysis.Normed.Module.Normalize
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.FanLines

/-!
# The normal of the surface in another framing

A fan of a framing arrives at the Heegaard surface along the normal in the metric of this framing.
In the coordinates of another framing the normal is `normalSeen`, and the unit vectors along the fan
converge to it.

## Main definitions

* `FurtherProofs.KuperbergFramed.normalSeen`

## Main results

* `FurtherProofs.KuperbergFramed.tendsto_fan_surface`
-/

open Set Filter Topology Kuperberg Manifold Manifold3.KKT
open IsPresentedFraming (IsFan fanVelocity)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The normal of the surface `k = 0` in the metric of the framing `F`, of length one in the
coordinates of the framing `E`; it points to the side `0 < k`. -/
def normalSeen {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (E F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (k : M → ℝ) (p : M) :
    VecThree := ‖(E p).symm (F p (gradVec F k p))‖⁻¹ • (E p).symm (F p (gradVec F k p))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The gradient of a multiple of a function. -/
theorem gradVec_const_mul (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    {f : M → ℝ} {p : M} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f p) (c : ℝ) :
    gradVec F (fun q => c * f q) p = c • gradVec F f p := by
  ext i
  have h : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun q => c * f q) p = c • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f p :=
    const_smul_mfderiv hf c
  rw [gradVec_apply, frameGradient, h]
  rfl

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ}
  {σ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ Θ : EuclideanSpace ℝ (Fin 3) → M}
  {E G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **A fan arrives at the surface along the normal**, off the base points. -/
theorem tendsto_fan_surface (hσ : σ = 1 ∨ σ = -1) (hE : IsFraming o E) (hG : IsFraming o G)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hχ : IsSurfaceChart o h χ)
    (hΘ : IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    {W : M → VecThree}
    (hW : ∀ v, 0 < σ * v 2 → ∃ c : ℝ, 0 < c ∧ W (Θ v) = (c * σ) • fanVelocity E Θ v)
    {p : M} (hp : h p = 0) (hpχ : p ≠ χ !₂[0, σ / 2, 0]) (hpγ : ∀ j, p ≠ γ j 1) :
    Tendsto (fun q => ‖W q‖⁻¹ • W q) (𝓝[Θ '' {v | 0 < σ * v 2}] p)
      (𝓝 (normalSeen E G (fun p => σ * h p) p)) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨ψ, hψ, rfl⟩ := exists_isSurfaceChart o hh hp (hreg p hp)
  have hN : gradVec G h (ψ 0) ≠ 0 := gradVec_ne_zero (hreg _ hp)
  have hb : ψ 0 ∉ Θ '' {v | 0 < σ * v 2} := fun hb => by
    obtain ⟨-, -, -, -, ⟨d, -, -, hop, -⟩, -⟩ := id hΘ
    exact (hop.subset hb).1.2 (by simp [hp])
  let T : M × VecThree → VecThree := fun q => (E q.1).symm (G q.1 q.2)
  have hT : Continuous T := hE.continuous_symm.comp hG.1
  have hT1 {r : ℝ} (hr : 0 < r) (q : M) (v : VecThree) :
      ‖T (q, r • v)‖⁻¹ • T (q, r • v) = ‖T (q, v)‖⁻¹ • T (q, v) := by
    rw [show T (q, r • v) = r • T (q, v) by simp [T]]
    exact NormedSpace.normalize_smul_of_pos hr _
  have hT0 : T (ψ 0, σ • unitNormal G h (ψ 0)) ≠ 0 := by
    refine ((E _).symm.map_ne_zero_iff.2 ((G _).map_ne_zero_iff.2 (smul_ne_zero hσ0 ?_)))
    rw [← norm_ne_zero_iff, norm_unitNormal hN]
    exact one_ne_zero
  have hlim (x : VecThree) (hx : x 2 = 0) (hxp : Θ x = ψ 0) :
      Tendsto (fun v => ‖W (Θ v)‖⁻¹ • W (Θ v)) (𝓝[{v | 0 < σ * v 2}] x)
        (𝓝 (normalSeen E G (fun p => σ * h p) (ψ 0))) := by
    have h1 := tendsto_fanVelocity hG hh hσ hψ hΘ (y := 0) (by simp) hpγ hN hx hxp
    have h2 : Tendsto Θ (𝓝[{v | 0 < σ * v 2}] x) (𝓝 (ψ 0)) := hxp ▸
      (hΘ.1 x (show 0 ≤ σ * x 2 by rw [hx, mul_zero])).mono_left
        (nhdsWithin_mono x fun v (hv : 0 < σ * v 2) => hv.le)
    have h3 := hT.continuousAt.tendsto.comp (h2.prodMk_nhds (h1.const_smul σ))
    have h4 := (h3.norm.inv₀ (norm_ne_zero_iff.2 hT0)).smul h3
    have h5 : normalSeen E G (fun p => σ * h p) (ψ 0) =
        ‖T (ψ 0, σ • unitNormal G h (ψ 0))‖⁻¹ • T (ψ 0, σ • unitNormal G h (ψ 0)) := by
      rw [← hT1 (norm_pos_iff.2 hN), smul_comm, norm_smul_unitNormal hN,
        ← gradVec_const_mul G (hh.mdifferentiableAt (by simp))]
      rfl
    rw [h5]
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    obtain ⟨c, hc, hcv⟩ := hW v hv
    have h6 : 0 < ‖fanVelocity G Θ v‖ :=
      norm_pos_iff.2 (fanVelocity_ne_zero (hΘ.2.2.2.1 v hv).1)
    have h7 : W (Θ v) = T (Θ v, (c * ‖fanVelocity G Θ v‖) • σ •
        ‖fanVelocity G Θ v‖⁻¹ • fanVelocity G Θ v) := by
      rw [hcv, smul_smul, smul_smul, show c * ‖fanVelocity G Θ v‖ * σ * ‖fanVelocity G Θ v‖⁻¹ =
        c * σ by field_simp]
      simp [T, fanVelocity]
    rw [h7]
    exact (hT1 (mul_pos hc h6) _ _).symm
  refine fun O hO => mem_nhdsWithin_iff_eventually.2 ?_
  filter_upwards [eventually_of_notMem_fan hσ0 hχ.1.continuous.continuousAt hΘ hb hpχ
    (P := fun v => ‖W (Θ v)‖⁻¹ • W (Θ v) ∈ O) fun x hx hxp => hlim x hx hxp hO]
  rintro _ hq ⟨v, hv, rfl⟩
  exact hq v hv rfl

end FurtherProofs.KuperbergFramed

end
