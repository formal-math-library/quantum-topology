/-
The map on one side of a fibre is a crossing map, up to homotopy.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Crossing
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.PairingClass
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.LevelClosure

/-!
# Crossing maps on the sides of a fibre

A map to the circle next to a side and to the level `-1` of a map `E` is carried to a collar of the
fibre of `E` over `1` by the flow that stops at the side.  It is there a crossing map, up to a
homotopy, if it is dual to the given map on the moved fibre.

## Main results

* `FurtherProofs.PropertyP.IsSlowFlow.exists_isCrossing`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {H : N → ℝ} {E b f : N → ℂ} {φ : ℝ → N → N} {J : S × ℝ → N} {ρ : ℝ}

/-- **Crossing maps on one side of a fibre.** -/
theorem IsSlowFlow.exists_isCrossing (o : Manifold.Orientation (𝓡 2) S) (hφ : IsSlowFlow H E φ)
    (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi)
    (hf : ∀ y, (H y = 0 → E y = -1) → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ f y ∧ ‖f y‖ = 1)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ y, ‖b y‖ = 1) (h3 : HasDualCurves (univ : Set S) 3)
    (hp : |circlePairing o (fun s => f (φ Real.pi (J (s, 0))))
      fun s => b (φ Real.pi (J (s, 0)))| = 1) :
    ∃ η : S → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ η ∧
      IsCrossing (fun s => f (φ (Real.pi - ρ / 2) (J (s, ρ / 2))) * exp (η s * I))
        fun s => b (J (s, 0)) := by
  have hρ0 := hJ.pos
  -- the points through which the fibre moves
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, H (φ (Real.pi - u * (ρ / 2)) (J (s, u * (ρ / 2)))) = 0 →
      E (φ (Real.pi - u * (ρ / 2)) (J (s, u * (ρ / 2)))) = -1 := fun u hu s h0 => by
    have h1 : 0 ≤ u * (ρ / 2) := by have := hu.1; positivity
    have h2 : u * (ρ / 2) ≤ ρ / 2 := mul_le_of_le_one_left (by linarith) hu.2
    have h4 := (hφ.arrive h1 (by linarith) (by linarith)
      (hJ.apply_eq s _ ⟨by linarith, by linarith⟩) h0 (right_mem_Icc.2 (by linarith))).2
    rw [h4, add_sub_cancel, exp_pi_mul_I]
  have hmove : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞
      fun p : ℝ × S => φ (Real.pi - p.1 * (ρ / 2)) (J (p.2, p.1 * (ρ / 2))) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × S => p.1 * (ρ / 2) :=
      contMDiff_fst.mul contMDiff_const
    exact hφ.contMDiff.comp ((contMDiff_const.sub h1).prodMk
      (hJ.contMDiff.comp (contMDiff_snd.prodMk h1)))
  have hfs : ∀ u ∈ Icc (0 : ℝ) 1, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
      fun s => f (φ (Real.pi - u * (ρ / 2)) (J (s, u * (ρ / 2)))) := fun u hu s =>
    (hf _ (hpt u hu s)).1.comp s
      ((hmove.comp (contMDiff_const.prodMk contMDiff_id : ContMDiff (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        fun s : S => (u, s))) s)
  have hbs : ∀ u : ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => b (φ (u * Real.pi) (J (s, 0))) := fun u =>
    hb.comp (hφ.contMDiff.comp (contMDiff_const.prodMk
      (hJ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))))
  -- the pairing next to the fibre
  have h1 := circlePairing_congr o
    (F := fun u s => f (φ (Real.pi - u * (ρ / 2)) (J (s, u * (ρ / 2)))))
    (b := fun s => b (J (s, 0)))
    (fun p hp => ContinuousAt.continuousWithinAt ((hf _ (hpt p.1 hp.1 p.2)).1.continuousAt.comp
      (f := fun p : ℝ × S => φ (Real.pi - p.1 * (ρ / 2)) (J (p.2, p.1 * (ρ / 2))))
      hmove.continuous.continuousAt)) (fun u hu s => (hf _ (hpt u hu s)).2)
    (hfs 0 (left_mem_Icc.2 zero_le_one)) (hfs 1 (right_mem_Icc.2 zero_le_one))
    (by simpa [hφ.zero] using hbs 0) fun _ => hb1 _
  have h2 := circlePairing_congr_right o (F := fun u s => b (φ (u * Real.pi) (J (s, 0))))
    (b := fun s => f (φ Real.pi (J (s, 0)))) (hb.continuous.comp (hφ.contMDiff.continuous.comp
      ((continuous_fst.mul continuous_const).prodMk (hJ.contMDiff.continuous.comp
        (continuous_snd.prodMk continuous_const)))) |>.continuousOn) (fun _ _ _ => hb1 _) (hbs 0)
    (hbs 1) (by simpa using hfs 0 (left_mem_Icc.2 zero_le_one))
    fun s => by simpa using (hf _ (hpt 0 (left_mem_Icc.2 zero_le_one) s)).2
  simp only [one_mul, zero_mul, sub_zero, hφ.zero] at h1 h2
  exact FurtherProofs.PropertyP.exists_isCrossing o
    (by simpa using hfs 1 (right_mem_Icc.2 zero_le_one))
    (fun s => by simpa using (hf _ (hpt 1 (right_mem_Icc.2 zero_le_one) s)).2)
    (by simpa [hφ.zero] using hbs 0) (fun _ => hb1 _) h3 (by rwa [h1, ← h2])

end FurtherProofs.PropertyP

end
