/-
The circles in the plane of a crossing are parallels in space.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Solid
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Strip

/-!
# The plane of a crossing over a new core

The plane across a new solid torus less its centre is seen in space as the ribbon of parallels of
the component of the surgery link in one normal direction.

## Main results

* `HandleCalculus.exists_circle_coordinates`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree unitPoint)

namespace HandleCalculus

open Cerf

variable {Y : ClosedOrientedManifold 3} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → Y.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier}

/-- The circles about the centre of the plane of a crossing over a new core are parallels. -/
theorem exists_circle_coordinates (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ) {r : ℝ}
    (hr : 0 < r) (a : Fin F.numComponents) (θ₀ ε : ℝ) {c : ℂ} (hc : c ≠ 0) {j : ℂ → ℂ}
    (hj : j = id ∨ j = starRingEnd ℂ) :
    ∃ (e u₀ : ℝ) (ρ : ℝ → ℂ), (e = 1 ∨ e = -1) ∧ ContDiff ℝ ∞ ρ ∧ ρ 0 = 0 ∧
      ∀ s, 0 < s → ∀ t, τ a (u₀ + e * t, ρ s) ∉ F.toLink.image ∧
        ψ (toSphereThree (τ a (u₀ + e * t, ρ s))) =
          stripModel (solidTube r σ a) θ₀ ε c j
            ((s * cos (2 * π * t), s * sin (2 * π * t)), 0) := by
  obtain ⟨e, he, hej⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ∀ (s t : ℝ), j ((s : ℂ) * unitPoint t) = (s : ℂ) * unitPoint (e * t) := by
    rcases hj with rfl | rfl
    · exact ⟨1, .inl rfl, fun s t => by simp⟩
    · refine ⟨-1, .inr rfl, fun s t => ?_⟩
      rw [map_mul, Complex.conj_ofReal, Canon.unitPoint_eq_exp, Canon.unitPoint_eq_exp,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring_nf
  obtain ⟨u₀, hu⟩ := exists_eq_norm_mul_unitPoint c
  set R : ℝ → ℝ := fun s => r * squeezeFactor ((s * ‖c‖) ^ 2) * (s * ‖c‖)
  refine ⟨e, u₀, fun s => R s • unitPoint (θ₀ / (2 * π)), he, ?_, by simp [R], fun s hs t => ?_⟩
  · exact ((contDiff_const.mul (contDiff_squeezeFactor.comp
      ((contDiff_id.mul contDiff_const).pow 2))).mul (contDiff_id.mul contDiff_const)).smul
        contDiff_const
  have hk : 0 < s * ‖c‖ := mul_pos hs (norm_pos_iff.2 hc)
  have hR : 0 < R s := mul_pos (mul_pos hr (squeezeFactor_pos _)) hk
  obtain ⟨h1, h2⟩ := gluing_polar g a (θ₀ / (2 * π)) (u₀ + e * t) hR
  simp only [Complex.real_smul]
  refine ⟨h1, h2.trans ?_⟩
  have hz : (⟨s * cos (2 * π * t), s * sin (2 * π * t)⟩ : ℂ) = (s : ℂ) * unitPoint t := by
    rw [Canon.unitPoint_eq_exp]
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul,
      sub_zero, add_zero]
  have hw : c * j ⟨s * cos (2 * π * t), s * sin (2 * π * t)⟩ =
      ((s * ‖c‖ : ℝ) : ℂ) * unitPoint (u₀ + e * t) := by
    rw [hz, hej, Canon.unitPoint_add]
    conv_lhs => rw [hu]
    push_cast
    ring
  show _ = stripMap (solidTube r σ a) θ₀ ε c j (Detour.planeModel _)
  rw [Detour.planeModel_apply, stripMap, hw, solidTube_apply]
  congr 1
  refine Prod.ext ?_ ?_
  · simp
  · simp only [squeezeMix, norm_mul, Complex.norm_real, Real.norm_eq_abs, Canon.norm_unitPoint,
      mul_one, zero_add, Complex.real_smul, abs_norm, abs_of_pos hs, R]
    push_cast
    ring

end HandleCalculus

end
