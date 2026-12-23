/-
A path of diffeomorphisms of the three-sphere, spread over a collar.
-/
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.SphereCone
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Twists in a collar of the three-sphere

A smooth path of diffeomorphisms of the unit sphere of `ℝ⁴` that begins at the identity gives a
diffeomorphism of `ℝ⁴` that keeps every sphere about the origin, is the end of the path on the unit
sphere and the identity outside a collar of it.

## Main definitions and results

* `FurtherProofs.HaydenSundberg.radialTwist`: the map.
* `FurtherProofs.HaydenSundberg.exists_collarTwist`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Manifold.SphereCone

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Its unit sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

/-- The sphere of radius `r` moved by the member of a family that belongs to the time `τ r`. -/
def radialTwist (v : S3) (τ : ℝ → ℝ) (k : ℝ → S3 → S3) (x : E4) : E4 :=
  ‖x‖ • (k (τ ‖x‖) (radial v x) : E4)

variable (v : S3) (τ : ℝ → ℝ) (k k' : ℝ → S3 → S3)

theorem radialTwist_smul {r : ℝ} (hr : 0 < r) (p : S3) :
    radialTwist v τ k (r • (p : E4)) = r • (k (τ r) p : E4) := by
  have hn : ‖r • (p : E4)‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le]
  rw [radialTwist, hn, radial_smul v hr]

theorem radialTwist_of_eq_zero (h0 : ∀ p, k 0 p = p) {x : E4} (hx : τ ‖x‖ = 0) :
    radialTwist v τ k x = x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp [radialTwist]
  · rw [radialTwist, hx, h0, norm_smul_radial v h]

theorem radialTwist_radialTwist (h : ∀ s p, k' s (k s p) = p) (x : E4) :
    radialTwist v τ k' (radialTwist v τ k x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialTwist]
  · show radialTwist v τ k' (‖x‖ • (k (τ ‖x‖) (radial v x) : E4)) = x
    rw [radialTwist_smul v τ k' (norm_pos_iff.2 hx), h, norm_smul_radial v hx]

theorem contDiff_radialTwist
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 => k p.1 p.2)
    (h0 : ∀ p, k 0 p = p) (hτ : ContDiff ℝ ∞ τ) {a : ℝ} (ha : 0 < a) (hτa : ∀ r ≤ a, τ r = 0) :
    ContDiff ℝ ∞ (radialTwist v τ k) := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases lt_or_ge ‖x‖ a with hx | hx
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact radialTwist_of_eq_zero v τ k h0 (hτa _ hy.le)
  · have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (ha.trans_le hx).ne'
    have h1 : ContDiffOn ℝ ∞ (fun x : E4 => ‖x‖) {x | x ≠ 0} :=
      fun x hx => (contDiffAt_norm ℝ hx).contDiffWithinAt
    have h3 : ContMDiffOn (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun x : E4 => (τ ‖x‖, radial v x)) {x | x ≠ 0} :=
      (hτ.comp_contDiffOn h1).contMDiffOn.prodMk (contMDiffOn_radial v)
    have h5 : ContDiffOn ℝ ∞ (fun x : E4 => (k (τ ‖x‖) (radial v x) : E4)) {x | x ≠ 0} :=
      contMDiffOn_iff_contDiffOn.1 ((contMDiff_coe_sphere (m := ∞)).comp_contMDiffOn
        (hk.comp_contMDiffOn h3))
    exact (h1.smul h5).contDiffAt (isOpen_ne.mem_nhds hx0)

/-- **A path of diffeomorphisms of the sphere spread over a collar.** -/
theorem exists_collarTwist {k : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 => k p.1 p.2)
    (h0 : ∀ p, k 0 p = p) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ Θ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4, (∀ x, ε ≤ |‖x‖ - 1| → Θ x = x) ∧ (∀ p : S3, Θ p = k 1 p) ∧
      ∀ r : ℝ, 0 < r → ∀ p : S3, ∃ s, Θ (r • (p : E4)) = r • (k s p : E4) ∧
        Θ.symm (r • (p : E4)) = r • ((k s).symm p : E4) := by
  let β : ContDiffBump (1 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  let v : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hβ0 : ∀ r, ε ≤ |r - 1| → β r = 0 := fun r hr => β.zero_of_le_dist (by rwa [Real.dist_eq])
  have hβa : ∀ r ≤ 1 - ε, β r = 0 := fun r hr => hβ0 r (by
    rw [abs_of_nonpos (by linarith)]
    linarith)
  have h0' : ∀ p, (k 0).symm p = p := fun p => by
    conv_lhs => rw [← h0 p]
    exact (k 0).symm_apply_apply p
  have hk' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 => (k p.1).symm p.2 :=
    fun p => Manifold.contMDiffAt_symm_family hk BoundarylessManifold.isInteriorPoint
  let Θ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 :=
    { toFun := radialTwist v β fun s => k s
      invFun := radialTwist v β fun s => (k s).symm
      left_inv := radialTwist_radialTwist v β _ _ fun s p => (k s).symm_apply_apply p
      right_inv := radialTwist_radialTwist v β _ _ fun s p => (k s).apply_symm_apply p
      contMDiff_toFun := (contDiff_radialTwist v β (fun s => k s) hk h0 β.contDiff
        (sub_pos.2 hε1) hβa).contMDiff
      contMDiff_invFun := (contDiff_radialTwist v β (fun s => (k s).symm) hk' h0' β.contDiff
        (sub_pos.2 hε1) hβa).contMDiff }
  have hΘ : ∀ x, Θ x = radialTwist v β (fun s => k s) x := fun _ => rfl
  have hΘ' : ∀ x, Θ.symm x = radialTwist v β (fun s => (k s).symm) x := fun _ => rfl
  refine ⟨Θ, fun x hx => ?_, fun p => ?_, fun r hr p => ⟨β r, ?_, ?_⟩⟩
  · rw [hΘ]
    exact radialTwist_of_eq_zero v β (fun s => k s) h0 (hβ0 _ hx)
  · have h := radialTwist_smul v β (fun s => k s) one_pos p
    rw [one_smul, one_smul, β.one_of_mem_closedBall (mem_closedBall_self (by positivity))] at h
    rw [hΘ, h]
  · rw [hΘ, radialTwist_smul v β (fun s => k s) hr]
  · rw [hΘ', radialTwist_smul v β (fun s => (k s).symm) hr]

end FurtherProofs.HaydenSundberg

end
