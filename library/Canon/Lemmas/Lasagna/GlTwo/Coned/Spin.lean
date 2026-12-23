/-
Twists spun into balls of four-space round a point.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Straighten
import Canon.Lemmas.Lasagna.GlTwo.Twist.Basic
import Canon.Lemmas.Lasagna.GlTwo.Twist.Radial

/-!
# Spun twists

Over a radius `ρ`, a twist gives a family of bijections of `ℝ⁴` that keep the norm, undo the last
stage of the twist on the directions up to half the radius and are the identity from three quarters
of it on.

## Main definitions and results

* `Lasagna.GlTwo.spin T ρ`: the maps, with `norm_spin`, `spin_of_le`, `spin_of_ge`;
* `Lasagna.GlTwo.contDiffAt_spin`, `Lasagna.GlTwo.bijective_fderiv_spin`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (T : Twist P) (ρ : P → ℝ)

/-- The time of the twist at a radius. -/
def spinTime (q : P × ℝ) : ℝ := 1 - Real.smoothTransition (4 * q.2 / ρ q.1 - 2)

/-- The stages at the radii. -/
def spinStage (p : P) (r : ℝ) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := (T.toDiffeo p (spinTime ρ (p, r))).symm

/-- The spun twist. -/
def spin (x : P × E4) : E4 := sphereWise (spinStage T ρ x.1) x.2

@[simp] theorem norm_spin (x : P × E4) : ‖spin T ρ x‖ = ‖x.2‖ := norm_sphereWise _ _

theorem spin_ne_zero {x : P × E4} (hx : x.2 ≠ 0) : spin T ρ x ≠ 0 :=
  norm_ne_zero_iff.1 (by rwa [norm_spin, norm_ne_zero_iff])

variable {T ρ} {p : P}

/-- Up to half the radius it is the last stage, undone. -/
theorem spin_of_le (hρ : 0 < ρ p) {r : ℝ} (hr : 0 < r) (h : 2 * r ≤ ρ p) (ξ : S3) :
    spin T ρ (p, r • (ξ : E4)) = r • ((T.toDiffeo p 1).symm ξ : E4) := by
  have e : spinTime ρ (p, r) = 1 := by
    rw [spinTime, Real.smoothTransition.zero_of_nonpos, sub_zero]
    rw [sub_nonpos, div_le_iff₀ hρ]
    linarith
  show sphereWise (spinStage T ρ p) (r • (ξ : E4)) = _
  rw [sphereWise_smul _ hr, spinStage, e]

/-- From three quarters of the radius on it is the identity. -/
theorem spin_of_ge (hρ : 0 < ρ p) {v : E4} (h : 3 * ρ p ≤ 4 * ‖v‖) : spin T ρ (p, v) = v := by
  refine sphereWise_of_eq_id _ fun ξ => ?_
  have e : spinTime ρ (p, ‖v‖) = 0 := by
    rw [spinTime, Real.smoothTransition.one_of_one_le, sub_self]
    rw [le_sub_iff_add_le, le_div_iff₀ hρ]
    linarith
  show (T.toDiffeo p (spinTime ρ (p, ‖v‖))).symm ξ = ξ
  rw [e]
  conv_lhs => rw [← T.toDiffeo_of_nonpos p (le_refl (0 : ℝ)) ξ]
  exact Diffeomorph.symm_apply_apply _ _

theorem contDiff_spinTime (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ p, 0 < ρ p) :
    ContDiff ℝ ∞ (spinTime ρ) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_snd).div (hρ.comp contDiff_fst) fun q => (hpos q.1).ne').sub
      contDiff_const))

theorem contMDiff_spinStage (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ p, 0 < ρ p) :
    ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : (P × ℝ) × S3 => spinStage T ρ q.1.1 q.1.2 q.2 := by
  have h : ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 3)) 𝓘(ℝ, P × ℝ) ∞
      fun q : (P × ℝ) × S3 => (q.1.1, spinTime ρ q.1) :=
    ((contDiff_fst.prodMk (contDiff_spinTime hρ hpos)).contMDiff).comp contMDiff_fst
  exact (T.contMDiff_toDiffeo_symm.comp (h.prodMk contMDiff_snd)).congr fun _ => rfl

theorem contMDiff_spinStage_symm (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ p, 0 < ρ p) :
    ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : (P × ℝ) × S3 => (spinStage T ρ q.1.1 q.1.2).symm q.2 := by
  have h : ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 3)) 𝓘(ℝ, P × ℝ) ∞
      fun q : (P × ℝ) × S3 => (q.1.1, spinTime ρ q.1) :=
    ((contDiff_fst.prodMk (contDiff_spinTime hρ hpos)).contMDiff).comp contMDiff_fst
  exact (T.contMDiff_toDiffeo.comp (h.prodMk contMDiff_snd)).congr fun _ => rfl

theorem contDiffAt_spin (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ p, 0 < ρ p) {v : E4} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (spin T ρ) (p, v) :=
  contDiffAt_sphereWise (contMDiff_spinStage hρ hpos) hv

theorem bijective_fderiv_spin (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ p, 0 < ρ p) {v : E4} (hv : v ≠ 0) :
    Bijective (fderiv ℝ (fun x => spin T ρ (p, x)) v) := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, P × ℝ).prod (𝓡 3)) ∞
      fun q : ℝ × S3 => ((p, q.1), q.2) :=
    (contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd
  exact bijective_fderiv_sphereWise (spinStage T ρ p)
    (((contMDiff_spinStage hρ hpos).comp hs).congr fun _ => rfl)
    (((contMDiff_spinStage_symm hρ hpos).comp hs).congr fun _ => rfl) hv

end Lasagna.GlTwo

end
