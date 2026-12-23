/-
Maps of four-space made from families of diffeomorphisms of the three-sphere.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.SpaceModel
import Canon.Lemmas.Lasagna.GlTwo.SphereTheory
import Canon.Lemmas.Manifold.SphereCone

/-!
# Radial families

A family `g` of diffeomorphisms of the sphere over the radii gives the bijection
`z ↦ ‖z‖ • g ‖z‖ (z / ‖z‖)` of four-space, a diffeomorphism off the origin.

## Main definitions and results

* `Lasagna.GlTwo.sphereWise g`: the map, with `norm_sphereWise`, `sphereWise_smul`,
  `sphereWise_symm_apply`;
* `Lasagna.GlTwo.contDiffAt_sphereWise`, `Lasagna.GlTwo.bijective_fderiv_sphereWise`.
-/

open Set Filter Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The map that is `g r` on the sphere of radius `r`. -/
def sphereWise (g : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (z : E4) : E4 :=
  ‖z‖ • (g ‖z‖ (Manifold.SphereCone.radial Pole.pole z) : E4)

variable (g : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)

@[simp] theorem sphereWise_zero : sphereWise g 0 = 0 := by simp [sphereWise]

@[simp] theorem norm_sphereWise (z : E4) : ‖sphereWise g z‖ = ‖z‖ := by
  simp [sphereWise, norm_smul]

/-- On the sphere of radius `r` the map is `g r`. -/
theorem sphereWise_smul {r : ℝ} (hr : 0 < r) (ξ : S3) :
    sphereWise g (r • (ξ : E4)) = r • (g r ξ : E4) := by
  rw [sphereWise, Manifold.SphereCone.radial_smul Pole.pole hr, norm_smul,
    Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere, mul_one]

/-- Where the stage is the identity the map moves nothing. -/
theorem sphereWise_of_eq_id {z : E4} (h : ∀ ξ, g ‖z‖ ξ = ξ) : sphereWise g z = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [sphereWise, h, Manifold.SphereCone.norm_smul_radial Pole.pole hz]

/-- The inverse family gives the inverse map. -/
theorem sphereWise_symm_apply (z : E4) :
    sphereWise (fun r => (g r).symm) (sphereWise g z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
    conv_lhs => rw [← Manifold.SphereCone.norm_smul_radial Pole.pole hz, sphereWise_smul g hr,
      sphereWise_smul _ hr, Diffeomorph.symm_apply_apply,
      Manifold.SphereCone.norm_smul_radial Pole.pole hz]

theorem sphereWise_apply_symm (z : E4) :
    sphereWise g (sphereWise (fun r => (g r).symm) z) = z := by
  have h := sphereWise_symm_apply (fun r => (g r).symm) z
  have e : (fun r => (g r).symm.symm) = g := funext fun r => Diffeomorph.ext fun x => rfl
  rwa [e] at h

theorem bijective_sphereWise : Bijective (sphereWise g) :=
  bijective_iff_has_inverse.2 ⟨_, sphereWise_symm_apply g, sphereWise_apply_symm g⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A smooth family gives maps smooth in the parameter and the point off the origin. -/
theorem contDiffAt_sphereWise {G : P → ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hG : ContMDiff (𝓘(ℝ, P × ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : (P × ℝ) × S3 => G q.1.1 q.1.2 q.2)
    {p : P} {z : E4} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : P × E4 => sphereWise (G q.1) q.2) (p, z) := by
  have hn : ContDiffAt ℝ ∞ (fun q : P × E4 => ‖q.2‖) (p, z) :=
    (contDiffAt_norm ℝ hz).comp (p, z) contDiffAt_snd
  have h1 : ContMDiffAt 𝓘(ℝ, P × E4) 𝓘(ℝ, P × ℝ) ∞ (fun q : P × E4 => (q.1, ‖q.2‖)) (p, z) :=
    (contDiffAt_fst.prodMk hn).contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, E4) (𝓡 3) ∞ (Manifold.SphereCone.radial Pole.pole) z :=
    (Manifold.SphereCone.contMDiffOn_radial Pole.pole).contMDiffAt (isOpen_ne.mem_nhds hz)
  have h3 : ContMDiffAt 𝓘(ℝ, P × E4) 𝓘(ℝ, E4) ∞ (fun q : P × E4 => q.2) (p, z) :=
    contDiffAt_snd.contMDiffAt
  have h4 : ContMDiffAt 𝓘(ℝ, P × E4) 𝓘(ℝ, E4) ∞
      (fun q : P × E4 => (G q.1 ‖q.2‖ (Manifold.SphereCone.radial Pole.pole q.2) : E4)) (p, z) :=
    (((contMDiff_coe_sphere (n := 3)).comp hG).contMDiffAt.comp (p, z)
      (h1.prodMk (h2.comp (p, z) h3)) :)
  exact hn.smul h4.contDiffAt

/-- Off the origin the map is a local diffeomorphism. -/
theorem bijective_fderiv_sphereWise
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => g q.1 q.2)
    (hg' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => (g q.1).symm q.2)
    {z : E4} (hz : z ≠ 0) : Bijective (fderiv ℝ (sphereWise g) z) := by
  have hsm : ∀ f : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × S3 => f q.1 q.2) →
      ∀ w : E4, w ≠ 0 → DifferentiableAt ℝ (sphereWise f) w := fun f hf w hw => by
    have hsnd : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun q : (ℝ × ℝ) × S3 => (q.1.2, q.2) :=
      (contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    have h := contDiffAt_sphereWise (P := ℝ) (G := fun _ => f)
      ((hf.comp hsnd).congr fun _ => rfl) (p := 0) hw
    exact ((h.comp w ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffAt
      ).differentiableAt (by simp) :)
  have h0 : sphereWise g z ≠ 0 := fun e => hz (norm_eq_zero.1 (by rw [← norm_sphereWise g z, e,
    norm_zero]))
  have hd := hsm g hg z hz
  have hd' := hsm (fun r => (g r).symm) hg' _ h0
  have hinj : Injective (fderiv ℝ (sphereWise g) z) := by
    refine LeftInverse.injective (g := fderiv ℝ (sphereWise fun r => (g r).symm) (sphereWise g z))
      fun v => ?_
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp z hd' hd,
      show sphereWise (fun r => (g r).symm) ∘ sphereWise g = id from
        funext (sphereWise_symm_apply g), fderiv_id]
    rfl
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (sphereWise g) z : E4 →ₗ[ℝ] E4))).1 hinj⟩

end Lasagna.GlTwo

end
