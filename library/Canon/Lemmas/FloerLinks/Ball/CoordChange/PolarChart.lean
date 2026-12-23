/-
Polar coordinates of four-space in a chart of the sphere less a point.
-/
import Canon.FoamCategories.Ball.Coordinates
import Canon.Lemmas.FloerLinks.Ball.CollarCoordinates
import Canon.Lemmas.FloerLinks.BallCoordinates.ShellExtension
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph

/-!
# Polar coordinates in a chart of the sphere

A chart of `S³` less a point gives coordinates, a level and a point of `ℝ³`, of `ℝ⁴` less the ray
through that point: the levels `0` and `1` are the two spheres of the round shell.

## Main definitions and results

* `FloerLinks.Ball.shellAt p t`: the point of direction `p` at the level `t`.
* `FloerLinks.Ball.polarPoint τ`, `FloerLinks.Ball.polarChart τ`: the two changes.
* `FloerLinks.Ball.polarDomain q`: where the second is defined.
* `FloerLinks.Ball.contDiffOn_polarChart`, `FloerLinks.Ball.polarPoint_polarChart`,
  `FloerLinks.Ball.polarChart_polarPoint`: they are mutually inverse and smooth.
* `FloerLinks.Ball.bijective_fderiv_polarPoint`,
  `FloerLinks.Ball.bijective_fderiv_polarChart`: their differentials are bijective.
-/

open FoamCat Set Function Metric Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- Euclidean three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

/-- The sphere has dimension three. -/
local instance fact_finrank_four : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The point of direction `p` at the level `t` of the shell. -/
def shellAt (p : S₃) (t : ℝ) : E₄ := (1 / 2 + 1 / 2 * t) • (p : E₄)

/-- The level of a point: `0` on the inner sphere, `1` on the outer one. -/
def shellLevel (y : E₄) : ℝ := 2 * ‖y‖ - 1

/-- The point with the level and, in the chart `τ` of the sphere, the direction given. -/
def polarPoint (τ : E₃ → S₃) (p : ℝ × E₃) : E₄ := shellAt (τ p.2) p.1

/-- The level and, in the chart `τ` of the sphere, the direction of a point. -/
def polarChart (τ : E₃ → S₃) (y : E₄) : ℝ × E₃ :=
  (shellLevel y, invFun τ (LinkedBall.radialDir y))

/-- The points off the origin whose direction is not `q`. -/
def polarDomain (q : S₃) : Set E₄ := {y | y ≠ 0 ∧ LinkedBall.radialDir y ≠ q}

/-- The radius at a level above `-1` is positive, so the point has that radius. -/
theorem norm_shellAt (p : S₃) {t : ℝ} (ht : -1 ≤ t) : ‖shellAt p t‖ = 1 / 2 + 1 / 2 * t := by
  rw [shellAt, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith)]

/-- Above the level `-1` the points are not the origin. -/
theorem shellAt_ne_zero (p : S₃) {t : ℝ} (ht : -1 < t) : shellAt p t ≠ 0 := fun h => by
  have := norm_shellAt p ht.le
  rw [h, norm_zero] at this
  linarith

/-- The direction of the point of a direction. -/
theorem radialDir_shellAt (p : S₃) {t : ℝ} (ht : -1 < t) :
    LinkedBall.radialDir (shellAt p t) = p :=
  LinkedBall.radialDir_smul p (by linarith)

/-- The level of the point of a level. -/
theorem shellLevel_shellAt (p : S₃) {t : ℝ} (ht : -1 ≤ t) : shellLevel (shellAt p t) = t := by
  rw [shellLevel, norm_shellAt p ht]
  ring

/-- The point is recovered from its direction and level. -/
theorem shellAt_radialDir {y : E₄} (hy : y ≠ 0) :
    shellAt (LinkedBall.radialDir y) (shellLevel y) = y := by
  rw [shellAt, LinkedBall.coe_radialDir hy, smul_smul, shellLevel,
    show (1 / 2 + 1 / 2 * (2 * ‖y‖ - 1)) * ‖y‖⁻¹ = 1 by
      field_simp [norm_ne_zero_iff.2 hy]; ring, one_smul]

/-- The levels of the unit interval are the shell. -/
theorem shellAt_mem_roundShell (p : S₃) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    shellAt p t ∈ roundShell := by
  rw [roundShell, mem_ofPred_eq, norm_shellAt p (by linarith [ht.1])]
  constructor <;> linarith [ht.1, ht.2]

/-- The level of a point of the shell is in the unit interval. -/
theorem shellLevel_mem_Icc {y : E₄} (hy : y ∈ roundShell) : shellLevel y ∈ Icc (0 : ℝ) 1 :=
  ⟨by unfold shellLevel; linarith [hy.1], by unfold shellLevel; linarith [hy.2]⟩

/-- A point of the shell is not the origin. -/
theorem ne_zero_of_mem_roundShell {y : E₄} (hy : y ∈ roundShell) : y ≠ 0 := fun h => by
  have := hy.1
  rw [h, norm_zero] at this
  norm_num at this

/-- Polar points depend continuously on direction and level. -/
theorem continuous_shellAt : Continuous fun z : S₃ × ℝ => shellAt z.1 z.2 :=
  (continuous_const.add (continuous_const.mul continuous_snd)).smul
    (continuous_subtype_val.comp continuous_fst)

/-- The domain of the polar chart is open. -/
theorem isOpen_polarDomain (q : S₃) : IsOpen (polarDomain q) :=
  LinkedBall.contMDiffOn_radialDir.continuousOn.isOpen_inter_preimage isOpen_compl_singleton
    (isOpen_compl_singleton (x := q))

variable {q : S₃} {τ : E₃ → S₃} (hτ : IsSphereChart q τ)
include hτ

/-- The chart's image is the sphere less the point. -/
theorem apply_invFun_sphereChart {y : S₃} (hy : y ≠ q) : τ (invFun τ y) = y :=
  invFun_eq (show y ∈ range τ by rw [hτ.2.2.1]; exact hy)

/-- The inverse of a chart of the sphere is smooth off its point. -/
theorem contMDiffOn_invFun_sphereChart : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (invFun τ) {q}ᶜ := by
  intro y hy
  obtain ⟨x, rfl⟩ : y ∈ range τ := by rw [hτ.2.2.1]; exact hy
  have hl := Manifold.Orientation.Preserves.isLocalDiffeomorph hτ.2.2.2 hτ.1 x
  have hev : invFun τ =ᶠ[𝓝 (τ x)] hl.localInverse := by
    filter_upwards [hl.localInverse_eventuallyEq_right] with z hz
    have h := congrArg (invFun τ) (show τ (hl.localInverse z) = z from hz)
    rwa [leftInverse_invFun hτ.2.1, eq_comm] at h
  exact ((hl.localInverse_contMDiffAt).congr_of_eventuallyEq hev).contMDiffWithinAt

omit hτ in
/-- The polar point moves smoothly. -/
theorem contDiff_polarPoint {τ : E₃ → S₃} (hτ : ContMDiff (𝓡 3) (𝓡 3) ∞ τ) :
    ContDiff ℝ ∞ (polarPoint τ) :=
  (contDiff_const.add (contDiff_const.mul contDiff_fst)).smul
    ((contMDiff_coe_sphere.comp hτ).contDiff.comp contDiff_snd)

/-- Polar points lie in the domain of the chart. -/
theorem polarPoint_mem_polarDomain {p : ℝ × E₃} (hp : -1 < p.1) :
    polarPoint τ p ∈ polarDomain q := by
  refine ⟨shellAt_ne_zero _ hp, ?_⟩
  rw [polarPoint, radialDir_shellAt _ hp]
  have h := mem_range_self (f := τ) p.2
  rwa [hτ.2.2.1] at h

/-- The chart undoes the polar point. -/
theorem polarChart_polarPoint {p : ℝ × E₃} (hp : -1 < p.1) :
    polarChart τ (polarPoint τ p) = p := by
  rw [polarChart, polarPoint, shellLevel_shellAt _ hp.le, radialDir_shellAt _ hp,
    leftInverse_invFun hτ.2.1]

/-- The polar point undoes the chart. -/
theorem polarPoint_polarChart {y : E₄} (hy : y ∈ polarDomain q) :
    polarPoint τ (polarChart τ y) = y := by
  rw [polarPoint, polarChart, apply_invFun_sphereChart hτ hy.2, shellAt_radialDir hy.1]

/-- The polar chart is smooth on its domain. -/
theorem contDiffOn_polarChart : ContDiffOn ℝ ∞ (polarChart τ) (polarDomain q) :=
  ((contDiffOn_const.mul fun _ hy => (contDiffAt_norm ℝ hy.1).contDiffWithinAt).sub
    contDiffOn_const).prodMk (contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_invFun_sphereChart hτ).comp
        (LinkedBall.contMDiffOn_radialDir.mono fun _ hy => hy.1) fun _ hy => hy.2))

/-- The polar point has bijective differential above the level `-1`. -/
theorem bijective_fderiv_polarPoint {p : ℝ × E₃} (hp : -1 < p.1) :
    Bijective (fderiv ℝ (polarPoint τ) p) := by
  have hd : DifferentiableAt ℝ (polarPoint τ) p :=
    (contDiff_polarPoint hτ.1).differentiable (by simp) p
  have hc : DifferentiableAt ℝ (polarChart τ) (polarPoint τ p) :=
    ((contDiffOn_polarChart hτ).contDiffAt ((isOpen_polarDomain q).mem_nhds
      (polarPoint_mem_polarDomain hτ hp))).differentiableAt (by simp)
  have hev : polarChart τ ∘ polarPoint τ =ᶠ[𝓝 p] id :=
    eventually_of_mem ((isOpen_Ioi.preimage continuous_fst).mem_nhds hp) fun z hz =>
      polarChart_polarPoint hτ hz
  have hinj : Injective (fderiv ℝ (polarPoint τ) p) := LeftInverse.injective
    (g := fderiv ℝ (polarChart τ) (polarPoint τ p)) fun v => by
      rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp p hc hd, hev.fderiv_eq, fderiv_id]
      rfl
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod])).1 hinj⟩

/-- The polar chart has bijective differential on its domain. -/
theorem bijective_fderiv_polarChart {y : E₄} (hy : y ∈ polarDomain q) :
    Bijective (fderiv ℝ (polarChart τ) y) := by
  have hc : DifferentiableAt ℝ (polarChart τ) y :=
    ((contDiffOn_polarChart hτ).contDiffAt ((isOpen_polarDomain q).mem_nhds hy)).differentiableAt
      (by simp)
  have hd : DifferentiableAt ℝ (polarPoint τ) (polarChart τ y) :=
    (contDiff_polarPoint hτ.1).differentiable (by simp) _
  have hev : polarPoint τ ∘ polarChart τ =ᶠ[𝓝 y] id :=
    eventually_of_mem ((isOpen_polarDomain q).mem_nhds hy) fun z hz =>
      polarPoint_polarChart hτ hz
  have hinj : Injective (fderiv ℝ (polarChart τ) y) := LeftInverse.injective
    (g := fderiv ℝ (polarPoint τ) (polarChart τ y)) fun v => by
      rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp y hd hc, hev.fderiv_eq, fderiv_id]
      rfl
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod])).1 hinj⟩

end FloerLinks.Ball

end
