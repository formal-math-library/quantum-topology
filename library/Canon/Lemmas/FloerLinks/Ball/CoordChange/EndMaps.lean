/-
A map of the shell on its two spheres, and the charts it carries.
-/
import Canon.FoamCategories.Ball.Coordinates
import Canon.Lemmas.FloerLinks.Ball.CoordChange.PolarChart
import Canon.Lemmas.FloerLinks.Ball.CoordChange.ShellMap
import Canon.Lemmas.FloerLinks.BallCoordinates.BottomBoundary
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# The two spheres of a map of the shell

Read on the unit sphere by the direction, a map of the shell gives at each of its two spheres a
positive bijection of `S³`, which carries sphere charts to sphere charts.

## Main definitions and results

* `FloerLinks.Ball.endMap D t`: the map of directions at the height `t`.
* `FloerLinks.Ball.IsShellMap.contMDiff_endMap`, `.bijective_endMap`, `.preserves_endMap`.
* `FloerLinks.Ball.IsShellMap.isSphereChart_endMap`: the charts carried.
-/

open FoamCat Set Function Metric Filter Module Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

/-- The sphere has dimension three. -/
local instance fact_finrank_four' : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The direction to which a map sends the point of a direction at the height `t`. -/
def endMap (D : E₄ → E₄) (t : ℝ) (p : S₃) : S₃ := LinkedBall.radialDir (D (shellAt p t))

/-- The point of a direction moves smoothly with it. -/
theorem contMDiff_shellAt (t : ℝ) : ContMDiff (𝓡 3) (𝓡 4) ∞ fun p : S₃ => shellAt p t :=
  (((1 / 2 + 1 / 2 * t) • ContinuousLinearMap.id ℝ E₄).contDiff.contMDiff).comp
    contMDiff_coe_sphere

variable {D : E₄ → E₄} (hD : IsShellMap D) {t : ℝ}
include hD

/-- The map of directions is smooth. -/
theorem IsShellMap.contMDiff_endMap (ht : t ∈ Icc (0 : ℝ) 1) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (endMap D t) := by
  obtain ⟨W, -, hsW, hDW⟩ := hD.exists_contDiffOn
  exact LinkedBall.contMDiffOn_radialDir.comp_contMDiff
    (hDW.contMDiffOn.comp_contMDiff (contMDiff_shellAt t) fun p =>
      hsW (shellAt_mem_roundShell p ht))
    fun p => ne_zero_of_mem_roundShell (hD.bijOn.mapsTo (shellAt_mem_roundShell p ht))

/-- At a sphere the map keeps the height. -/
theorem IsShellMap.norm_apply_end (ht : t = 0 ∨ t = 1) (p : S₃) :
    ‖D (shellAt p t)‖ = 1 / 2 + 1 / 2 * t := by
  have h := norm_shellAt p (show -1 ≤ t by rcases ht with rfl | rfl <;> norm_num)
  have hmem := shellAt_mem_roundShell p
    (show t ∈ Icc (0 : ℝ) 1 by rcases ht with rfl | rfl <;> norm_num)
  rcases ht with rfl | rfl
  · rw [(hD.norm_eq_half_iff _ hmem).2 (by rw [h]; norm_num)]
    norm_num
  · rw [(hD.norm_eq_one_iff _ hmem).2 (by rw [h]; norm_num)]
    norm_num

/-- The point of a direction goes to the point of its image. -/
theorem IsShellMap.apply_shellAt (ht : t = 0 ∨ t = 1) (p : S₃) :
    D (shellAt p t) = shellAt (endMap D t p) t := by
  have hmem := hD.bijOn.mapsTo (shellAt_mem_roundShell p
    (show t ∈ Icc (0 : ℝ) 1 by rcases ht with rfl | rfl <;> norm_num))
  have hlev : shellLevel (D (shellAt p t)) = t := by
    rw [shellLevel, hD.norm_apply_end ht]
    ring
  conv_lhs => rw [← shellAt_radialDir (ne_zero_of_mem_roundShell hmem), hlev]
  rfl

/-- The map of directions is bijective. -/
theorem IsShellMap.bijective_endMap (ht : t = 0 ∨ t = 1) : Bijective (endMap D t) := by
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
  refine ⟨fun p p' e => ?_, fun p => ?_⟩
  · have h : D (shellAt p t) = D (shellAt p' t) := by
      rw [hD.apply_shellAt ht, hD.apply_shellAt ht, e]
    have := hD.bijOn.injOn (shellAt_mem_roundShell p htI) (shellAt_mem_roundShell p' htI) h
    rw [← radialDir_shellAt p (show -1 < t by linarith [htI.1]), this,
      radialDir_shellAt p' (by linarith [htI.1])]
  · obtain ⟨y, hy, hye⟩ := hD.bijOn.surjOn (shellAt_mem_roundShell p htI)
    have hy' : shellLevel y = t := by
      have hn := norm_shellAt p (show -1 ≤ t by linarith [htI.1])
      rw [← hye] at hn
      rcases ht with rfl | rfl
      · rw [shellLevel, (hD.norm_eq_half_iff y hy).1 (by rw [hn]; norm_num)]
        norm_num
      · rw [shellLevel, (hD.norm_eq_one_iff y hy).1 (by rw [hn]; norm_num)]
        norm_num
    refine ⟨LinkedBall.radialDir y, ?_⟩
    have e : shellAt (LinkedBall.radialDir y) t = y := by
      rw [← hy', shellAt_radialDir (ne_zero_of_mem_roundShell hy)]
    rw [endMap, e, hye, radialDir_shellAt p (by linarith [htI.1])]

/-- The map of directions keeps the orientation of the sphere. -/
theorem IsShellMap.preserves_endMap (ht : t = 0 ∨ t = 1) :
    (sphereOrientation 3).Preserves (sphereOrientation 3) (endMap D t) := by
  intro p
  obtain ⟨W, hW, hsW, hDW⟩ := hD.exists_contDiffOn
  have hbij : ∀ x ∈ roundShell, Bijective (fderiv ℝ D x) := fun x hx =>
    (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ (hD.det_pos x hx).ne').bijective
  have hcomp : IsCompact roundShell := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E₄) 1) ?_
      fun x hx => mem_closedBall_zero_iff.2 hx.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  obtain ⟨K, hK, -, hKe, hKs, -, hKd⟩ := LinkedBall.exists_openPartialHomeomorph_of_compact
    hcomp hW hsW hDW hD.bijOn.injOn hbij
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
  set a : ℝ := 1 / 2 + 1 / 2 * t
  have hpt : ∀ z : S₃, shellAt z t = a • (z : E₄) := fun _ => rfl
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, a = 1 ∧ σ = -1 ∨ a = 1 / 2 ∧ σ = 1 := by
    rcases ht with rfl | rfl
    · exact ⟨1, Or.inr ⟨by norm_num [a], rfl⟩⟩
    · exact ⟨-1, Or.inl ⟨by norm_num [a], rfl⟩⟩
  obtain ⟨hg, hrad⟩ := inner_fderiv_pos_scaled hσ hK hKs (hKe.symm ▸ hKd)
    (by rw [hKe]; exact hD.bijOn.image_eq)
    (fun y hy => by rw [hKe]; exact hD.norm_apply_end ht ⟨y, hy⟩) (norm_eq_of_mem_sphere p)
  rw [hKe] at hg hrad
  have ha : a ≠ 0 := by simp only [a]; linarith [htI.1]
  have hk : ∀ z : S₃, a⁻¹ • D (a • (z : E₄)) = (endMap D t z : E₄) := fun z => by
    rw [← hpt, hD.apply_shellAt ht, hpt, smul_smul, inv_mul_cancel₀ ha, one_smul]
  have hmem : a • (p : E₄) ∈ roundShell := shellAt_mem_roundShell p htI
  refine (preservesAt_sphere_iff_det_pos (g := fun y => a⁻¹ • D (a • y)) hk
    ((hD.contMDiff_endMap htI).mdifferentiable (by simp) p) hg.differentiableAt ?_ ?_).2 ?_
  · rw [hg.fderiv]
    exact hbij _ hmem
  · rwa [hg.fderiv]
  · rw [hg.fderiv]
    exact hD.det_pos _ hmem

/-- A map of the shell carries a chart of the sphere less a point to one at either sphere. -/
theorem IsShellMap.isSphereChart_endMap (ht : t = 0 ∨ t = 1) {q : S₃}
    {τ : EuclideanSpace ℝ (Fin 3) → S₃} (hτ : IsSphereChart q τ) :
    IsSphereChart (endMap D t q) (endMap D t ∘ τ) := by
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
  refine ⟨(hD.contMDiff_endMap htI).comp hτ.1, (hD.bijective_endMap ht).injective.comp hτ.2.1,
    ?_, fun x => ?_⟩
  · rw [range_comp, hτ.2.2.1, image_compl_eq (hD.bijective_endMap ht), image_singleton]
  · exact (hD.preserves_endMap ht (τ x)).comp (hτ.2.2.2 x)
      ((hD.contMDiff_endMap htI).mdifferentiable (by simp) _) (hτ.1.mdifferentiable (by simp) x)

end FloerLinks.Ball

end
