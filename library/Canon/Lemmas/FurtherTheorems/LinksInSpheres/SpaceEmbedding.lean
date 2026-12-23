/-
A 4-manifold diffeomorphic to the product of an interval and the 3-sphere lies in four-space.
-/
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.LocalSurface
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Thickened 3-spheres in four-space

The product of the unit interval and the 3-sphere is the shell of radii from one half to one.

## Main definitions and results

* `FurtherTheorems.LinksInSpheres.shellMap e`: the embedding of a thickened 3-sphere.
* `FurtherTheorems.LinksInSpheres.isSpaceEmbedding_shellMap`: it is an embedding.
-/

open scoped Manifold ContDiff EuclideanSpace
open Set Function Metric

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- An embedding is an immersion as soon as its inverse is smooth on the image. -/
theorem IsSpaceEmbedding.of_inverse {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] {κ : W → E4} {ρ : E4 → W}
    (h : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ κ) (h' : ContMDiffOn (𝓡 4) (𝓡∂ 4) ∞ ρ (range κ))
    (hl : LeftInverse ρ κ) : IsSpaceEmbedding κ ρ := by
  refine ⟨h, fun w => ?_, h', hl⟩
  have h1 := ((h w).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt (s := univ)
  have h2 := ((h' (κ w) (mem_range_self w)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h3 := hasMFDerivWithinAt_univ.1 (h2.comp w h1 fun y _ => mem_range_self y)
  have h4 := hasMFDerivAt_unique (h3.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => (hl y).symm)) (hasMFDerivAt_id w)
  exact (LeftInverse.injective (g := mfderivWithin (𝓡 4) (𝓡∂ 4) ρ (range κ) (κ w))
    fun v => DFunLike.congr_fun h4 v)

/-- The direction of a vector of `ℝ⁴` other than zero. -/
def direction (v : E4) : sphere (0 : E4) 1 :=
  if h : v = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩ else
    ⟨‖v‖⁻¹ • v, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

/-- The direction as a vector. -/
theorem coe_direction {v : E4} (h : v ≠ 0) : (direction v : E4) = ‖v‖⁻¹ • v := by
  rw [direction, dif_neg h]

/-- The direction of a positive multiple of a point of the sphere. -/
theorem direction_smul {r : ℝ} (hr : 0 < r) (x : sphere (0 : E4) 1) :
    direction (r • (x : E4)) = x := by
  have hx : ‖(x : E4)‖ = 1 := norm_eq_of_mem_sphere x
  have h : r • (x : E4) ≠ 0 :=
    smul_ne_zero hr.ne' (norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero))
  refine Subtype.ext ?_
  rw [coe_direction h, norm_smul, hx, mul_one, Real.norm_of_nonneg hr.le, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

/-- The direction is smooth away from zero. -/
theorem contMDiffAt_direction {v : E4} (h : v ≠ 0) : ContMDiffAt (𝓡 4) (𝓡 3) ∞ direction v := by
  let U : TopologicalSpace.Opens E4 := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hs : ContMDiff (𝓡 4) (𝓡 4) ∞ fun u : U => (direction u : E4) := fun u => by
    have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (fun u : E4 => ‖u‖⁻¹ • u) u :=
      (((contDiffAt_norm ℝ u.2).inv (norm_ne_zero_iff.2 u.2)).smul contDiffAt_id).contMDiffAt
    refine (contMDiffAt_subtype_iff.2 h1).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun u => coe_direction u.2
  exact contMDiffAt_subtype_iff (U := U) (f := direction) (x := ⟨v, h⟩) |>.1
    ((hs.codRestrict_sphere (n := 3) fun u => (direction u).2) ⟨v, h⟩)

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  (e : W ≃ₘ^∞⟮𝓡∂ 4, (𝓡∂ 1).prod (𝓡 3)⟯ (Icc (0 : ℝ) 1 × sphere (0 : E4) 1))

/-- A thickened 3-sphere as the shell of radii from one half to one. -/
def shellMap (w : W) : E4 := ((1 + ((e w).1 : ℝ)) / 2) • ((e w).2 : E4)

/-- The inverse of the embedding in the shell. -/
def shellInverse (v : E4) : W := e.symm (projIcc 0 1 zero_le_one (2 * ‖v‖ - 1), direction v)

/-- The radius of a point of the shell. -/
theorem norm_shellMap (w : W) : ‖shellMap e w‖ = (1 + ((e w).1 : ℝ)) / 2 := by
  rw [shellMap, norm_smul, norm_eq_of_mem_sphere (e w).2, mul_one,
    Real.norm_of_nonneg (by linarith [(e w).1.2.1])]

/-- A thickened 3-sphere is embedded in four-space as a shell. -/
theorem isSpaceEmbedding_shellMap : IsSpaceEmbedding (shellMap e) (shellInverse e) := by
  have hpos : ∀ w, 0 < (1 + ((e w).1 : ℝ)) / 2 := fun w => by linarith [(e w).1.2.1]
  refine .of_inverse ?_ ?_ fun w => ?_
  · have h1 : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ fun w => (1 + ((e w).1 : ℝ)) / 2 :=
      (((contDiff_const.add contDiff_id).div_const 2).contMDiff).comp
        (contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp e.contMDiff))
    exact h1.smul ((contMDiff_coe_sphere (n := 3)).comp (contMDiff_snd.comp e.contMDiff))
  · refine e.symm.contMDiff.comp_contMDiffOn (ContMDiffOn.prodMk ?_ ?_)
    · refine contMDiffOn_projIcc.comp (t := Icc 0 1) (f := fun v : E4 => 2 * ‖v‖ - 1) ?_ ?_
      · rintro _ ⟨w, rfl⟩
        have h0 : shellMap e w ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_shellMap]; exact (hpos w).ne')
        exact (((contDiffAt_const.mul (contDiffAt_norm ℝ h0)).sub
          contDiffAt_const).contMDiffAt).contMDiffWithinAt
      · rintro _ ⟨w, rfl⟩
        rw [mem_preimage, norm_shellMap]
        exact ⟨by linarith [(e w).1.2.1], by linarith [(e w).1.2.2]⟩
    · rintro _ ⟨w, rfl⟩
      exact (contMDiffAt_direction (norm_ne_zero_iff.1
        (by rw [norm_shellMap]; exact (hpos w).ne'))).contMDiffWithinAt
  · rw [shellInverse, norm_shellMap, show 2 * ((1 + ((e w).1 : ℝ)) / 2) - 1 = (e w).1 by ring,
      projIcc_val, shellMap, direction_smul (hpos w), Prod.mk.eta, e.symm_apply_apply]

end FurtherTheorems.LinksInSpheres

end
