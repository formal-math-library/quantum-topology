import Canon.Lemmas.GukovManolescu.TorusPlumbing.Coordinates
import Canon.Lemmas.GukovManolescu.TorusPlumbing.Stage
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The first link of the plumbing of a torus knot

The great circle `O` with three of its meridians, at the radii `3`, `2` and `1/2`: the leaf and
the two circles that carry the rational coefficients.

## Main results

* `Plumbing.TorusModel.baseLink`, `Plumbing.TorusModel.baseTube`: the link and its tube.
* `Plumbing.TorusModel.isMeridianTree_baseLink`: the three circles are meridians of `O`.
-/

open scoped Manifold ContDiff
open Metric Set Knot Manifold3.UnknotSurgery Knot.SphereTube

noncomputable section

namespace Plumbing.TorusModel

open Manifold3 (stdOrientationRealComplex expCoord angleChange)

/-- The orientation of the solid torus. -/
abbrev solidOrientation : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex

/-- A map that parametrises a family of disjoint solid tori in the sphere. -/
structure IsTorusFamily {n : ℕ} (F : Fin n → ℝ × ℂ → S3) : Prop where
  /-- Smoothness. -/
  smooth : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (F i)
  /-- The period. -/
  periodic : ∀ (i : Fin n) (t : ℝ) (w : ℂ), F i (t + 2 * Real.pi, w) = F i (t, w)
  /-- The orientation. -/
  preserves : ∀ i, solidOrientation.Preserves (Manifold.sphereOrientation 3) (F i)
  /-- The tori are disjoint and embedded. -/
  injective : ∀ (i j : Fin n) (s t : ℝ) (w w' : ℂ), F i (s, w) = F j (t, w') →
    i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)

/-- A solid torus of the family is smooth for the product of the line and the plane. -/
theorem IsTorusFamily.contMDiff_prod {n : ℕ} {F : Fin n → ℝ × ℂ → S3} (h : IsTorusFamily F)
    (i : Fin n) : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (F i) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact h.smooth i

/-- A solid torus of the family is an immersion for the product of the line and the plane. -/
theorem IsTorusFamily.mfderiv_injective {n : ℕ} {F : Fin n → ℝ × ℂ → S3} (h : IsTorusFamily F)
    (i : Fin n) (p : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (F i) p) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.preserves i p)).1

/-- The link of the cores of a family of solid tori. -/
def coresLink {n : ℕ} {F : Fin n → ℝ × ℂ → S3} (h : IsTorusFamily F) : Link (𝓡 3) S3 n where
  toFun i t := F i (t, 0)
  contMDiff' i := Tube.contMDiff_comp_curve (h.contMDiff_prod i) contDiff_id contDiff_const
  periodic' i t := h.periodic i t 0
  mfderiv_ne_zero' i t :=
    Tube.mfderiv_comp_ne_zero (h.contMDiff_prod i) (hasDerivAt_id t) (hasDerivAt_const t (0 : ℂ))
      (Or.inl one_ne_zero) (h.mfderiv_injective i _)
  injective' i j s t e := ⟨(h.injective i j s t 0 0 e).1, (h.injective i j s t 0 0 e).2.2⟩

/-- A family of solid tori with the components of a link as cores is a tube of it. -/
def tubeOfFamily {n : ℕ} {F : Fin n → ℝ × ℂ → S3} (h : IsTorusFamily F) (L : Link (𝓡 3) S3 n)
    (hc : ∀ i t, F i (t, 0) = L i t) : Tube L where
  toFun := F
  contMDiff' := h.contMDiff_prod
  periodic' := h.periodic
  mfderiv_injective' := h.mfderiv_injective
  injective' := h.injective
  core' := hc

/-- Squeeze of the plane into the disc of radius `1/32`. -/
abbrev thin (w : ℂ) : ℂ := radialShrink 1024 w

/-- The squeeze has values in the disc of radius `1/32`. -/
theorem norm_thin_lt (w : ℂ) : ‖thin w‖ < 1 / 32 :=
  norm_radialShrink_lt (by norm_num) (by norm_num) w

/-- The squeeze of a solid torus. -/
def squeeze (s : ℝ) (x : ℝ × ℂ) : ℝ × ℂ := (x.1, radialShrink s x.2)

/-- The squeeze of a solid torus is smooth. -/
theorem contDiff_squeeze {s : ℝ} (hs : 0 ≤ s) : ContDiff ℝ ∞ (squeeze s) :=
  contDiff_fst.prodMk (contDiff_radialShrink contDiff_const contDiff_snd fun _ => hs)

/-- A map of the solid torus with positive Jacobian preserves its orientation. -/
theorem preservesAt_solid_of_hasFDerivAt {f : ℝ × ℂ → ℝ × ℂ} {x : ℝ × ℂ}
    {L : (ℝ × ℂ) →L[ℝ] ℝ × ℂ} (hf : HasFDerivAt f L x)
    (hL : 0 < LinearMap.det (L : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ)) :
    solidOrientation.PreservesAt solidOrientation f x := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rwa [hf.fderiv]

/-- The squeeze of a solid torus preserves orientation. -/
theorem preservesAt_squeeze {s : ℝ} (hs : 0 ≤ s) (x : ℝ × ℂ) :
    solidOrientation.PreservesAt solidOrientation (squeeze s) x := by
  have hr : ContDiff ℝ ∞ (radialShrink s) :=
    contDiff_radialShrink (g := fun _ : ℂ => s) contDiff_const contDiff_id fun _ => hs
  refine preservesAt_solid_of_hasFDerivAt ((hasFDerivAt_id x.1).prodMap x
    ((hr.differentiable (by simp)) x.2).hasFDerivAt) ?_
  rw [ContinuousLinearMap.coe_prodMap, ContinuousLinearMap.coe_id, LinearMap.det_prodMap,
    LinearMap.det_id, one_mul]
  exact det_fderiv_radialShrink_pos hs x.2

/-- The thin tube around the great circle with `k` twists. -/
def thinTube (k : ℤ) : Tube greatCircle := (tube k).squash (fun _ => 1024) fun _ => by norm_num

/-- The thin tube is the tube map at the squeezed disc coordinate. -/
theorem thinTube_apply (k : ℤ) (x : ℝ × ℂ) :
    thinTube k 0 x = tubeMap k (x.1, thin x.2) := rfl

/-- The thin tube preserves orientation. -/
theorem preservesOrientation_thinTube (k : ℤ) :
    (thinTube k).PreservesOrientation (Manifold.sphereOrientation 3) :=
  Tube.squash_preservesOrientation (fun i => preserves_sphereOrientation k i) _ _

/-- The thin tube is injective up to the period. -/
theorem thinTube_injective (k : ℤ) {s t : ℝ} {w w' : ℂ}
    (h : thinTube k 0 (s, w) = thinTube k 0 (t, w')) :
    w = w' ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) :=
  ((thinTube k).injective h).2

/-- The factor `cos φ / √(1 + |η|²)` of the coordinates of a tilted point. -/
def tiltScale (p : ℝ × ℂ) : ℝ := Real.cos tiltAngle * (rho p)⁻¹

/-- The factor of a tilted point is positive. -/
theorem tiltScale_pos (p : ℝ × ℂ) : 0 < tiltScale p :=
  mul_pos cos_tiltAngle_pos (inv_pos.2 (rho_pos p))

/-- The first coordinate of an untilted point of the tube with one twist. -/
theorem zS_untilt_tubeMap (t : ℝ) (η : ℂ) : zS (untilt (tubeMap 1 (t, η))) =
    (tiltScale (t, η) : ℂ) * (Complex.exp (t * Complex.I) * (1 - η / 2)) := by
  simp [zS_untilt, zS_tubeMap, wS_tubeMap, tiltScale]
  ring

/-- The second coordinate of an untilted point of the tube with one twist. -/
theorem wS_untilt_tubeMap (t : ℝ) (η : ℂ) : wS (untilt (tubeMap 1 (t, η))) =
    (tiltScale (t, η) : ℂ) * (Complex.exp (t * Complex.I) * (1 / 2 + η)) := by
  simp [wS_untilt, zS_tubeMap, wS_tubeMap, tiltScale]
  ring

/-- The first coordinate of an untilted point of the exchanged tube. -/
theorem zS_untilt_swap_tubeMap (t : ℝ) (η : ℂ) : zS (untilt (swap (tubeMap 1 (t, η)))) =
    (tiltScale (t, η) : ℂ) * (Complex.exp (t * Complex.I) * (η - 1 / 2)) := by
  simp [zS_untilt, zS_swap, wS_swap, zS_tubeMap, wS_tubeMap, tiltScale]
  ring

/-- The second coordinate of an untilted point of the exchanged tube. -/
theorem wS_untilt_swap_tubeMap (t : ℝ) (η : ℂ) : wS (untilt (swap (tubeMap 1 (t, η)))) =
    (tiltScale (t, η) : ℂ) * (Complex.exp (t * Complex.I) * (η / 2 + 1)) := by
  simp [wS_untilt, zS_swap, wS_swap, zS_tubeMap, wS_tubeMap, tiltScale]
  ring

/-- The absolute value of a scaled coordinate. -/
theorem norm_scaled (p : ℝ × ℂ) (t : ℝ) (c : ℂ) :
    ‖(tiltScale p : ℂ) * (Complex.exp (t * Complex.I) * c)‖ = tiltScale p * ‖c‖ := by
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (tiltScale_pos p).le]

/-- The ratio of the moduli of a tilted point near the first axis is near `1/2`. -/
theorem band_untilt {η : ℂ} (hη : ‖η‖ < 1 / 32) (t : ℝ) :
    2 / 5 * ‖zS (untilt (tubeMap 1 (t, η)))‖ ≤ ‖wS (untilt (tubeMap 1 (t, η)))‖ ∧
      ‖wS (untilt (tubeMap 1 (t, η)))‖ < 3 / 5 * ‖zS (untilt (tubeMap 1 (t, η)))‖ := by
  rw [zS_untilt_tubeMap, wS_untilt_tubeMap, norm_scaled, norm_scaled]
  have hη2 : ‖η / 2‖ = ‖η‖ / 2 := by simp
  have h1 := norm_sub_le (1 : ℂ) (η / 2)
  have h2 := norm_sub_norm_le (1 : ℂ) (η / 2)
  have h3 := norm_add_le (1 / 2 : ℂ) η
  have h4 := norm_sub_norm_le (1 / 2 : ℂ) (-η)
  rw [sub_neg_eq_add, norm_neg] at h4
  rw [norm_one, hη2] at h1 h2
  rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp] at h3 h4
  have hs := tiltScale_pos (t, η)
  constructor <;> nlinarith

/-- The ratio of the moduli of a tilted point near the second axis is near `2`. -/
theorem band_untilt_swap {η : ℂ} (hη : ‖η‖ < 1 / 32) (t : ℝ) :
    9 / 5 * ‖zS (untilt (swap (tubeMap 1 (t, η))))‖ ≤
        ‖wS (untilt (swap (tubeMap 1 (t, η))))‖ ∧
      ‖wS (untilt (swap (tubeMap 1 (t, η))))‖ <
        11 / 5 * ‖zS (untilt (swap (tubeMap 1 (t, η))))‖ := by
  rw [zS_untilt_swap_tubeMap, wS_untilt_swap_tubeMap, norm_scaled, norm_scaled]
  have hη2 : ‖η / 2‖ = ‖η‖ / 2 := by simp
  have h1 := norm_sub_le η (1 / 2 : ℂ)
  have h2 := norm_sub_norm_le (1 / 2 : ℂ) η
  rw [norm_sub_rev] at h2
  have h3 := norm_add_le (η / 2) (1 : ℂ)
  have h4 := norm_sub_norm_le (1 : ℂ) (-(η / 2))
  rw [sub_neg_eq_add, norm_neg, add_comm (1 : ℂ)] at h4
  rw [norm_one, hη2] at h3 h4
  rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp] at h1 h2
  have hs := tiltScale_pos (t, η)
  constructor <;> nlinarith

/-- The torus around the first axis, tilted and twisted. -/
def torusA (x : ℝ × ℂ) : S3 := unwind (untilt (thinTube 1 0 x))

/-- The torus around the second axis, tilted and twisted. -/
def torusB (x : ℝ × ℂ) : S3 := unwind (untilt (swap (thinTube 1 0 x)))

/-- The torus around the leaf. -/
def leafTorus (x : ℝ × ℂ) : S3 :=
  tube 0 0 (expCoord (angleChange 0 (-1) 1 0 (squeeze 1024 x) + ((0, Real.log 3) : ℝ × ℂ)))

/-- The torus around the leaf in logarithmic coordinates. -/
theorem leafTorus_apply (t : ℝ) (w : ℂ) :
    leafTorus (t, w) = tubeMap 0 (-(thin w).im,
      Complex.exp (((Real.log 3 + (thin w).re : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
  change tubeMap 0 (expCoord _) = _
  refine congrArg (tubeMap 0) ?_
  simp only [Manifold3.angleChange_apply, squeeze, expCoord, thin]
  refine Prod.ext (by simp) ?_
  simp
  ring_nf

/-- The torus around the leaf lies in the band of ratio between `29/10` and `4`. -/
theorem band_leafTorus (x : ℝ × ℂ) :
    29 / 10 * ‖zS (leafTorus x)‖ ≤ ‖wS (leafTorus x)‖ ∧
      ‖wS (leafTorus x)‖ < 4 * ‖zS (leafTorus x)‖ := by
  obtain ⟨t, w⟩ := x
  rw [leafTorus_apply, norm_zS_tubeMap, norm_wS_tubeMap, Complex.norm_exp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  rw [Real.exp_add, Real.exp_log (by norm_num)]
  have h := abs_lt.1 ((Complex.abs_re_le_norm (thin w)).trans_lt (norm_thin_lt w))
  have h1 := Real.add_one_le_exp (thin w).re
  have h2 := Real.add_one_le_exp (-(thin w).re)
  have h3 : Real.exp (thin w).re * Real.exp (-(thin w).re) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 : Real.exp (thin w).re * (31 / 32) < 1 + 1 / 16 := by
    nlinarith [Real.exp_pos (thin w).re, h.1, h.2]
  have hr := inv_pos.2 (rho_pos ((-(thin w).im, Complex.exp (((Real.log 3 + (thin w).re : ℝ) : ℂ) +
    (t : ℂ) * Complex.I)) : ℝ × ℂ))
  constructor <;> nlinarith [h.1, h.2]

/-- A point with ratio bounded below by a positive number misses the great circle. -/
theorem mem_complement_of_band {x : S3} {c : ℝ} (hc : 0 < c) (h : c * ‖zS x‖ ≤ ‖wS x‖) :
    x ∈ greatCircle.complement := by
  refine (mem_complement_greatCircle x).2 fun h0 => ?_
  have h1 : ‖zS x‖ ^ 2 + ‖wS x‖ ^ 2 = 1 := norm_sq_coords x
  change wS x = 0 at h0
  have h2 : ‖zS x‖ = 0 := by
    rw [h0, norm_zero] at h
    nlinarith [norm_nonneg (zS x)]
  rw [h0, norm_zero] at h1
  rw [h2] at h1
  norm_num at h1

/-- The untilted thin tube misses the great circle. -/
theorem untilt_thinTube_mem (x : ℝ × ℂ) : untilt (thinTube 1 0 x) ∈ greatCircle.complement :=
  mem_complement_of_band (by norm_num) (band_untilt (norm_thin_lt x.2) x.1).1

/-- The untilted exchanged thin tube misses the great circle. -/
theorem untilt_swap_thinTube_mem (x : ℝ × ℂ) :
    untilt (swap (thinTube 1 0 x)) ∈ greatCircle.complement :=
  mem_complement_of_band (by norm_num) (band_untilt_swap (norm_thin_lt x.2) x.1).1

/-- The twist does not change the moduli of the coordinates. -/
theorem norm_unwind {x : S3} (hx : x ∈ greatCircle.complement) :
    ‖zS (unwind x)‖ = ‖zS x‖ ∧ ‖wS (unwind x)‖ = ‖wS x‖ := by
  have hw := (mem_complement_greatCircle x).1 hx
  rw [zS_unwind hw, wS_unwind hw, norm_mul, norm_inv, norm_phase hw, inv_one, mul_one]
  exact ⟨rfl, rfl⟩

/-- The torus around the first axis lies in the band of ratio between `2/5` and `3/5`. -/
theorem band_torusA (x : ℝ × ℂ) :
    2 / 5 * ‖zS (torusA x)‖ ≤ ‖wS (torusA x)‖ ∧ ‖wS (torusA x)‖ < 3 / 5 * ‖zS (torusA x)‖ := by
  rw [torusA, (norm_unwind (untilt_thinTube_mem x)).1, (norm_unwind (untilt_thinTube_mem x)).2]
  exact band_untilt (norm_thin_lt x.2) x.1

/-- The torus around the second axis lies in the band of ratio between `9/5` and `11/5`. -/
theorem band_torusB (x : ℝ × ℂ) :
    9 / 5 * ‖zS (torusB x)‖ ≤ ‖wS (torusB x)‖ ∧ ‖wS (torusB x)‖ < 11 / 5 * ‖zS (torusB x)‖ := by
  rw [torusB, (norm_unwind (untilt_swap_thinTube_mem x)).1,
    (norm_unwind (untilt_swap_thinTube_mem x)).2]
  exact band_untilt_swap (norm_thin_lt x.2) x.1

/-- The thin tube around the great circle lies in the band of ratio below `1/32`. -/
theorem band_thinTube (x : ℝ × ℂ) :
    (0 : ℝ) * ‖zS (thinTube (-1) 0 x)‖ ≤ ‖wS (thinTube (-1) 0 x)‖ ∧
      ‖wS (thinTube (-1) 0 x)‖ < 1 / 32 * ‖zS (thinTube (-1) 0 x)‖ := by
  rw [thinTube_apply, norm_zS_tubeMap, norm_wS_tubeMap, zero_mul]
  have hr := inv_pos.2 (rho_pos ((x.1, thin x.2) : ℝ × ℂ))
  exact ⟨by positivity, by nlinarith [norm_thin_lt x.2]⟩

/-- The thin tube is smooth. -/
theorem contMDiff_thinTube (k : ℤ) : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (thinTube k 0) :=
  (thinTube k).contMDiff_self 0

/-- The torus around the first axis is smooth. -/
theorem contMDiff_torusA : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ torusA := fun x =>
  (contMDiffAt_unwind (untilt_thinTube_mem x)).comp x
    (((contMDiff_sphereEquiv _).comp (contMDiff_thinTube 1)) x)

/-- The torus around the second axis is smooth. -/
theorem contMDiff_torusB : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ torusB := fun x =>
  (contMDiffAt_unwind (untilt_swap_thinTube_mem x)).comp x
    (((contMDiff_sphereEquiv _).comp ((contMDiff_sphereEquiv _).comp (contMDiff_thinTube 1))) x)

/-- The torus around the first axis preserves orientation. -/
theorem preserves_torusA :
    solidOrientation.Preserves (Manifold.sphereOrientation 3) torusA := fun x => by
  have h : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (untilt ∘ thinTube 1 0) :=
    (contMDiff_sphereEquiv _).comp (contMDiff_thinTube 1)
  refine (preservesAt_unwind (untilt_thinTube_mem x)).comp (g := unwind) (f := untilt ∘ thinTube 1 0)
    ?_ ((contMDiffAt_unwind (untilt_thinTube_mem x)).mdifferentiableAt (by simp))
    (h.mdifferentiableAt (by simp))
  exact (preserves_untilt _).comp (g := untilt) (f := thinTube 1 0)
    (preservesOrientation_thinTube 1 0 x) ((contMDiff_sphereEquiv _).mdifferentiableAt (by simp))
    ((contMDiff_thinTube 1).mdifferentiableAt (by simp))

/-- The torus around the second axis preserves orientation. -/
theorem preserves_torusB :
    solidOrientation.Preserves (Manifold.sphereOrientation 3) torusB := fun x => by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (swap ∘ thinTube 1 0) :=
    (contMDiff_sphereEquiv _).comp (contMDiff_thinTube 1)
  have h : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (untilt ∘ swap ∘ thinTube 1 0) :=
    (contMDiff_sphereEquiv _).comp h1
  refine (preservesAt_unwind (untilt_swap_thinTube_mem x)).comp (g := unwind)
    (f := untilt ∘ swap ∘ thinTube 1 0)
    ?_ ((contMDiffAt_unwind (untilt_swap_thinTube_mem x)).mdifferentiableAt (by simp))
    (h.mdifferentiableAt (by simp))
  refine (preserves_untilt _).comp (g := untilt) (f := swap ∘ thinTube 1 0)
    ?_ ((contMDiff_sphereEquiv _).mdifferentiableAt (by simp))
    (h1.mdifferentiableAt (by simp))
  exact (preserves_swap _).comp (g := swap) (f := thinTube 1 0)
    (preservesOrientation_thinTube 1 0 x) ((contMDiff_sphereEquiv _).mdifferentiableAt (by simp))
    ((contMDiff_thinTube 1).mdifferentiableAt (by simp))

/-- The torus around the leaf is smooth. -/
theorem contMDiff_leafTorus : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ leafTorus :=
  ((tube 0).contMDiff_self 0).comp
    (Manifold3.contDiff_expCoord.comp (((angleChange 0 (-1) 1 0).contDiff.comp
      (contDiff_squeeze (by norm_num))).add contDiff_const)).contMDiff

/-- The torus around the leaf preserves orientation. -/
theorem preserves_leafTorus :
    solidOrientation.Preserves (Manifold.sphereOrientation 3) leafTorus := fun x => by
  set c : ℝ × ℂ := (0, (Real.log 3 : ℂ))
  have hA := contDiff_squeeze (s := 1024) (by norm_num)
  have hB : ContDiff ℝ ∞ fun y : ℝ × ℂ => angleChange 0 (-1) 1 0 y + c :=
    (angleChange 0 (-1) 1 0).contDiff.add contDiff_const
  have hB' : solidOrientation.PreservesAt solidOrientation
      (fun y : ℝ × ℂ => angleChange 0 (-1) 1 0 y + c) (squeeze 1024 x) := by
    refine preservesAt_solid_of_hasFDerivAt ((angleChange 0 (-1) 1 0).hasFDerivAt.add_const c) ?_
    rw [Manifold3.det_angleChange]
    norm_num
  refine (preserves_sphereOrientation 0 0 _).comp (g := tube 0 0)
    (f := fun y => expCoord (angleChange 0 (-1) 1 0 (squeeze 1024 y) + c)) ?_
    (((tube 0).contMDiff_self 0).mdifferentiableAt (by simp))
    ((Manifold3.contDiff_expCoord.comp (hB.comp hA)).contMDiff.mdifferentiableAt (n := ∞) (by simp))
  refine (Manifold3.preservesAt_expCoord _).comp (g := expCoord)
    (f := fun y => angleChange 0 (-1) 1 0 (squeeze 1024 y) + c) ?_
    (Manifold3.contDiff_expCoord.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    ((hB.comp hA).contMDiff.mdifferentiableAt (n := ∞) (by simp))
  exact hB'.comp (g := fun y : ℝ × ℂ => angleChange 0 (-1) 1 0 y + c) (f := squeeze 1024)
    (preservesAt_squeeze (by norm_num) x) (hB.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    (hA.contMDiff.mdifferentiableAt (n := ∞) (by simp))

/-- The torus around the leaf is injective up to the period. -/
theorem leafTorus_injective {s t : ℝ} {w w' : ℂ} (h : leafTorus (s, w) = leafTorus (t, w')) :
    w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  rw [leafTorus_apply, leafTorus_apply] at h
  obtain ⟨he, m, hm⟩ := tubeMap_injective 0 h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have hre := congrArg Complex.re hk
  have him := congrArg Complex.im hk
  simp at hre him
  have hb := fun v : ℂ => abs_lt.1 ((Complex.abs_im_le_norm (thin v)).trans_lt (norm_thin_lt v))
  obtain rfl : m = 0 := by
    have hp := Real.two_le_pi
    have h1 := hb w; have h2 := hb w'
    simp only at hm
    have hlo : (-1 : ℝ) < m := by nlinarith
    have hhi : (m : ℝ) < 1 := by nlinarith
    have hlo' : -1 < m := by exact_mod_cast hlo
    have hhi' : m < 1 := by exact_mod_cast hhi
    omega
  refine ⟨radialShrink_injective (by norm_num : (0 : ℝ) ≤ 1024) (Complex.ext hre ?_), k, by linarith⟩
  simp at hm
  linarith

/-- The torus around the first axis is injective up to the period. -/
theorem torusA_injective {s t : ℝ} {w w' : ℂ} (h : torusA (s, w) = torusA (t, w')) :
    w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have e := congrArg unknotTwist h
  rw [torusA, torusA, unknotTwist_unwind (untilt_thinTube_mem _),
    unknotTwist_unwind (untilt_thinTube_mem _)] at e
  have e' := congrArg tilt e
  rw [tilt_untilt, tilt_untilt] at e'
  exact thinTube_injective 1 e'

/-- The torus around the second axis is injective up to the period. -/
theorem torusB_injective {s t : ℝ} {w w' : ℂ} (h : torusB (s, w) = torusB (t, w')) :
    w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have e := congrArg unknotTwist h
  rw [torusB, torusB, unknotTwist_unwind (untilt_swap_thinTube_mem _),
    unknotTwist_unwind (untilt_swap_thinTube_mem _)] at e
  have e' := congrArg (fun y => swap (tilt y)) e
  simp only [tilt_untilt, swap_swap] at e'
  exact thinTube_injective 1 e'

/-- The solid tori of the base link: great circle, leaf, second axis, first axis. -/
def baseTori : Fin 4 → ℝ × ℂ → S3 := ![thinTube (-1) 0, leafTorus, torusB, torusA]

/-- Lower ends of the bands of `|w| / |z|`. -/
def bandLow : Fin 4 → ℝ := ![0, 29 / 10, 9 / 5, 2 / 5]

/-- Upper ends of the bands of `|w| / |z|`. -/
def bandHigh : Fin 4 → ℝ := ![1 / 32, 4, 11 / 5, 3 / 5]

/-- Each torus of the base link lies in its band. -/
theorem band_baseTori (i : Fin 4) (x : ℝ × ℂ) :
    bandLow i * ‖zS (baseTori i x)‖ ≤ ‖wS (baseTori i x)‖ ∧
      ‖wS (baseTori i x)‖ < bandHigh i * ‖zS (baseTori i x)‖ := by
  fin_cases i
  · exact band_thinTube x
  · exact band_leafTorus x
  · exact band_torusB x
  · exact band_torusA x

/-- Each torus of the base link is injective up to the period. -/
theorem baseTori_injective_left {i : Fin 4} {s t : ℝ} {w w' : ℂ}
    (h : baseTori i (s, w) = baseTori i (t, w')) : w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  fin_cases i
  · exact thinTube_injective (-1) h
  · exact leafTorus_injective h
  · exact torusB_injective h
  · exact torusA_injective h

/-- The tori of the base link are periodic along the core. -/
theorem baseTori_periodic (i : Fin 4) (t : ℝ) (w : ℂ) :
    baseTori i (t + 2 * Real.pi, w) = baseTori i (t, w) := by
  have h := fun k => (thinTube k).periodic 0 t w
  fin_cases i
  · exact h (-1)
  · change leafTorus _ = leafTorus _
    rw [leafTorus_apply, leafTorus_apply]
    refine congrArg (fun z => tubeMap 0 (_, z)) (Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩)
    push_cast
    ring
  · exact congrArg (fun y => unwind (untilt (swap y))) (h 1)
  · exact congrArg (fun y => unwind (untilt y)) (h 1)

/-- The tori of the base link form a family of disjoint solid tori. -/
theorem isTorusFamily_baseTori : IsTorusFamily baseTori where
  smooth i := by
    fin_cases i
    · exact contMDiff_thinTube (-1)
    · exact contMDiff_leafTorus
    · exact contMDiff_torusB
    · exact contMDiff_torusA
  periodic := baseTori_periodic
  preserves i := by
    fin_cases i
    · exact preservesOrientation_thinTube (-1) 0
    · exact preserves_leafTorus
    · exact preserves_torusB
    · exact preserves_torusA
  injective i j s t w w' h := by
    rcases eq_or_ne i j with rfl | hij
    · exact ⟨rfl, baseTori_injective_left h⟩
    · exfalso
      obtain ⟨a1, a2⟩ := band_baseTori i (s, w)
      obtain ⟨b1, b2⟩ := band_baseTori j (t, w')
      rw [h] at a1 a2
      have : bandHigh i ≤ bandLow j ∨ bandHigh j ≤ bandLow i := by
        revert hij
        fin_cases i <;> fin_cases j <;> norm_num [bandHigh, bandLow]
      rcases this with h0 | h0 <;> nlinarith [norm_nonneg (zS (baseTori j (t, w')))]

/-- The base link. -/
def baseLink : Link (𝓡 3) S3 4 := coresLink isTorusFamily_baseTori

/-- Its tube. -/
def baseTube : Tube baseLink := tubeOfFamily isTorusFamily_baseTori baseLink fun _ _ => rfl

/-- The component `0` of the base link is the great circle. -/
theorem baseLink_zero (t : ℝ) : baseLink 0 t = tubeMap 0 (t, 0) := by
  change thinTube (-1) 0 (t, 0) = _
  rw [thinTube_apply, thin, radialShrink_zero, tubeMap_zero]

/-- The leaf is the meridian of radius three. -/
theorem baseLink_one (t : ℝ) :
    baseLink 1 t = tubeMap 0 (0, 3 * Complex.exp (t * Complex.I)) := by
  change leafTorus (t, 0) = _
  rw [leafTorus_apply]
  simp [thin, Complex.exp_add, Complex.exp_log]

/-- The component `3` is the meridian of radius one half. -/
theorem baseLink_three (t : ℝ) :
    baseLink 3 t = tubeMap 0 (0, Complex.exp (t * Complex.I) / 2) := by
  change torusA (t, 0) = _
  have hs := tiltScale_pos (t, 0)
  have hw : wS (untilt (thinTube 1 0 (t, 0))) ≠ 0 :=
    (mem_complement_greatCircle _).1 (untilt_thinTube_mem _)
  refine eq_tubeMap_of_coords hs ?_ ?_
  · rw [torusA, zS_unwind hw, thinTube_apply, thin, radialShrink_zero, zS_untilt_tubeMap,
      wS_untilt_tubeMap, phase_real_mul hs]
    simp [phase, Complex.norm_exp_ofReal_mul_I]
  · rw [torusA, wS_unwind hw, thinTube_apply, thin, radialShrink_zero, wS_untilt_tubeMap]
    ring

/-- The component `2` is the meridian of radius two at the opposite point. -/
theorem baseLink_two (t : ℝ) :
    baseLink 2 t = tubeMap 0 (Real.pi, 2 * Complex.exp (t * Complex.I)) := by
  change torusB (t, 0) = _
  have hs := tiltScale_pos (t, 0)
  have hw : wS (untilt (swap (thinTube 1 0 (t, 0)))) ≠ 0 :=
    (mem_complement_greatCircle _).1 (untilt_swap_thinTube_mem _)
  refine eq_tubeMap_of_coords (half_pos hs) ?_ ?_
  · rw [torusB, zS_unwind hw, thinTube_apply, thin, radialShrink_zero, zS_untilt_swap_tubeMap,
      wS_untilt_swap_tubeMap, phase_real_mul hs]
    simp [phase, Complex.norm_exp_ofReal_mul_I, Complex.exp_pi_mul_I]
    field_simp
  · rw [torusB, wS_unwind hw, thinTube_apply, thin, radialShrink_zero, wS_untilt_swap_tubeMap]
    simp
    ring

/-- A tube of the great circle with radius below `√2 r`, its disc at the radius one turned along
the circle by `δ`. -/
def sweptTube (r δ : ℝ) (x : ℝ × ℂ) : S3 :=
  tube 0 0 (x.1 + δ * Complex.normSq x.2, (r * √2) • radialShrink 1 x.2)

/-- The swept tube carries the unit circle of a disc to the circle of radius `r` at `δ`. -/
theorem sweptTube_exp (r δ t : ℝ) :
    sweptTube r δ (0, Complex.exp (t * Complex.I)) =
      tubeMap 0 (δ, r * Complex.exp (t * Complex.I)) := by
  have h : Complex.normSq (Complex.exp (t * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  change tubeMap 0 (0 + δ * _, _) = _
  rw [radialShrink, h]
  refine congrArg (tubeMap 0) (Prod.ext (by simp) ?_)
  simp only [mul_one, Complex.real_smul]
  norm_num
  field_simp

/-- The swept tube lies below the ratio `√2 r`. -/
theorem band_sweptTube {r : ℝ} (hr : 0 < r) (δ : ℝ) (x : ℝ × ℂ) :
    ‖wS (sweptTube r δ x)‖ < r * √2 * ‖zS (sweptTube r δ x)‖ := by
  change ‖wS (tubeMap 0 _)‖ < _ * ‖zS (tubeMap 0 _)‖
  rw [norm_zS_tubeMap, norm_wS_tubeMap, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_comm]
  refine mul_lt_mul_of_pos_right ?_ (inv_pos.2 (rho_pos _))
  exact mul_lt_of_lt_one_right (by positivity) (norm_radialShrink_lt one_pos (by norm_num) _)

/-- The shear of the solid torus along the core. -/
def shearMap (δ : ℝ) (x : ℝ × ℂ) : ℝ × ℂ := (x.1 + δ * Complex.normSq x.2, x.2)

/-- The shear preserves orientation. -/
theorem preservesAt_shearMap (δ : ℝ) (x : ℝ × ℂ) :
    solidOrientation.PreservesAt solidOrientation (shearMap δ) x := by
  have hn : HasFDerivAt (fun w : ℂ => Complex.normSq w) (fderiv ℝ (fun w : ℂ => Complex.normSq w) x.2)
      x.2 := ((contDiff_normSq.differentiable (by simp)) x.2).hasFDerivAt
  set l := fderiv ℝ (fun w : ℂ => Complex.normSq w) x.2
  let N : ℝ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ := fun c =>
    ((ContinuousLinearMap.fst ℝ ℝ ℂ) + c • l.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hN : ∀ c d, (N (c + d) : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) =
      (N c : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) ∘ₗ (N d : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) := fun c d => by
    refine LinearMap.ext fun v => ?_
    simp [N]
    ring
  have hN0 : (N 0 : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    simp [N]
  refine preservesAt_solid_of_hasFDerivAt (L := N δ) ?_ ?_
  · exact ((hasFDerivAt_fst.add ((hn.comp x hasFDerivAt_snd).const_mul δ)).prodMk hasFDerivAt_snd)
  · have h : LinearMap.det (N (δ / 2) : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) *
        LinearMap.det (N (-(δ / 2)) : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) = 1 := by
      rw [← map_mul, Module.End.mul_eq_comp, ← hN, add_neg_cancel, hN0, LinearMap.det_id]
    rw [← add_halves δ, hN, LinearMap.det_comp]
    exact mul_self_pos.2 (left_ne_zero_of_mul_eq_one h)

/-- The shear is smooth. -/
theorem contDiff_shearMap (δ : ℝ) : ContDiff ℝ ∞ (shearMap δ) :=
  (contDiff_fst.add (contDiff_const.mul (contDiff_normSq.comp contDiff_snd))).prodMk contDiff_snd

/-- The radial part of `sweptTube`. -/
def scaledSqueeze (c : ℝ) (x : ℝ × ℂ) : ℝ × ℂ := (x.1, c • radialShrink 1 x.2)

/-- The radial part of the swept tube is smooth. -/
theorem contDiff_scaledSqueeze (c : ℝ) : ContDiff ℝ ∞ (scaledSqueeze c) :=
  contDiff_fst.prodMk ((contDiff_radialShrink (g := fun _ : ℝ × ℂ => (1 : ℝ)) contDiff_const
    contDiff_snd fun _ => zero_le_one).const_smul c)

/-- The radial part of the swept tube preserves orientation. -/
theorem preservesAt_scaledSqueeze {c : ℝ} (hc : c ≠ 0) (x : ℝ × ℂ) :
    solidOrientation.PreservesAt solidOrientation (scaledSqueeze c) x := by
  have hr : ContDiff ℝ ∞ (radialShrink 1) :=
    contDiff_radialShrink (g := fun _ : ℂ => (1 : ℝ)) contDiff_const contDiff_id fun _ => zero_le_one
  refine preservesAt_solid_of_hasFDerivAt ((hasFDerivAt_id x.1).prodMap x
    (((hr.differentiable (by simp)) x.2).hasFDerivAt.const_smul c)) ?_
  rw [ContinuousLinearMap.coe_prodMap, ContinuousLinearMap.coe_id, LinearMap.det_prodMap,
    LinearMap.det_id, one_mul, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    Complex.finrank_real_complex]
  exact mul_pos (by positivity) (det_fderiv_radialShrink_pos zero_le_one x.2)

/-- The swept tube is smooth. -/
theorem contMDiff_sweptTube (r δ : ℝ) : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (sweptTube r δ) :=
  ((tube 0).contMDiff_self 0).comp
    ((contDiff_scaledSqueeze (r * √2)).comp (contDiff_shearMap δ)).contMDiff

/-- The swept tube preserves orientation. -/
theorem preserves_sweptTube {r : ℝ} (hr : 0 < r) (δ : ℝ) :
    solidOrientation.Preserves (Manifold.sphereOrientation 3) (sweptTube r δ) := fun x => by
  refine (preserves_sphereOrientation 0 0 _).comp (g := tube 0 0)
    (f := scaledSqueeze (r * √2) ∘ shearMap δ) ?_
    (((tube 0).contMDiff_self 0).mdifferentiableAt (by simp))
    (((contDiff_scaledSqueeze (r * √2)).comp (contDiff_shearMap δ)).contMDiff.mdifferentiableAt
      (n := ∞) (by simp))
  exact (preservesAt_scaledSqueeze (by positivity) _).comp (preservesAt_shearMap δ x)
    ((contDiff_scaledSqueeze _).contMDiff.mdifferentiableAt (n := ∞) (by simp))
    ((contDiff_shearMap δ).contMDiff.mdifferentiableAt (n := ∞) (by simp))

/-- The swept tube is injective up to the period. -/
theorem sweptTube_injective {r : ℝ} (hr : 0 < r) (δ : ℝ) {s t : ℝ} {w w' : ℂ}
    (h : sweptTube r δ (s, w) = sweptTube r δ (t, w')) :
    w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨h1, k, hk⟩ := tubeMap_injective 0 h
  have h2 : w = w' :=
    radialShrink_injective zero_le_one (smul_right_injective ℂ (by positivity : r * √2 ≠ 0) h1)
  subst h2
  exact ⟨rfl, k, by simpa using hk⟩

/-- The tori of the components before the `i`-th, the great circle with a swept tube. -/
def meridianTori (r δ : ℝ) (i : ℕ) (hi : i ≤ 4) (j : Fin i) : ℝ × ℂ → S3 :=
  if j.val = 0 then sweptTube r δ else baseTori (Fin.castLE hi j)

/-- A circle of the base link is a meridian in a tube of the earlier components. -/
theorem exists_meridianTube {r δ : ℝ} (hr : 0 < r) (i : Fin 4) (hi : i.val ≠ 0)
    (hgap : ∀ j : Fin 4, j.val ≠ 0 → j.val < i.val → r * √2 ≤ bandLow j)
    (hcirc : ∀ t : ℝ, baseLink i t = tubeMap 0 (δ, r * Complex.exp (t * Complex.I))) :
    ∃ (h : 0 < i.val) (U : Tube (baseLink.sublink (Fin.castLEEmb i.isLt.le))),
      U.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        ∀ t : ℝ, baseLink i t = U ⟨0, h⟩ (0, Complex.exp (t * Complex.I)) := by
  have hmix : ∀ j k : Fin i.val, j.val = 0 → k.val ≠ 0 → ∀ x y,
      meridianTori r δ i i.isLt.le j x ≠ meridianTori r δ i i.isLt.le k y := by
    intro j k hj hk x y e
    rw [meridianTori, meridianTori, if_pos hj, if_neg hk] at e
    have h1 := band_sweptTube hr δ x
    have h2 := (band_baseTori (Fin.castLE i.isLt.le k) y).1
    rw [← e] at h2
    have h3 := hgap (Fin.castLE i.isLt.le k) (by simpa using hk) (by simp)
    nlinarith [norm_nonneg (zS (sweptTube r δ x))]
  have hfam : IsTorusFamily (meridianTori r δ i i.isLt.le) := by
    refine ⟨fun j => ?_, fun j t w => ?_, fun j => ?_, fun j k s t w w' e => ?_⟩
    · rw [meridianTori]
      split_ifs
      · exact contMDiff_sweptTube r δ
      · exact isTorusFamily_baseTori.smooth _
    · rw [meridianTori]
      split_ifs
      · change tubeMap 0 (t + 2 * Real.pi + _, _) = tubeMap 0 (t + _, _)
        rw [add_right_comm, tubeMap_add_two_pi]
      · exact baseTori_periodic _ t w
    · rw [meridianTori]
      split_ifs
      · exact preserves_sweptTube hr δ
      · exact isTorusFamily_baseTori.preserves _
    · rcases eq_or_ne j.val 0 with hj | hj <;> rcases eq_or_ne k.val 0 with hk | hk
      · rw [meridianTori, meridianTori, if_pos hj, if_pos hk] at e
        exact ⟨Fin.ext (hj.trans hk.symm), sweptTube_injective hr δ e⟩
      · exact absurd e (hmix j k hj hk _ _)
      · exact absurd e.symm (hmix k j hk hj _ _)
      · rw [meridianTori, meridianTori, if_neg hj, if_neg hk] at e
        obtain ⟨h1, h2⟩ := isTorusFamily_baseTori.injective _ _ s t w w' e
        exact ⟨Fin.ext (by simpa using congrArg Fin.val h1), h2⟩
  refine ⟨by omega, tubeOfFamily hfam _ fun j t => ?_, hfam.preserves, fun t => ?_⟩
  · change meridianTori r δ i i.isLt.le j (t, 0) = baseLink (Fin.castLE i.isLt.le j) t
    rw [meridianTori]
    split_ifs with hj
    · rw [show Fin.castLE i.isLt.le j = 0 from Fin.ext (by simpa using hj), baseLink_zero]
      change tubeMap 0 _ = _
      simp [radialShrink_zero]
    · rfl
  · rw [hcirc, ← sweptTube_exp]
    change sweptTube r δ _ =
      meridianTori r δ i i.isLt.le ⟨0, by omega⟩ (0, Complex.exp (t * Complex.I))
    rw [meridianTori, if_pos rfl]

/-- The three circles are meridians of the great circle. -/
theorem isMeridianTree_baseLink : IsMeridianTree baseLink fun _ => 0 := by
  intro i hi
  fin_cases i
  · exact absurd rfl hi
  · exact exists_meridianTube (r := 3) (δ := 0) (by norm_num) 1 hi
      (fun j h1 h2 => absurd h2 (by simp at *; omega))
      (by simpa using baseLink_one)
  · refine exists_meridianTube (r := 2) (δ := Real.pi) (by norm_num) 2 hi (fun j h1 h2 => ?_)
      (by simpa using baseLink_two)
    have : √2 ≤ 29 / 20 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    fin_cases j <;> simp [bandLow] at *
    linarith
  · refine exists_meridianTube (r := 1 / 2) (δ := 0) (by norm_num) 3 hi (fun j h1 h2 => ?_)
      (fun t => by rw [baseLink_three]; congr 2; push_cast; ring)
    have : √2 ≤ 29 / 20 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    fin_cases j <;> simp [bandLow] at * <;> linarith

end Plumbing.TorusModel

end
