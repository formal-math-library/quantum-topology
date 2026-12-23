/-
Integrals over the 3-sphere of unit quaternions: positivity, and the fundamental lemma of the
calculus of variations for forms with values in the quaternions.
-/
import Canon.InstantonFloer.ArcLink
import Canon.InstantonFloer.UnitQuaternion
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Integrals over the 3-sphere of unit quaternions

The 3-sphere of unit quaternions is the image of the unit sphere of `ℝ⁴` under
`SingularInstanton.toQuaternion`, and functions on it are integrated for the measure
`volume.toSphere` of the round sphere.

## Main results

* `SingularInstanton.eq_zero_of_sphere_integral_eq_zero`: a continuous non-negative function on
  the sphere with integral zero vanishes.
* `SingularInstanton.form_eq_of_forall_sphere_integral_eq`: the fundamental lemma of the calculus
  of variations.  Two 2-forms on an open subset `V` of the sphere, smooth on `V`, with values in
  the imaginary quaternions and zero outside `V`, are equal if they have the same integral
  against every smooth 1-form with values in the imaginary quaternions and compact support in
  `V`.
-/

open scoped Quaternion ContDiff RealInnerProductSpace
open Metric MeasureTheory

namespace SingularInstanton

/-- The quaternion of a point of `ℝ⁴` is its image under the inverse of Mathlib's isometry of the
quaternions with `ℝ⁴`. -/
theorem toQuaternion_eq_symm (x : EuclideanSpace ℝ (Fin 4)) :
    toQuaternion x = Quaternion.linearIsometryEquivTuple.symm x := rfl

/-- The quaternion of a point of `ℝ⁴` has the norm of the point. -/
theorem norm_toQuaternion (x : EuclideanSpace ℝ (Fin 4)) : ‖toQuaternion x‖ = ‖x‖ := by
  rw [toQuaternion_eq_symm, LinearIsometryEquiv.norm_map]

/-- The map from `ℝ⁴` to the quaternions is continuous. -/
theorem continuous_toQuaternion : Continuous toQuaternion :=
  Quaternion.linearIsometryEquivTuple.symm.continuous

/-- Every quaternion of norm one is the quaternion of a point of the unit sphere of `ℝ⁴`. -/
theorem exists_toQuaternion_eq {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    ∃ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, toQuaternion p = x := by
  refine ⟨⟨Quaternion.linearIsometryEquivTuple x, ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hx]
  · rw [toQuaternion_eq_symm, LinearIsometryEquiv.symm_apply_apply]

/-- The quaternion of a point of the unit sphere of `ℝ⁴` has norm one. -/
theorem toQuaternion_mem_sphere (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    toQuaternion p ∈ sphere (0 : ℍ[ℝ]) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_toQuaternion]
  exact mem_sphere_zero_iff_norm.1 p.2

/-- A function that is continuous on the sphere of unit quaternions gives a continuous function
on the unit sphere of `ℝ⁴`. -/
theorem continuous_comp_toQuaternion {E : Type*} [TopologicalSpace E] {F : ℍ[ℝ] → E}
    (hF : ContinuousOn F (sphere 0 1)) :
    Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => F (toQuaternion p) :=
  hF.comp_continuous (continuous_toQuaternion.comp continuous_subtype_val) toQuaternion_mem_sphere

/-- A function that is continuous on the sphere of unit quaternions is integrable over the
sphere. -/
theorem integrable_comp_toQuaternion {F : ℍ[ℝ] → ℝ} (hF : ContinuousOn F (sphere 0 1)) :
    Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => F (toQuaternion p))
      (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere :=
  (continuous_comp_toQuaternion hF).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- A continuous non-negative function on the sphere of unit quaternions whose integral over the
sphere is zero vanishes on the sphere. -/
theorem eq_zero_of_sphere_integral_eq_zero {F : ℍ[ℝ] → ℝ} (hF : ContinuousOn F (sphere 0 1))
    (h0 : ∀ x ∈ sphere (0 : ℍ[ℝ]) 1, 0 ≤ F x)
    (hint : ∫ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, F (toQuaternion p)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere = 0)
    {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : F x = 0 := by
  by_contra hne
  obtain ⟨p, rfl⟩ := exists_toQuaternion_eq hx
  have hpos := (continuous_comp_toQuaternion hF).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere)
    (HasCompactSupport.of_compactSpace _) (fun q => h0 _ (toQuaternion_mem_sphere q)) hne
  exact hpos.ne' hint

/-! ### Smooth functions on open subsets of the sphere -/

/-- A function that is smooth on a subset of the sphere is continuous on it. -/
theorem SmoothOn.continuousOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℍ[ℝ] → F} {V : Set ℍ[ℝ]} (hf : SmoothOn f V) (hV : V ⊆ sphere 0 1) :
    ContinuousOn f V := by
  have h1 : ContinuousOn (fun x : ℍ[ℝ] => f (‖x‖⁻¹ • x)) {x | ‖x‖⁻¹ • x ∈ V} :=
    ContDiffOn.continuousOn hf
  have hfix : ∀ x ∈ V, ‖x‖⁻¹ • x = x := fun x hx => by
    rw [mem_sphere_zero_iff_norm.1 (hV hx), inv_one, one_smul]
  have hsub : V ⊆ {x | ‖x‖⁻¹ • x ∈ V} := fun x hx => by
    show ‖x‖⁻¹ • x ∈ V
    rw [hfix x hx]
    exact hx
  refine (h1.mono hsub).congr fun x hx => ?_
  show f x = f (‖x‖⁻¹ • x)
  rw [hfix x hx]

/-- The radial projection `x ↦ x / ‖x‖` is smooth away from the origin. -/
theorem contDiffAt_inv_norm_smul {x : ℍ[ℝ]} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : ℍ[ℝ] => ‖y‖⁻¹ • y) x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id

/-- The radial projection of a non-zero quaternion has norm one. -/
theorem norm_inv_norm_smul {x : ℍ[ℝ]} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- Cutting off a function that is continuous on an open subset `U ∩ S³` of the sphere by a
continuous function that vanishes outside a closed ball inside `U` gives a function that is
continuous on the sphere. -/
theorem continuousOn_sphere_cutoff_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set ℍ[ℝ]} (hU : IsOpen U) {g : ℍ[ℝ] → F} (hg : ContinuousOn g (U ∩ sphere 0 1))
    {φ : ℍ[ℝ] → ℝ} (hφ : Continuous φ) {x₀ : ℍ[ℝ]} {R : ℝ} (hR : closedBall x₀ R ⊆ U)
    (hφ0 : ∀ x, x ∉ closedBall x₀ R → φ x = 0) :
    ContinuousOn (fun x => φ x • g x) (sphere 0 1) := by
  intro x hx
  by_cases hxU : x ∈ U
  · have h1 : ContinuousWithinAt g (sphere 0 1) x :=
      (continuousWithinAt_inter (hU.mem_nhds hxU)).1
        (by rw [Set.inter_comm]; exact hg x ⟨hxU, hx⟩)
    exact hφ.continuousAt.continuousWithinAt.smul h1
  · have hx' : x ∈ (closedBall x₀ R)ᶜ := fun h => hxU (hR h)
    have hev : (fun _ : ℍ[ℝ] => (0 : F)) =ᶠ[nhds x] fun y => φ y • g y := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
      rw [hφ0 y hy, zero_smul]
    exact (continuousAt_const.congr hev).continuousWithinAt

/-- Cutting off a function that is smooth on an open subset `U ∩ S³` of the sphere by a smooth
function that vanishes outside a closed ball inside `U` gives a function that is smooth on the
sphere. -/
theorem smoothOn_sphere_cutoff_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set ℍ[ℝ]} (hU : IsOpen U) {g : ℍ[ℝ] → F} (hg : SmoothOn g (U ∩ sphere 0 1))
    {φ : ℍ[ℝ] → ℝ} (hφ : ContDiff ℝ ∞ φ) {x₀ : ℍ[ℝ]} {R : ℝ} (hR : closedBall x₀ R ⊆ U)
    (hφ0 : ∀ x, x ∉ closedBall x₀ R → φ x = 0) :
    SmoothOn (fun x => φ x • g x) (sphere 0 1) := by
  intro x hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h1 : ‖(0 : ℍ[ℝ])‖⁻¹ • (0 : ℍ[ℝ]) ∈ sphere (0 : ℍ[ℝ]) 1 := hx
    rw [smul_zero, mem_sphere_zero_iff_norm, norm_zero] at h1
    exact zero_ne_one h1
  have hN := contDiffAt_inv_norm_smul hx0
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hxU : ‖x‖⁻¹ • x ∈ U
  · have hW : {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ U ∩ sphere 0 1} ∈ nhds x := by
      filter_upwards [hN.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU),
        isOpen_ne.mem_nhds hx0] with y hy hy0
      exact ⟨hy, mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul hy0)⟩
    have h1 : ContDiffAt ℝ ∞ (fun y : ℍ[ℝ] => g (‖y‖⁻¹ • y)) x :=
      (hg x (mem_of_mem_nhds hW)).contDiffAt hW
    exact (hφ.contDiffAt.comp x hN).smul h1
  · have hx' : ‖x‖⁻¹ • x ∈ (closedBall x₀ R)ᶜ := fun h => hxU (hR h)
    have hev : (fun y : ℍ[ℝ] => φ (‖y‖⁻¹ • y) • g (‖y‖⁻¹ • y)) =ᶠ[nhds x] fun _ => (0 : F) := by
      filter_upwards [hN.continuousAt.preimage_mem_nhds
        (isClosed_closedBall.isOpen_compl.mem_nhds hx')] with y hy
      rw [hφ0 _ hy, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-! ### The fundamental lemma of the calculus of variations -/

/-- The fundamental lemma of the calculus of variations on the 3-sphere.  Let `V = U ∩ S³` be an
open subset of the sphere, and let `ν`, `ν'` be forms that are smooth on `V`, have values in the
imaginary quaternions and vanish outside `V`.  If `∫ ∑ₐ ⟨ν_a, b_a⟩ = ∫ ∑ₐ ⟨ν'_a, b_a⟩` over the
sphere for every form `b` that is smooth on the sphere, has values in the imaginary quaternions
and vanishes outside a compact subset of `V`, then `ν = ν'`. -/
theorem form_eq_of_forall_sphere_integral_eq {U V : Set ℍ[ℝ]} (hU : IsOpen U)
    (hV : V = U ∩ sphere 0 1) {ν ν' : Form} (hν : ∀ a, SmoothOn (ν a) V)
    (hν' : ∀ a, SmoothOn (ν' a) V) (hre : ∀ a x, (ν a x).re = 0) (hre' : ∀ a x, (ν' a x).re = 0)
    (h0 : ∀ a x, x ∉ V → ν a x = 0) (h0' : ∀ a x, x ∉ V → ν' a x = 0)
    (h : ∀ b : Form, (∀ a, SmoothOn (b a) (sphere 0 1)) → (∀ a x, (b a x).re = 0) →
      (∃ K ⊆ V, IsCompact K ∧ ∀ a x, x ∉ K → b a x = 0) →
      ∫ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          ∑ a, ⟪ν a (toQuaternion p), b a (toQuaternion p)⟫
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere =
        ∫ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          ∑ a, ⟪ν' a (toQuaternion p), b a (toQuaternion p)⟫
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere) :
    ν = ν' := by
  funext a x
  by_cases hx : x ∈ V
  swap
  · rw [h0 a x hx, h0' a x hx]
  subst hV
  obtain ⟨R, hRpos, hR⟩ : ∃ R > 0, closedBall x R ⊆ U := by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx.1
    exact ⟨ε / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hεU⟩
  let φ : ContDiffBump x := ⟨R / 2, R, by positivity, by linarith⟩
  have hφ0 : ∀ y, y ∉ closedBall x R → φ y = 0 := fun y hy =>
    φ.zero_of_le_dist (le_of_lt (by simpa [mem_closedBall] using hy))
  let δ : Form := fun a y => ν a y - ν' a y
  let b : Form := fun a y => φ y • δ a y
  have hδs : ∀ a, SmoothOn (δ a) (U ∩ sphere 0 1) := fun a => ContDiffOn.sub (hν a) (hν' a)
  have hb1 : ∀ a, SmoothOn (b a) (sphere 0 1) := fun a =>
    smoothOn_sphere_cutoff_smul hU (hδs a) φ.contDiff hR hφ0
  have hb2 : ∀ a y, (b a y).re = 0 := fun a y => by
    show (φ y • (ν a y - ν' a y)).re = 0
    rw [Quaternion.re_smul, Quaternion.re_sub, hre, hre', sub_zero, smul_zero]
  have hb3 : ∃ K ⊆ U ∩ sphere 0 1, IsCompact K ∧ ∀ a y, y ∉ K → b a y = 0 := by
    refine ⟨closedBall x R ∩ sphere 0 1, Set.inter_subset_inter_left _ hR,
      (isCompact_sphere 0 1).inter_left isClosed_closedBall, fun a y hy => ?_⟩
    show φ y • (ν a y - ν' a y) = 0
    by_cases hyB : y ∈ closedBall x R
    · have hyV : y ∉ U ∩ sphere 0 1 := fun h => hy ⟨hyB, h.2⟩
      rw [h0 a y hyV, h0' a y hyV, sub_zero, smul_zero]
    · rw [hφ0 y hyB, zero_smul]
  have key := h b hb1 hb2 hb3
  have hc : ∀ η : Form, (∀ a, SmoothOn (η a) (U ∩ sphere 0 1)) →
      ContinuousOn (fun y => ∑ a, ⟪η a y, b a y⟫) (sphere 0 1) := by
    intro η hη
    refine continuousOn_finsetSum _ fun a _ => ?_
    have h1 : ContinuousOn (fun y => ⟪η a y, δ a y⟫) (U ∩ sphere 0 1) :=
      ((hη a).continuousOn Set.inter_subset_right).inner
        ((hδs a).continuousOn Set.inter_subset_right)
    have h2 := continuousOn_sphere_cutoff_smul hU h1 φ.continuous hR hφ0
    refine h2.congr fun y _ => ?_
    show ⟪η a y, φ y • δ a y⟫ = φ y • ⟪η a y, δ a y⟫
    rw [inner_smul_right, smul_eq_mul]
  have hF : ∀ y, ∑ a, ⟪ν a y, b a y⟫ - ∑ a, ⟪ν' a y, b a y⟫ = φ y * ∑ a, ‖δ a y‖ ^ 2 := by
    intro y
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    show ⟪ν a y, φ y • δ a y⟫ - ⟪ν' a y, φ y • δ a y⟫ = φ y * ‖δ a y‖ ^ 2
    rw [← inner_sub_left, inner_smul_right, real_inner_self_eq_norm_sq]
  have hFc : ContinuousOn (fun y => φ y * ∑ a, ‖δ a y‖ ^ 2) (sphere 0 1) :=
    ((hc ν hν).sub (hc ν' hν')).congr fun y _ => (hF y).symm
  have hsub : ∫ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      φ (toQuaternion p) * ∑ a, ‖δ a (toQuaternion p)‖ ^ 2
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere = 0 := by
    simp only [← hF]
    rw [integral_sub (integrable_comp_toQuaternion (hc ν hν))
      (integrable_comp_toQuaternion (hc ν' hν')), key, sub_self]
  have hzero := eq_zero_of_sphere_integral_eq_zero hFc
    (fun y _ => mul_nonneg φ.nonneg (Finset.sum_nonneg fun a _ => sq_nonneg _)) hsub
    (mem_sphere_zero_iff_norm.1 hx.2)
  rw [φ.one_of_mem_closedBall (mem_closedBall_self (by positivity)), one_mul] at hzero
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 hzero a
    (Finset.mem_univ a)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))

end SingularInstanton
