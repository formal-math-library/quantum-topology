/-
A cylinder in Euclidean 4-space tangent to the hemisphere along its boundary circle.
-/
import Canon.Lemmas.InstantonFloer.HemisphereComplex
import Mathlib.Analysis.InnerProductSpace.Calculus
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# The cylinder over the boundary circle of the hemisphere

The surface `{x₀² + x₁² = 1, x₃ = 0, x₂ > -1}` of `ℝ⁴`, parametrised by the punctured plane,
contains the boundary circle of the hemisphere `{|x| = 1, x₃ = 0, x₂ ≥ 0}`, meets the hemisphere
nowhere else, and is tangent to it along the circle.

## Main results

* `SingularInstanton.CylinderComplex.isSmoothEmbedding_cylinder`: the cylinder is embedded.
* `SingularInstanton.CylinderComplex.range_mfderiv_hemisphere_subset`: along the circle the
  tangent planes of the hemisphere are those of the cylinder.
-/

open Set Function Topology
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace SingularInstanton.CylinderComplex

open SeifertSurface.Hemisphere HemisphereComplex

attribute [local instance] hemiChartedSpace

local instance : IsManifold (𝓡∂ 2) ∞ Hemi := hemiIsManifold

/-- The punctured plane. -/
def punctured : TopologicalSpace.Opens E2 := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The parametrisation `v ↦ (v / |v|, |v| - 1, 0)` on the whole plane. -/
def param (v : E2) : E4 := ‖v‖⁻¹ • plane v + (‖v‖ - 1) • e 2

/-- The cylinder, a map from the punctured plane. -/
def cylinder (v : punctured) : E4 := param v.1

/-- The coordinates of a point of the cylinder. -/
theorem param_apply (v : E2) : param v 0 = ‖v‖⁻¹ * v 0 ∧ param v 1 = ‖v‖⁻¹ * v 1 ∧
    param v 2 = ‖v‖ - 1 ∧ param v 3 = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := plane_apply v
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [param, e, h0, h1, h2, h3]

/-- The cylinder meets the hemisphere only in boundary points. -/
theorem preimage_range_cylinder_subset :
    hemisphere ⁻¹' range cylinder ⊆ (𝓡∂ 2).boundary Hemi := by
  rintro x ⟨v, hv⟩
  rw [boundary_hemi]
  have hv' : param v.1 = x.1.1 := hv
  have hne : ‖(v.1 : E2)‖ ≠ 0 := norm_ne_zero_iff.2 v.2
  have hx := norm_sq_E4 x.1.1
  obtain ⟨h0, h1, h2, h3⟩ := param_apply v.1
  rw [norm_eq_of_mem_sphere x.1, ← hv', h0, h1, h3] at hx
  have hv2 := norm_sq_E2 v.1
  have : (‖(v.1 : E2)‖⁻¹ * v.1 0) ^ 2 + (‖(v.1 : E2)‖⁻¹ * v.1 1) ^ 2 = 1 := by
    field_simp
    linarith
  show x.1.1 2 = 0
  rw [← hv']
  nlinarith

/-- The boundary circle of the hemisphere lies on the cylinder. -/
theorem image_boundary_subset : hemisphere '' (𝓡∂ 2).boundary Hemi ⊆ range cylinder := by
  rintro _ ⟨x, hx, rfl⟩
  rw [boundary_hemi] at hx
  have hx2 : x.1.1 2 = 0 := hx
  have hn := norm_sq_E4 x.1.1
  rw [norm_eq_of_mem_sphere x.1, x.2.1, hx2] at hn
  set v : E2 := !₂[x.1.1 0, x.1.1 1] with hv
  have hv2 := norm_sq_E2 v
  have hv0 : v 0 = x.1.1 0 := rfl
  have hv1 : v 1 = x.1.1 1 := rfl
  have hnorm : ‖v‖ = 1 := by
    rw [hv0, hv1] at hv2
    nlinarith [norm_nonneg v]
  refine ⟨⟨v, norm_ne_zero_iff.1 (by rw [hnorm]; exact one_ne_zero)⟩, ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := param_apply v
  refine E4_ext ?_ ?_ ?_ ?_ <;> simp only [cylinder, hemisphere]
  · rw [h0, hnorm, inv_one, one_mul, hv0]
  · rw [h1, hnorm, inv_one, one_mul, hv1]
  · rw [h2, hnorm, hx2, sub_self]
  · rw [h3, x.2.1]

/-- The parametrisation is smooth off the origin. -/
theorem contDiffAt_param {v : E2} (hv : v ≠ 0) : ContDiffAt ℝ ∞ param v := by
  have hn : ContDiffAt ℝ ∞ (fun w : E2 => ‖w‖) v := contDiffAt_norm ℝ hv
  exact ((hn.inv (norm_ne_zero_iff.2 hv)).smul plane.contDiff.contDiffAt).add
    ((hn.sub contDiffAt_const).smul contDiffAt_const)

/-- The map that undoes the parametrisation. -/
def unparam (p : E4) : E2 := (p 2 + 1) • !₂[p 0, p 1]

/-- The parametrisation is undone off the origin. -/
theorem unparam_param {v : E2} (hv : v ≠ 0) : unparam (param v) = v := by
  obtain ⟨h0, h1, h2, -⟩ := param_apply v
  have hne : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  refine E2_ext ?_ ?_ <;> simp [unparam, h0, h1, h2] <;> field_simp

/-- The map that undoes the parametrisation is smooth. -/
theorem contDiff_unparam : ContDiff ℝ ∞ unparam := by
  refine ((contDiff_coord4 2).add contDiff_const).smul (contDiff_euclidean.2 fun i => ?_)
  fin_cases i
  exacts [contDiff_coord4 0, contDiff_coord4 1]

/-- The differential of the parametrisation is injective off the origin. -/
theorem injective_fderiv_param {v : E2} (hv : v ≠ 0) : Injective (fderiv ℝ param v) := by
  have h1 := ((contDiff_unparam.differentiable (by simp)) (param v)).hasFDerivAt.comp v
    ((contDiffAt_param hv).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (unparam ∘ param) (ContinuousLinearMap.id ℝ E2) v :=
    (hasFDerivAt_id v).congr_of_eventuallyEq (by
      filter_upwards [isOpen_compl_singleton.mem_nhds (show v ∈ ({0}ᶜ : Set E2) from hv)] with w hw
      exact unparam_param hw)
  intro u w huw
  have := congrArg (fun D : E2 →L[ℝ] E2 => D u = D w) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, huw, ContinuousLinearMap.id_apply] at this
  simpa using this

/-- The derivative of the cylinder is that of its parametrisation. -/
theorem mfderiv_cylinder (v : punctured) (u : E2) :
    (show E4 from mfderiv (𝓡 2) (𝓡 4) cylinder v u) = fderiv ℝ param v.1 u := by
  have hd : HasMFDerivAt (𝓡 2) (𝓡 4) cylinder v (fderiv ℝ param v.1) := by
    have h2 : HasMFDerivAt (𝓡 2) (𝓡 4) param v.1 (fderiv ℝ param v.1) :=
      ((contDiffAt_param v.2).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
    have h1 : HasMFDerivAt (𝓡 2) (𝓡 2) (Subtype.val : punctured → E2) v
        (ContinuousLinearMap.id ℝ E2) := by
      have h := ((contMDiff_subtype_val (n := 1) (I := 𝓡 2)) v).mdifferentiableAt one_ne_zero
        |>.hasMFDerivAt
      rwa [Manifold.mfderiv_opens_subtype_val punctured v] at h
    exact h2.comp v h1
  rw [hd.mfderiv]
  rfl

/-- The cylinder is smoothly embedded. -/
theorem isSmoothEmbedding_cylinder : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ cylinder := by
  have hs : ContMDiff (𝓡 2) (𝓡 4) ∞ cylinder := fun v =>
    (contDiffAt_param v.2).contMDiffAt.comp v (contMDiff_subtype_val v)
  refine ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) hs fun v a b hab =>
    injective_fderiv_param v.2 ((mfderiv_cylinder v a).symm.trans
      (hab.trans (mfderiv_cylinder v b))), ?_⟩
  refine IsEmbedding.of_comp hs.continuous contDiff_unparam.continuous ?_
  rw [show unparam ∘ cylinder = Subtype.val from funext fun v => unparam_param v.2]
  exact IsEmbedding.subtypeVal

/-- The tangent vectors of the hemisphere at a point are orthogonal to it. -/
theorem inner_mfderiv_hemisphere (x : Hemi) (a : E2) :
    ⟪x.1.1, (show E4 from mfderiv (𝓡∂ 2) (𝓡 4) hemisphere x a)⟫ = 0 := by
  set b := idx x
  have hd : HasFDerivAt (psi b) (fderiv ℝ (psi b) (phi b x.1.1)) (phi b x.1.1) :=
    ((contDiff_psi b).differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 := hd.norm_sq
  have h2 : HasFDerivAt (fun w : E2 => ‖psi b w‖ ^ 2) (0 : E2 →L[ℝ] ℝ) (phi b x.1.1) :=
    (hasFDerivAt_const (1 : ℝ) _).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => by simp [psi_norm])
  have h3 := congrArg (fun D : E2 →L[ℝ] ℝ => D a) (h1.unique h2)
  rw [psi_phi b (norm_eq_of_mem_sphere x.1) x.2.1 (ne_pole_idx x)] at h3
  simp at h3
  have h4 : (show E4 from mfderiv (𝓡∂ 2) (𝓡 4) hemisphere x a) =
      fderiv ℝ (psi b) (phi b x.1.1) a := by
    show mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (fun y : Hemi => (y.1 : E4)) x a = _
    rw [(hasMFDerivAt_val x).mfderiv]
    rfl
  rw [h4]
  exact h3

/-- Along the circle the tangent planes of the hemisphere lie in those of the cylinder. -/
theorem range_mfderiv_hemisphere_subset {x : Hemi} {v : punctured}
    (hxv : hemisphere x = cylinder v) (hx : (𝓡∂ 2).IsBoundaryPoint x) :
    range (fun a => (show E4 from mfderiv (𝓡∂ 2) (𝓡 4) hemisphere x a)) ⊆
      range fun u => (show E4 from mfderiv (𝓡 2) (𝓡 4) cylinder v u) := by
  rintro _ ⟨a, rfl⟩
  set w : E4 := show E4 from mfderiv (𝓡∂ 2) (𝓡 4) hemisphere x a with hw
  set y : E2 := v.1 with hy
  have hne : y ≠ 0 := v.2
  have hxb : x ∈ (𝓡∂ 2).boundary Hemi := hx
  rw [boundary_hemi] at hxb
  have hxv' : x.1.1 = param y := hxv
  obtain ⟨h0, h1, h2, h3⟩ := param_apply y
  have hn : ‖y‖ = 1 := by
    have : param y 2 = 0 := hxv' ▸ hxb
    linarith
  have hrad : y 0 * w 0 + y 1 * w 1 = 0 := by
    have h := inner_mfderiv_hemisphere x a
    rw [← hw, hxv', PiLp.inner_apply, Fin.sum_univ_four] at h
    simp [h0, h1, h2, h3, hn] at h
    linarith
  refine ⟨!₂[w 0 + w 2 * y 0, w 1 + w 2 * y 1], ?_⟩
  have hnd : HasFDerivAt (fun z : E2 => ‖z‖) (innerSL ℝ y) y := by
    have := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (by simp [hne])
    simp [hn] at this
    refine (this.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    · ext z; simp
    · simp
  have hD := (((hasDerivAt_inv (norm_ne_zero_iff.2 hne)).comp_hasFDerivAt y hnd).smul
    plane.hasFDerivAt).add ((hnd.sub_const 1).smul_const (e 2))
  set u : E2 := !₂[w 0 + w 2 * y 0, w 1 + w 2 * y 1] with hu
  have hu0 : u 0 = w 0 + w 2 * y 0 := rfl
  have hu1 : u 1 = w 1 + w 2 * y 1 := rfl
  have hyy : y 0 ^ 2 + y 1 ^ 2 = 1 := by
    have := norm_sq_E2 y
    rw [hn] at this
    linarith
  have hin : innerSL ℝ y u = w 2 := by
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp [hu0, hu1]
    linear_combination hrad + w 2 * hyy
  change (show E4 from mfderiv (𝓡 2) (𝓡 4) cylinder v u) = w
  have hD' : HasFDerivAt param _ y := hD
  rw [mfderiv_cylinder, ← hy, hD'.fderiv]
  have hw3 : w 3 = 0 := mfderiv_hemisphere_three x a
  obtain ⟨p0, p1, p2, p3⟩ := plane_apply u
  obtain ⟨q0, q1, q2, q3⟩ := plane_apply y
  refine E4_ext ?_ ?_ ?_ ?_ <;>
    simp [hn, hin, p0, p1, p2, p3, q0, q1, q2, q3, e, hu0, hu1, hw3]

end SingularInstanton.CylinderComplex
