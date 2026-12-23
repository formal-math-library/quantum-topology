/-
Two surfaces in the equatorial 2-sphere of the 3-sphere, as manifolds modelled on the half-plane.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant

/-!
# The equatorial hemisphere and the equatorial sphere

In the unit sphere `S³` of `ℝ⁴` the closed hemisphere `{x₃ = 0, x₂ ≥ 0}` is a smooth surface whose
boundary is the great circle `{x₂ = x₃ = 0}`, the unknot; `SeifertSurface.Hemisphere` gives its
charts, its smooth embedding, the knot and the signs of the derivatives along the boundary.  The
whole sphere `{x₃ = 0}` is a closed surface; `SeifertSurface.Equator` gives it charts in the open
half-plane and shows that it is smoothly embedded.
-/


namespace SeifertSurface.Hemisphere

/-- Euclidean space of dimension four, in which the 3-sphere is the unit sphere. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The Euclidean plane, on which the surfaces are modelled. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

open scoped Manifold ContDiff InnerProductSpace
open Set Metric Module

noncomputable section

/-- The sign `+1` (pole `e₀`, `b = true`) or `-1` (pole `-e₀`, `b = false`). -/
def sg (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> norm_num [sg]

@[simp] theorem sg_sq (b : Bool) : sg b ^ 2 = 1 := by rw [sq, sg_mul_self]

/-- The standard basis vector `eᵢ` of `ℝ⁴`. -/
def e (i : Fin 4) : E4 := EuclideanSpace.single i 1

/-- The pole `± e₀` of the chart `hchart b`. -/
def pole (b : Bool) : E4 := sg b • e 0

/-- The squared norm of a vector of the plane in coordinates. -/
theorem norm_sq_E2 (w : E2) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]

/-- The squared norm of a vector of `ℝ⁴` in coordinates. -/
theorem norm_sq_E4 (p : E4) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [sq_abs]

/-- Two vectors of the plane agree when their two coordinates agree. -/
theorem E2_ext {v w : E2} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w := by
  ext i; fin_cases i
  exacts [h0, h1]

/-- Two vectors of `ℝ⁴` agree when their four coordinates agree. -/
theorem E4_ext {v w : E4} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) (h3 : v 3 = w 3) :
    v = w := by
  ext i; fin_cases i
  exacts [h0, h1, h2, h3]

/-- The isometric inclusion `(w₀, w₁) ↦ (0, ± w₁, w₀, 0)` of the plane in `(ℝ ∙ pole b)ᗮ`. -/
def J (b : Bool) : E2 →L[ℝ] E4 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (e 2) +
    (sg b • EuclideanSpace.proj (1 : Fin 2)).smulRight (e 1)

/-- The coordinates of `J b w`. -/
theorem J_apply (b : Bool) (w : E2) (i : Fin 4) :
    J b w i = ![0, sg b * w 1, w 0, 0] i := by
  fin_cases i <;> simp [J, e]

/-- `J b` is an isometry. -/
theorem norm_J (b : Bool) (w : E2) : ‖J b w‖ = ‖w‖ := by
  have h : ‖J b w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_E4, norm_sq_E2]; simp only [J_apply]; simp
    nlinarith [sg_mul_self b]
  nlinarith [norm_nonneg (J b w), norm_nonneg w, sq_nonneg (‖J b w‖ - ‖w‖),
    sq_nonneg (‖J b w‖ + ‖w‖)]

/-- The inverse chart: stereographic inverse from `pole b` on the plane `J b`. -/
def psi (b : Bool) (w : E2) : E4 := stereoInvFunAux (pole b) (J b w)

/-- The coordinates of `psi b w`. -/
theorem psi_apply (b : Bool) (w : E2) (i : Fin 4) :
    psi b w i = ![sg b * (‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4), 4 * sg b * w 1 / (‖w‖ ^ 2 + 4),
      4 * w 0 / (‖w‖ ^ 2 + 4), 0] i := by
  have h : psi b w = (‖w‖ ^ 2 + 4)⁻¹ • ((4 : ℝ) • J b w + (‖w‖ ^ 2 - 4) • pole b) := by
    rw [psi, stereoInvFunAux_apply, norm_J]
  rw [h]
  fin_cases i <;> simp [J_apply, pole, e] <;> ring

/-- `psi b w` lies on the unit sphere. -/
theorem psi_norm (b : Bool) (w : E2) : ‖psi b w‖ = 1 := by
  have h : ‖psi b w‖ ^ 2 = 1 := by
    rw [norm_sq_E4]; simp only [psi_apply]
    simp
    have h4 : 0 < ‖w‖ ^ 2 + 4 := by positivity
    have hn := norm_sq_E2 w
    field_simp
    linear_combination (16 - 8 * ‖w‖ ^ 2 + ‖w‖ ^ 4 + 16 * w 1 ^ 2) * sg_sq b - 16 * hn
  nlinarith [norm_nonneg (psi b w)]

/-- `psi b w` is never the pole. -/
theorem psi_ne (b : Bool) (w : E2) : psi b w ≠ pole b := by
  intro h
  have h0 := congrArg (fun p : E4 => p 0) h
  simp only [psi_apply, pole, e] at h0
  simp at h0
  have h4 : 0 < ‖w‖ ^ 2 + 4 := by positivity
  have hs := sg_mul_self b
  field_simp at h0
  nlinarith

/-- The chart: stereographic projection from `pole b`, read on the plane `J b`. -/
def phi (b : Bool) (p : E4) : E2 :=
  WithLp.toLp 2 ![2 * p 2 / (1 - sg b * p 0), 2 * sg b * p 1 / (1 - sg b * p 0)]

/-- `phi b` inverts `psi b`. -/
theorem phi_psi (b : Bool) (w : E2) : phi b (psi b w) = w := by
  have h4 : 0 < ‖w‖ ^ 2 + 4 := by positivity
  have hs := sg_mul_self b
  have hd : 1 - sg b * (sg b * (‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4)) = 8 / (‖w‖ ^ 2 + 4) := by
    field_simp; simp; norm_num
  refine E2_ext ?_ ?_ <;> simp [phi, psi_apply, hd] <;> field_simp
  all_goals rw [← sub_eq_zero]; ring_nf; try simp

/-- A point of the unit sphere in `{x₃ = 0}` other than `pole b` has `1 - sg b * p₀ > 0`. -/
theorem denom_pos (b : Bool) {p : E4} (hp : ‖p‖ = 1) (h3 : p 3 = 0) (hne : p ≠ pole b) :
    0 < 1 - sg b * p 0 := by
  have hn := norm_sq_E4 p
  rw [hp, h3] at hn
  have hs := sg_mul_self b
  have hsq : (sg b * p 0) ^ 2 = p 0 ^ 2 := by rw [mul_pow, sg_sq, one_mul]
  have hle : sg b * p 0 ≤ 1 := by
    nlinarith [sq_nonneg (sg b * p 0 - 1), sq_nonneg (p 1), sq_nonneg (p 2)]
  refine sub_pos.2 (lt_of_le_of_ne hle fun heq => hne ?_)
  have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
  have h2 : p 2 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
  have h0 : p 0 = sg b := by linear_combination sg b * heq - p 0 * hs
  ext i; fin_cases i <;> simp [pole, e, h0, h1, h2, h3]

/-- `psi b` inverts `phi b` on the equatorial 2-sphere minus the pole. -/
theorem psi_phi (b : Bool) {p : E4} (hp : ‖p‖ = 1) (h3 : p 3 = 0) (hne : p ≠ pole b) :
    psi b (phi b p) = p := by
  have hd := denom_pos b hp h3 hne
  have hn := norm_sq_E4 p
  rw [hp, h3] at hn
  have hs := sg_mul_self b
  have hw : ‖phi b p‖ ^ 2 = 4 * (1 + sg b * p 0) / (1 - sg b * p 0) := by
    rw [norm_sq_E2]; simp [phi]; field_simp
    linear_combination (-4) * hn + 4 * (p 1 ^ 2 + p 0 ^ 2) * sg_sq b
  refine E4_ext ?_ ?_ ?_ ?_ <;> simp only [psi_apply, hw] <;> simp [phi, h3] <;> field_simp
  · linear_combination (2 * p 0) * sg_sq b
  · linear_combination (2 * p 1) * sg_sq b
  · ring

/-- `psi b w` lies in the hyperplane `x₃ = 0`. -/
theorem psi_three (b : Bool) (w : E2) : psi b w 3 = 0 := by simp [psi_apply]

/-- The height coordinate `x₂` of `psi b w`. -/
theorem psi_two (b : Bool) (w : E2) : psi b w 2 = 4 * w 0 / (‖w‖ ^ 2 + 4) := by
  simp [psi_apply]

/-- `psi b` is smooth. -/
theorem contDiff_psi (b : Bool) : ContDiff ℝ ∞ (psi b) :=
  contDiff_stereoInvFunAux.comp (J b).contDiff

/-- A coordinate of `ℝ⁴` is smooth. -/
theorem contDiff_coord4 (i : Fin 4) : ContDiff ℝ ∞ fun p : E4 => p i :=
  (contDiff_piLp 2).1 contDiff_id i

/-- `phi b` is smooth away from the pole. -/
theorem contDiffAt_phi (b : Bool) {p : E4} (h : 1 - sg b * p 0 ≠ 0) :
    ContDiffAt ℝ ∞ (phi b) p := by
  have hd : ContDiffAt ℝ ∞ (fun p : E4 => 1 - sg b * p 0) p :=
    (contDiff_const.sub (contDiff_const.mul (contDiff_coord4 0))).contDiffAt
  refine (contDiffAt_piLp 2).2 fun i => ?_
  fin_cases i
  · exact ((contDiff_const.mul (contDiff_coord4 2)).contDiffAt).div hd h
  · exact ((contDiff_const.mul (contDiff_coord4 1)).contDiffAt).div hd h

/-- On the unit sphere, `sg b * p₀ ≤ 1`. -/
theorem sg_mul_le (b : Bool) {p : E4} (hp : ‖p‖ = 1) : sg b * p 0 ≤ 1 := by
  have hn := norm_sq_E4 p
  rw [hp] at hn
  have hsq : (sg b * p 0) ^ 2 = p 0 ^ 2 := by rw [mul_pow, sg_sq, one_mul]
  nlinarith [sq_nonneg (sg b * p 0 - 1), sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]

/-- The closed upper hemisphere `{x₃ = 0, x₂ ≥ 0}` of the equatorial 2-sphere of `(sphere (0 : E4) 1)`. -/
def hemi : Set (sphere (0 : E4) 1) := {p | (p : E4) 3 = 0 ∧ 0 ≤ (p : E4) 2}

/-- The hemisphere as a type. -/
abbrev Hemi : Type := hemi

/-- The chart `hchart b` takes values in the closed half-plane. -/
theorem phi_nonneg (b : Bool) (p : Hemi) : 0 ≤ phi b p.1.1 0 := by
  show 0 ≤ 2 * p.1.1 2 / (1 - sg b * p.1.1 0)
  exact div_nonneg (mul_nonneg zero_le_two p.2.2)
    (sub_nonneg.2 (sg_mul_le b (norm_eq_of_mem_sphere p.1)))

/-- `psi b` is continuous. -/
theorem continuous_psi (b : Bool) : Continuous (psi b) := (contDiff_psi b).continuous

/-- The inverse chart as a map to the hemisphere. -/
def psiH (b : Bool) (w : EuclideanHalfSpace 2) : Hemi :=
  ⟨⟨psi b w.1, mem_sphere_zero_iff_norm.2 (psi_norm b w.1)⟩, psi_three b w.1, by
    rw [psi_two]; exact div_nonneg (mul_nonneg zero_le_four w.2) (by positivity)⟩

/-- `psiH b` is continuous. -/
theorem continuous_psiH (b : Bool) : Continuous (psiH b) :=
  (((continuous_psi b).comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- The chart of the hemisphere on the half-plane: stereographic projection from `pole b`. -/
def hchart (b : Bool) : OpenPartialHomeomorph Hemi (EuclideanHalfSpace 2) where
  toFun p := ⟨phi b p.1.1, phi_nonneg b p⟩
  invFun w := psiH b w
  source := {p | p.1.1 ≠ pole b}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' w _ := psi_ne b w.1
  left_inv' p hp := Subtype.ext (Subtype.ext (psi_phi b (norm_eq_of_mem_sphere p.1) p.2.1 hp))
  right_inv' w _ := Subtype.ext (phi_psi b w.1)
  open_source :=
    isOpen_ne_fun (continuous_subtype_val.comp continuous_subtype_val) continuous_const
  open_target := isOpen_univ
  continuousOn_toFun p hp := by
    have hd := (denom_pos b (norm_eq_of_mem_sphere p.1) p.2.1 hp).ne'
    refine ContinuousAt.continuousWithinAt ?_
    exact ContinuousAt.codRestrict (t := {x : E2 | 0 ≤ x 0}) _
      (ContinuousAt.comp (g := phi b) (f := fun q : Hemi => q.1.1)
        (contDiffAt_phi b hd).continuousAt
        (continuous_subtype_val.comp continuous_subtype_val).continuousAt)
  continuousOn_invFun := (continuous_psiH b).continuousOn

/-- The index of the preferred chart at `p`: pole `e₀` if `p₀ ≤ 0`, pole `-e₀` otherwise. -/
def idx (p : Hemi) : Bool := decide (p.1.1 0 ≤ 0)

/-- A point of the hemisphere is not the pole of its preferred chart. -/
theorem ne_pole_idx (p : Hemi) : p.1.1 ≠ pole (idx p) := by
  intro h
  have h0 := congrArg (fun q : E4 => q 0) h
  by_cases hp : p.1.1 0 ≤ 0
  · simp [pole, e, idx, hp, sg] at h0; linarith
  · simp [pole, e, idx, hp, sg] at h0; linarith

/-- The two-chart atlas `hchart true`, `hchart false` of the hemisphere on the half-plane. -/
@[implicit_reducible] def hemiChartedSpace : ChartedSpace (EuclideanHalfSpace 2) Hemi where
  atlas := range hchart
  chartAt p := hchart (idx p)
  mem_chart_source p := ne_pole_idx p
  chart_mem_atlas p := ⟨idx p, rfl⟩

local instance : ChartedSpace (EuclideanHalfSpace 2) Hemi := hemiChartedSpace

/-- On the closed half-plane, the inverse of the model `𝓡∂ 2` is the identity. -/
theorem symm_val {w : E2} (hw : 0 ≤ w 0) : ((𝓡∂ 2).symm w).1 = w :=
  (𝓡∂ 2).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hw)

/-- The hemisphere is a smooth surface with boundary: transitions are stereographic transitions. -/
theorem hemiIsManifold : IsManifold (𝓡∂ 2) ∞ Hemi := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨b, rfl⟩ ⟨b', rfl⟩ v ⟨hv, hvr⟩
  rw [OpenPartialHomeomorph.trans_source] at hv
  have hv0 : 0 ≤ v 0 := by rwa [range_modelWithCornersEuclideanHalfSpace] at hvr
  have hne : psi b v ≠ pole b' := by
    have h := hv.2
    rw [← symm_val hv0]
    exact h
  have hd : 1 - sg b' * psi b v 0 ≠ 0 :=
    (denom_pos b' (psi_norm b v) (psi_three b v) hne).ne'
  have key : ContDiffAt ℝ ∞ (fun w => phi b' (psi b w)) v :=
    (contDiffAt_phi b' hd).comp v (contDiff_psi b).contDiffAt
  refine key.contDiffWithinAt.congr (fun w hw => ?_) ?_
  · have hw0 : 0 ≤ w 0 := by have := hw.2; rwa [range_modelWithCornersEuclideanHalfSpace] at this
    show phi b' (psi b ((𝓡∂ 2).symm w).1) = _
    rw [symm_val hw0]
  · show phi b' (psi b ((𝓡∂ 2).symm v).1) = _
    rw [symm_val hv0]

local instance : IsManifold (𝓡∂ 2) ∞ Hemi := hemiIsManifold

/-- The hemisphere is closed in `(sphere (0 : E4) 1)`. -/
theorem isClosed_hemi : IsClosed hemi :=
  (isClosed_eq ((PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val) continuous_const).inter
    (isClosed_le continuous_const ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val))

/-- The hemisphere is compact. -/
theorem hemiCompactSpace : CompactSpace Hemi := isCompact_iff_compactSpace.1 isClosed_hemi.isCompact

local instance : CompactSpace Hemi := hemiCompactSpace

/-- The denominator of the preferred chart at `p` does not vanish. -/
theorem denom_ne (p : Hemi) : 1 - sg (idx p) * p.1.1 0 ≠ 0 :=
  (denom_pos (idx p) (norm_eq_of_mem_sphere p.1) p.2.1 (ne_pole_idx p)).ne'

/-- The boundary of the hemisphere is the great circle `{x₂ = x₃ = 0}`. -/
theorem boundary_hemi : (𝓡∂ 2).boundary Hemi = {p | p.1.1 2 = 0} := by
  ext p
  show (𝓡∂ 2).IsBoundaryPoint p ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  show 0 = 2 * p.1.1 2 / (1 - sg (idx p) * p.1.1 0) ↔ p.1.1 2 = 0
  rw [eq_comm, div_eq_zero_iff, mul_eq_zero]
  simp [denom_ne p]

/-- Every point of the hemisphere is joined to the boundary circle. -/
theorem exists_boundary_mem_connectedComponent (x : Hemi) :
    ∃ y ∈ connectedComponent x, y ∈ (𝓡∂ 2).boundary Hemi := by
  set b := idx x
  set w := phi b x.1.1
  have hw : 0 ≤ w 0 := phi_nonneg b x
  let c : ℝ → EuclideanHalfSpace 2 := fun s => ⟨WithLp.toLp 2 ![s ^ 2 * w 0, w 1],
    mul_nonneg (sq_nonneg s) hw⟩
  have hc : Continuous c := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact (continuous_pow 2).mul continuous_const
    · exact continuous_const
  let γ := fun s => psiH b (c s)
  have hγ : Continuous γ := (continuous_psiH b).comp hc
  have h1 : γ 1 = x := by
    have hc1 : (c 1).1 = w := E2_ext (by simp [c]) (by simp [c])
    apply Subtype.ext; apply Subtype.ext
    show psi b (c 1).1 = x.1.1
    rw [hc1]
    exact psi_phi b (norm_eq_of_mem_sphere x.1) x.2.1 (ne_pole_idx x)
  refine ⟨γ 0, ?_, ?_⟩
  · rw [← h1]
    exact (isPreconnected_range hγ).subset_connectedComponent (mem_range_self 1)
      (mem_range_self 0)
  · rw [boundary_hemi]
    show psi b (c 0).1 2 = 0
    rw [psi_two]
    simp [c]

/-- The pole is a unit vector. -/
theorem norm_pole (b : Bool) : ‖pole b‖ = 1 := by
  have h : ‖pole b‖ ^ 2 = 1 := by rw [norm_sq_E4]; simp [pole, e]
  nlinarith [norm_nonneg (pole b)]

/-- The pole is orthogonal to the plane `J b`. -/
theorem inner_pole_J (b : Bool) (w : E2) : ⟪pole b, J b w⟫_ℝ = 0 := by
  simp [pole, e, inner_smul_left, EuclideanSpace.inner_single_left, J_apply]

/-- The inclusion of the hemisphere in `(sphere (0 : E4) 1)` is an immersion: in the chart `hchart b` and the
stereographic chart of `(sphere (0 : E4) 1)` from the same pole it is the linear map `J b`. -/
theorem isImmersion_val : Manifold.IsImmersion (𝓡∂ 2) (𝓡 3) ∞ (fun p : Hemi => p.1) := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, fun x => ?_⟩
  set b := idx x
  let q : (sphere (0 : E4) 1) := ⟨pole b, mem_sphere_zero_iff_norm.2 (norm_pole b)⟩
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
    (ne_zero_of_mem_unit_sphere q)).repr
  have hmem : ∀ w : E2, J b w ∈ (ℝ ∙ (q : E4))ᗮ := fun w =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.2 (inner_pole_J b w)
  let Jr : E2 →ₗ[ℝ] (ℝ ∙ (q : E4))ᗮ := LinearMap.codRestrict _ (J b).toLinearMap hmem
  let L : E2 →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := U.toLinearEquiv.toLinearMap ∘ₗ Jr
  have hLinj : Function.Injective L := by
    intro a c hac
    have h1 : Jr a = Jr c := U.injective hac
    have h2 : J b (a - c) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h1
    have h3 : ‖a - c‖ = 0 := by rw [← norm_J b, h2, norm_zero]
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  have key : ∀ w : EuclideanHalfSpace 2,
      stereographic' 3 q (psiH b w).1 = L w.1 := by
    intro w
    have hpt : (psiH b w).1 = stereoInvFun (norm_eq_of_mem_sphere q) (Jr w.1) := by
      apply Subtype.ext
      rw [stereoInvFun_apply]
      rfl
    rw [hpt]
    change U (stereographic (norm_eq_of_mem_sphere q) _) = _
    have hr := stereo_right_inv (norm_eq_of_mem_sphere q) (Jr w.1)
    rw [stereoToFun_apply, innerSL_apply_apply] at hr
    rw [stereographic_apply, hr]
    rfl
  let F := (LinearMap.range L)ᗮ
  have hc : IsCompl (LinearMap.range L) F := Submodule.isCompl_orthogonal _
  let eqv : (E2 × F) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (((LinearEquiv.ofInjective L hLinj).prodCongr (LinearEquiv.refl ℝ F)).trans
      (Submodule.prodEquivOfIsCompl _ _ hc)).toContinuousLinearEquiv
  have hF : finrank ℝ F = finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
    show finrank ℝ (LinearMap.range L)ᗮ = _
    have h1 := Submodule.finrank_add_finrank_orthogonal (LinearMap.range L)
    rw [LinearMap.finrank_range_of_inj hLinj] at h1
    simp only [finrank_euclideanSpace_fin] at h1 ⊢
    omega
  have hxq : x.1 ∈ (stereographic' 3 q).source := by
    rw [stereographic'_source]
    exact fun h => ne_pole_idx x (congrArg Subtype.val h)
  have himm : Manifold.IsImmersionAtOfComplement F (𝓡∂ 2) (𝓡 3) ∞ (fun p : Hemi => p.1) x := by
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
      continuous_subtype_val.continuousAt eqv (chartAt _ x) (stereographic' 3 q)
      (mem_chart_source _ x) hxq (IsManifold.chart_mem_maximalAtlas x)
      (IsManifold.subset_maximalAtlas ⟨q, rfl⟩) ?_
    intro u hu
    rw [OpenPartialHomeomorph.extend_target] at hu
    have hu0 : 0 ≤ u 0 := by have := hu.2; rwa [range_modelWithCornersEuclideanHalfSpace] at this
    have hsymm : (𝓡∂ 2).symm u = ⟨u, hu0⟩ := Subtype.ext (symm_val hu0)
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe, id]
    rw [hsymm]
    change stereographic' 3 q (psiH b ⟨u, hu0⟩).1 = _
    rw [key]
    simp [eqv, Submodule.coe_prodEquivOfIsCompl']
  exact himm.trans_F (ContinuousLinearEquiv.ofFinrankEq hF)

/-- The determinant of the frame (position, `e₃`, `v`, velocity) at `(c, s, 0, 0)` is
`-v₂ (c² + s²)`. -/
theorem det_frame (c s v0 v1 v2 v3 : ℝ) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      ![WithLp.toLp 2 ![c, s, 0, 0], e 3, WithLp.toLp 2 ![v0, v1, v2, v3],
        WithLp.toLp 2 ![-s, c, 0, 0]] = -v2 * (c ^ 2 + s ^ 2) := by
  rw [Basis.det_apply, Matrix.det_succ_column_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_column_zero, Basis.toMatrix_apply, e,
    Fin.succAbove, Matrix.submatrix]
  ring

/-- The derivative of the inclusion of the hemisphere, read in the chart at `x`. -/
theorem hasMFDerivAt_val (x : Hemi) :
    HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, E4) (fun y : Hemi => (y.1 : E4)) x
      (fderiv ℝ (psi (idx x)) (phi (idx x) x.1.1)) := by
  set b := idx x
  have hd : HasFDerivAt (psi b) (fderiv ℝ (psi b) (phi b x.1.1)) (phi b x.1.1) :=
    ((contDiff_psi b).differentiable (by simp)).differentiableAt.hasFDerivAt
  refine ⟨(continuous_subtype_val.comp continuous_subtype_val).continuousAt, ?_⟩
  have hx : extChartAt (𝓡∂ 2) x x = phi b x.1.1 := rfl
  rw [hx]
  refine hd.hasFDerivWithinAt.congr (fun w hw => ?_) ?_
  · have hw0 : 0 ≤ w 0 := by rwa [range_modelWithCornersEuclideanHalfSpace] at hw
    show psi b ((𝓡∂ 2).symm w).1 = psi b w
    rw [symm_val hw0]
  · show psi b ((𝓡∂ 2).symm (phi b x.1.1)).1 = psi b (phi b x.1.1)
    rw [symm_val (phi_nonneg b x)]

/-- The derivative of the inclusion of the hemisphere has no `x₃` component. -/
theorem mfderiv_val_three (x : Hemi) (v : E2) :
    WithLp.ofLp (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (fun y : Hemi => (y.1 : E4)) x v) 3 = 0 := by
  rw [(hasMFDerivAt_val x).mfderiv]
  set b := idx x
  have hd : HasFDerivAt (psi b) (fderiv ℝ (psi b) (phi b x.1.1)) (phi b x.1.1) :=
    ((contDiff_psi b).differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 := (EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).hasFDerivAt.comp _ hd
  have h2 : HasFDerivAt (fun w => psi b w 3) (0 : E2 →L[ℝ] ℝ) (phi b x.1.1) := by
    simp only [psi_three]; exact hasFDerivAt_const _ _
  have := congrArg (fun D : E2 →L[ℝ] ℝ => D v) (h1.unique h2)
  simp at this
  exact this

/-- At a boundary point, the outward vector `-e₀` of the chart goes down in `x₂`. -/
theorem mfderiv_val_two_neg (x : Hemi) (hx : x.1.1 2 = 0) :
    WithLp.ofLp (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (fun y : Hemi => (y.1 : E4)) x
      (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 2 < 0 := by
  rw [(hasMFDerivAt_val x).mfderiv]
  set b := idx x
  set w := phi b x.1.1
  have hw0 : w 0 = 0 := by
    show 2 * x.1.1 2 / (1 - sg b * x.1.1 0) = 0
    rw [hx]; simp
  have hd : HasFDerivAt (psi b) (fderiv ℝ (psi b) w) w :=
    ((contDiff_psi b).differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 := (EuclideanSpace.proj (2 : Fin 4) : E4 →L[ℝ] ℝ).hasFDerivAt.comp _ hd
  have hpos : ‖w‖ ^ 2 + 4 ≠ 0 := by positivity
  have hq : DifferentiableAt ℝ (fun u : E2 => (‖u‖ ^ 2 + 4)⁻¹) w :=
    (((contDiff_norm_sq ℝ (n := ∞)).add contDiff_const).differentiable (by simp) w).inv hpos
  have hc : HasFDerivAt (fun u : E2 => 4 * u 0)
      ((4 : ℝ) • (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ)) w :=
    (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt.const_mul 4
  have h2 := hc.mul hq.hasFDerivAt
  have h2' : HasFDerivAt (fun u => psi b u 2)
      ((4 * w 0) • fderiv ℝ (fun u : E2 => (‖u‖ ^ 2 + 4)⁻¹) w +
        (‖w‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ)) w := by
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
    simp only [Pi.mul_apply]
    rw [psi_two, div_eq_mul_inv]
  have := congrArg (fun D : E2 →L[ℝ] ℝ => D (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
    (h1.unique h2')
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, hw0] at this
  have hv : ((fderiv ℝ (psi b) w) (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).ofLp 2 < 0 := by
    simp only [EuclideanSpace.proj, PiLp.proj_apply] at this
    rw [this]
    simp
    positivity
  exact hv

/-- The isometric inclusion `ℂ → ℝ⁴`, `z ↦ (re z, im z, 0, 0)`. -/
def jL : ℂ →ₗ[ℝ] E4 := Complex.reLm.smulRight (e 0) + Complex.imLm.smulRight (e 1)

/-- `jL` preserves the inner product. -/
theorem jL_inner (z w : ℂ) : ⟪jL z, jL w⟫_ℝ = ⟪z, w⟫_ℝ := by
  simp [jL, e, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_left, Complex.inner]

/-- The great circle `z ↦ (re z, im z, 0, 0)` of `(sphere (0 : E4) 1)`: the unknot. -/
def knot (z : Circle) : (sphere (0 : E4) 1) :=
  ⟨jL.isometryOfInner jL_inner z, by
    rw [mem_sphere_zero_iff_norm, LinearIsometry.norm_map]; exact Circle.norm_coe z⟩

/-- The coordinates of `knot z`. -/
theorem knot_apply (z : Circle) :
    (knot z : E4) = WithLp.toLp 2 ![(z : ℂ).re, (z : ℂ).im, 0, 0] := by
  refine E4_ext ?_ ?_ ?_ ?_ <;> simp [knot, jL, e]

/-- The great circle `knot` is a smooth embedding: in the stereographic charts of `Circle` and
`(sphere (0 : E4) 1)` it is a linear injection `ℝ¹ → ℝ³`. -/
theorem isSmoothEmbedding_knot : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ knot := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let jI : ℂ →ₗᵢ[ℝ] E4 := jL.isometryOfInner jL_inner
  have kn_cont : Continuous knot := (jI.continuous.comp continuous_subtype_val).subtype_mk _
  have kn_inj : Function.Injective knot := by
    intro a b hab
    exact Subtype.ext (jI.injective (congrArg Subtype.val hab))
  refine ⟨?_, (kn_cont.isClosedEmbedding kn_inj).isEmbedding⟩
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, fun x => ?_⟩
  let p : sphere (0 : ℂ) 1 := -(x : sphere (0 : ℂ) 1)
  let q : (sphere (0 : E4) 1) := -(knot x)
  have hq : (q : E4) = jI (p : ℂ) := by
    simp [p, q, knot, jI]
  let U₁ := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 1
    (ne_zero_of_mem_unit_sphere p)).repr
  let U₃ := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
    (ne_zero_of_mem_unit_sphere q)).repr
  have hmem : ∀ w : (ℝ ∙ (p : ℂ))ᗮ, jI w ∈ (ℝ ∙ (q : E4))ᗮ := by
    intro w
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hq, jI.inner_map_map]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).1 w.2
  let Jr : (ℝ ∙ (p : ℂ))ᗮ →ₗ[ℝ] (ℝ ∙ (q : E4))ᗮ :=
    LinearMap.codRestrict _ (jI.toLinearMap ∘ₗ Submodule.subtype _) hmem
  let L : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    U₃.toLinearEquiv.toLinearMap ∘ₗ Jr ∘ₗ U₁.symm.toLinearEquiv.toLinearMap
  have hLinj : Function.Injective L := by
    intro a b hab
    have h1 := U₃.injective hab
    have h2 : (jI (U₁.symm a : ℂ)) = jI (U₁.symm b : ℂ) := congrArg Subtype.val h1
    exact U₁.symm.injective (Subtype.ext (jI.injective h2))
  have hpt : ∀ u, knot ((chartAt (EuclideanSpace ℝ (Fin 1)) x).symm u) =
      stereoInvFun (norm_eq_of_mem_sphere q) (Jr (U₁.symm u)) := by
    intro u
    apply Subtype.ext
    have he := stereographic'_symm_apply (n := 1) p u
    simp only [knot, stereoInvFun_apply]
    change jI ((stereographic' 1 p).symm u : ℂ) = _
    rw [he]
    have hJ : ∀ w, (Jr w : E4) = jI (w : ℂ) := fun w => rfl
    have hn : ∀ w, ‖Jr w‖ = ‖(w : ℂ)‖ := fun w => by
      show ‖(Jr w : E4)‖ = ‖(w : ℂ)‖
      rw [hJ, jI.norm_map]
    simp only [map_add, map_smul, hJ, hq, hn]
    rw [smul_add, smul_smul, smul_smul]
  have key : ∀ u, (chartAt (EuclideanSpace ℝ (Fin 3)) (knot x))
      (knot ((chartAt (EuclideanSpace ℝ (Fin 1)) x).symm u)) = L u := by
    intro u
    rw [hpt]
    change U₃ (stereographic (norm_eq_of_mem_sphere q) _) = _
    have hr := stereo_right_inv (norm_eq_of_mem_sphere q) (Jr (U₁.symm u))
    rw [stereoToFun_apply, innerSL_apply_apply] at hr
    rw [stereographic_apply, hr]
    rfl
  let F := (LinearMap.range L)ᗮ
  have hc : IsCompl (LinearMap.range L) F := Submodule.isCompl_orthogonal _
  let eqv : (EuclideanSpace ℝ (Fin 1) × F) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (((LinearEquiv.ofInjective L hLinj).prodCongr (LinearEquiv.refl ℝ F)).trans
      (Submodule.prodEquivOfIsCompl _ _ hc)).toContinuousLinearEquiv
  have hF : finrank ℝ F = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    show finrank ℝ (LinearMap.range L)ᗮ = _
    have h1 := Submodule.finrank_add_finrank_orthogonal (LinearMap.range L)
    rw [LinearMap.finrank_range_of_inj hLinj] at h1
    simp only [finrank_euclideanSpace_fin] at h1 ⊢
    omega
  have himm : Manifold.IsImmersionAtOfComplement F (𝓡 1) (𝓡 3) ∞ knot x := by
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt kn_cont.continuousAt eqv
      (chartAt _ x) (chartAt _ (knot x)) (mem_chart_source _ x) (mem_chart_source _ _)
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas _) ?_
    intro u _
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id]
    rw [key]
    simp [eqv, Submodule.coe_prodEquivOfIsCompl']
  exact himm.trans_F (ContinuousLinearEquiv.ofFinrankEq hF)

/-- `knot (exp t) = (cos t, sin t, 0, 0)`. -/
theorem knot_exp (t : ℝ) :
    (knot (Circle.exp t) : E4) = WithLp.toLp 2 ![Real.cos t, Real.sin t, 0, 0] := by
  rw [knot_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The velocity of `t ↦ knot (exp t)` is `(-sin t, cos t, 0, 0)`. -/
theorem deriv_knot_exp (t : ℝ) :
    deriv (fun s : ℝ => (knot (Circle.exp s) : E4)) t =
      WithLp.toLp 2 ![-Real.sin t, Real.cos t, 0, 0] := by
  have hf : (fun s : ℝ => (knot (Circle.exp s) : E4)) =
      fun s => Real.cos s • e 0 + Real.sin s • e 1 := by
    funext s
    rw [knot_exp]
    refine E4_ext ?_ ?_ ?_ ?_ <;> simp [e]
  have hd : HasDerivAt (fun s : ℝ => Real.cos s • e 0 + Real.sin s • e 1)
      ((-Real.sin t) • e 0 + Real.cos t • e 1) t :=
    ((Real.hasDerivAt_cos t).smul_const (e 0)).add ((Real.hasDerivAt_sin t).smul_const (e 1))
  rw [hf, hd.deriv]
  refine E4_ext ?_ ?_ ?_ ?_ <;> simp [e]

/-- The boundary circle of the hemisphere is the image of `knot`. -/
theorem image_boundary_hemi :
    (fun p : Hemi => p.1) '' (𝓡∂ 2).boundary Hemi = range knot := by
  rw [boundary_hemi]
  ext y
  constructor
  · rintro ⟨p, hp2, rfl⟩
    have hp2' : p.1.1 2 = 0 := hp2
    have hn := norm_sq_E4 p.1.1
    rw [norm_eq_of_mem_sphere p.1, hp2', p.2.1] at hn
    have hz : (⟨p.1.1 0, p.1.1 1⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
      linear_combination -hn
    let z : Circle := ⟨⟨p.1.1 0, p.1.1 1⟩, hz⟩
    refine ⟨z, Subtype.ext ?_⟩
    show (knot z : E4) = p.1.1
    rw [knot_apply]
    exact E4_ext rfl rfl hp2'.symm p.2.1.symm
  · rintro ⟨z, rfl⟩
    refine ⟨⟨knot z, ?_, ?_⟩, ?_, rfl⟩ <;> simp [knot_apply]

/-- A point of the hemisphere, given by its coordinates in `ℝ⁴`. -/
def ofCoords (v : E4) (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1) (h3 : v 3 = 0)
    (h2 : 0 ≤ v 2) : Hemi :=
  ⟨⟨v, mem_sphere_zero_iff_norm.2 (by
    have h := norm_sq_E4 v
    rw [hv] at h
    nlinarith [norm_nonneg v])⟩, h3, h2⟩

/-- The boundary point `(1, 0, 0, 0)`, the knot at `t = 0`. -/
def ptOne : Hemi := ofCoords (WithLp.toLp 2 ![1, 0, 0, 0]) (by simp) (by simp) (by simp)

end

end SeifertSurface.Hemisphere

namespace SeifertSurface.Equator

open scoped Manifold ContDiff InnerProductSpace
open Set Metric Module SeifertSurface.Hemisphere

noncomputable section

/-- The equatorial 2-sphere `{x₃ = 0}` of the 3-sphere. -/
def equator : Set (sphere (0 : E4) 1) := {p | (p : E4) 3 = 0}

/-- The equatorial 2-sphere as a type. -/
abbrev Sphere2 : Type := equator

/-- The translation `(3, 0)` that moves the disc of radius `3` into the right half-plane. -/
def shift : E2 := EuclideanSpace.single 0 3

/-- The inverse chart of the sphere: stereographic inverse after undoing the translation. -/
def psiS (b : Bool) (v : EuclideanHalfSpace 2) : Sphere2 :=
  ⟨⟨psi b (v.1 - shift), mem_sphere_zero_iff_norm.2 (psi_norm b _)⟩, psi_three b _⟩

/-- The chart of the sphere in the open half-plane: stereographic projection from `pole b`,
translated, on the points it sends into the open half-plane. -/
def schart (b : Bool) : OpenPartialHomeomorph Sphere2 (EuclideanHalfSpace 2) where
  toFun p := ⟨WithLp.toLp 2 ![max (phi b p.1.1 0 + 3) 0, phi b p.1.1 1], le_max_right _ _⟩
  invFun := psiS b
  source := {p | 0 < 1 - sg b * p.1.1 0 ∧ 0 < 2 * p.1.1 2 + 3 * (1 - sg b * p.1.1 0)}
  target := {v | 0 < v.1 0}
  map_source' p hp := by
    obtain ⟨hd, hp⟩ := hp
    show 0 < max (phi b p.1.1 0 + 3) 0
    refine lt_max_iff.2 (Or.inl ?_)
    show 0 < 2 * p.1.1 2 / (1 - sg b * p.1.1 0) + 3
    rw [div_add' _ _ _ hd.ne']
    exact div_pos hp hd
  map_target' v hv := by
    have hd := denom_pos b (psi_norm b (v.1 - shift)) (psi_three b _) (psi_ne b _)
    refine ⟨hd, ?_⟩
    have h0 : phi b (psi b (v.1 - shift)) 0 = v.1 0 - 3 := by
      rw [phi_psi]; simp [shift]
    have h1 : 2 * psi b (v.1 - shift) 2 =
        (v.1 0 - 3) * (1 - sg b * psi b (v.1 - shift) 0) := by
      rw [← h0]
      exact (div_mul_cancel₀ _ hd.ne').symm
    show 0 < 2 * psi b (v.1 - shift) 2 + 3 * (1 - sg b * psi b (v.1 - shift) 0)
    rw [h1]
    have hv' : 0 < v.1 0 := hv
    nlinarith [mul_pos hv' hd]
  left_inv' p hp := by
    obtain ⟨hd, hp⟩ := hp
    have hne : p.1.1 ≠ pole b := by
      intro h
      have hs := sg_mul_self b
      rw [h] at hd
      simp [pole, e, hs] at hd
    have hnn : 0 ≤ phi b p.1.1 0 + 3 := by
      show 0 ≤ 2 * p.1.1 2 / (1 - sg b * p.1.1 0) + 3
      rw [div_add' _ _ _ hd.ne']
      exact (div_pos hp hd).le
    have hw : WithLp.toLp 2 ![max (phi b p.1.1 0 + 3) 0, phi b p.1.1 1] - shift = phi b p.1.1 :=
      E2_ext (by simp [shift, max_eq_left hnn]) (by simp [shift])
    apply Subtype.ext; apply Subtype.ext
    show psi b (WithLp.toLp 2 ![max (phi b p.1.1 0 + 3) 0, phi b p.1.1 1] - shift) = p.1.1
    rw [hw]
    exact psi_phi b (norm_eq_of_mem_sphere p.1) p.2 hne
  right_inv' v hv := by
    apply Subtype.ext
    show WithLp.toLp 2 ![max (phi b (psi b (v.1 - shift)) 0 + 3) 0,
      phi b (psi b (v.1 - shift)) 1] = v.1
    rw [phi_psi]
    have hv' : 0 < v.1 0 := hv
    exact E2_ext (by simp [shift, hv'.le]) (by simp [shift])
  open_source := by
    have hc : ∀ i : Fin 4, Continuous fun p : Sphere2 => p.1.1 i := fun i =>
      (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (isOpen_lt continuous_const (continuous_const.sub (continuous_const.mul (hc 0)))).inter
      (isOpen_lt continuous_const ((continuous_const.mul (hc 2)).add
        (continuous_const.mul (continuous_const.sub (continuous_const.mul (hc 0))))))
  open_target :=
    isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  continuousOn_toFun p hp := by
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.codRestrict (t := {x : E2 | 0 ≤ x 0}) _ ?_
    have h := ContinuousAt.comp (g := phi b) (f := fun q : Sphere2 => q.1.1)
      (contDiffAt_phi b hp.1.ne').continuousAt
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt (x := p)
    refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
    fin_cases i
    · exact (((PiLp.continuous_apply 2 _ 0).continuousAt.comp h).add continuousAt_const).max
        continuousAt_const
    · exact (PiLp.continuous_apply 2 _ 1).continuousAt.comp h
  continuousOn_invFun :=
    ((((continuous_psi b).comp (continuous_subtype_val.sub continuous_const)).subtype_mk
      _).subtype_mk _).continuousOn

/-- The index of the preferred chart at `p`: pole `e₀` if `p₀ ≤ 0`, pole `-e₀` otherwise. -/
def idxS (p : Sphere2) : Bool := decide (p.1.1 0 ≤ 0)

/-- Every point lies in the source of its preferred chart. -/
theorem mem_source_idxS (p : Sphere2) : p ∈ (schart (idxS p)).source := by
  have hd : 1 ≤ 1 - sg (idxS p) * p.1.1 0 := by
    by_cases hp : p.1.1 0 ≤ 0
    · simp [idxS, hp, sg]
      try linarith
    · simp [idxS, hp, sg]
      try linarith
  have hn := norm_sq_E4 p.1.1
  rw [norm_eq_of_mem_sphere p.1] at hn
  have h2 : -1 ≤ p.1.1 2 := by
    nlinarith [sq_nonneg (p.1.1 0), sq_nonneg (p.1.1 1), sq_nonneg (p.1.1 3),
      sq_nonneg (p.1.1 2 + 1)]
  exact ⟨by linarith, by linarith⟩

/-- The atlas of the equatorial sphere on the half-plane. -/
@[implicit_reducible] def sphereChartedSpace : ChartedSpace (EuclideanHalfSpace 2) Sphere2 where
  atlas := range schart
  chartAt p := schart (idxS p)
  mem_chart_source := mem_source_idxS
  chart_mem_atlas p := ⟨idxS p, rfl⟩

local instance : ChartedSpace (EuclideanHalfSpace 2) Sphere2 := sphereChartedSpace

/-- The equatorial sphere is a smooth surface. -/
theorem sphereIsManifold : IsManifold (𝓡∂ 2) ∞ Sphere2 := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨b, rfl⟩ ⟨b', rfl⟩ v ⟨hv, hvr⟩
  rw [OpenPartialHomeomorph.trans_source] at hv
  have hv0 : 0 ≤ v 0 := by rwa [range_modelWithCornersEuclideanHalfSpace] at hvr
  have hmem := hv.2
  have hd : 0 < 1 - sg b' * psi b (v - shift) 0 := by
    have h := hmem.1
    rw [← symm_val hv0]
    exact h
  have hpos : 0 < phi b' (psi b (v - shift)) 0 + 3 := by
    have h : 0 < 2 * psi b (((𝓡∂ 2).symm v).1 - shift) 2 +
        3 * (1 - sg b' * psi b (((𝓡∂ 2).symm v).1 - shift) 0) := hmem.2
    rw [symm_val hv0] at h
    show 0 < 2 * psi b (v - shift) 2 / (1 - sg b' * psi b (v - shift) 0) + 3
    rw [div_add' _ _ _ hd.ne']
    exact div_pos h hd
  have hk : ContDiffAt ℝ ∞ (fun w => phi b' (psi b (w - shift))) v :=
    ContDiffAt.comp (g := phi b') (f := fun w => psi b (w - shift)) v (contDiffAt_phi b' hd.ne')
      ((contDiff_psi b).comp (contDiff_id.sub contDiff_const)).contDiffAt
  have key : ContDiffAt ℝ ∞ (fun w => phi b' (psi b (w - shift)) + shift) v :=
    hk.add contDiffAt_const
  have hev : (fun w => (WithLp.toLp 2 ![max (phi b' (psi b (w - shift)) 0 + 3) 0,
      phi b' (psi b (w - shift)) 1] : E2)) =ᶠ[nhds v]
      fun w => phi b' (psi b (w - shift)) + shift := by
    have hc : ContinuousAt (fun w => phi b' (psi b (w - shift)) 0 + 3) v :=
      ((PiLp.continuous_apply 2 _ 0).continuousAt.comp hk.continuousAt).add continuousAt_const
    filter_upwards [hc.preimage_mem_nhds (Ioi_mem_nhds hpos)] with w hw
    have hw' : 0 < phi b' (psi b (w - shift)) 0 + 3 := hw
    refine E2_ext ?_ (by simp [shift])
    show max (phi b' (psi b (w - shift)) 0 + 3) 0 = phi b' (psi b (w - shift)) 0 + shift 0
    rw [max_eq_left hw'.le]
    simp [shift]
  refine (key.congr_of_eventuallyEq hev).contDiffWithinAt.congr (fun w hw => ?_) ?_
  · have hw0 : 0 ≤ w 0 := by have := hw.2; rwa [range_modelWithCornersEuclideanHalfSpace] at this
    show WithLp.toLp 2 ![max (phi b' (psi b (((𝓡∂ 2).symm w).1 - shift)) 0 + 3) 0,
      phi b' (psi b (((𝓡∂ 2).symm w).1 - shift)) 1] = _
    rw [symm_val hw0]
  · show WithLp.toLp 2 ![max (phi b' (psi b (((𝓡∂ 2).symm v).1 - shift)) 0 + 3) 0,
      phi b' (psi b (((𝓡∂ 2).symm v).1 - shift)) 1] = _
    rw [symm_val hv0]

local instance : IsManifold (𝓡∂ 2) ∞ Sphere2 := sphereIsManifold

/-- The equatorial sphere is compact. -/
theorem sphereCompactSpace : CompactSpace Sphere2 :=
  isCompact_iff_compactSpace.1
    (isClosed_eq ((PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val)
      continuous_const).isCompact

/-- The equatorial sphere has no boundary. -/
theorem boundary_sphere : (𝓡∂ 2).boundary Sphere2 = ∅ := by
  ext p
  simp only [mem_empty_iff_false, iff_false]
  show ¬ (𝓡∂ 2).IsBoundaryPoint p
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  intro h
  have h' : (0 : ℝ) = max (phi (idxS p) p.1.1 0 + 3) 0 := h
  have hpos : 0 < max (phi (idxS p) p.1.1 0 + 3) 0 :=
    (schart (idxS p)).map_source (mem_source_idxS p)
  linarith

/-- The inclusion of the equatorial sphere in the 3-sphere is an immersion: in the chart
`schart b` and the stereographic chart of `(sphere (0 : E4) 1)` from the same pole, translated, it is linear. -/
theorem isImmersion_val : Manifold.IsImmersion (𝓡∂ 2) (𝓡 3) ∞ (fun p : Sphere2 => p.1) := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨EuclideanSpace ℝ (Fin 1), inferInstance, inferInstance, fun x => ?_⟩
  set b := idxS x
  let q : (sphere (0 : E4) 1) := ⟨pole b, mem_sphere_zero_iff_norm.2 (norm_pole b)⟩
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
    (ne_zero_of_mem_unit_sphere q)).repr
  have hmem : ∀ w : E2, J b w ∈ (ℝ ∙ (q : E4))ᗮ := fun w =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.2 (inner_pole_J b w)
  let Jr : E2 →ₗ[ℝ] (ℝ ∙ (q : E4))ᗮ := LinearMap.codRestrict _ (J b).toLinearMap hmem
  let L : E2 →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := U.toLinearEquiv.toLinearMap ∘ₗ Jr
  have hLinj : Function.Injective L := by
    intro a c hac
    have h1 : Jr a = Jr c := U.injective hac
    have h2 : J b (a - c) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h1
    have h3 : ‖a - c‖ = 0 := by rw [← norm_J b, h2, norm_zero]
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  have key : ∀ w : EuclideanHalfSpace 2,
      stereographic' 3 q (psiS b w).1 = L (w.1 - shift) := by
    intro w
    have hpt : (psiS b w).1 = stereoInvFun (norm_eq_of_mem_sphere q) (Jr (w.1 - shift)) := by
      apply Subtype.ext
      rw [stereoInvFun_apply]
      rfl
    rw [hpt]
    change U (stereographic (norm_eq_of_mem_sphere q) _) = _
    have hr := stereo_right_inv (norm_eq_of_mem_sphere q) (Jr (w.1 - shift))
    rw [stereoToFun_apply, innerSL_apply_apply] at hr
    rw [stereographic_apply, hr]
    rfl
  let tr : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    (Homeomorph.addRight (L shift)).toOpenPartialHomeomorph
  let ψ : OpenPartialHomeomorph (sphere (0 : E4) 1) (EuclideanSpace ℝ (Fin 3)) := (stereographic' 3 q).trans tr
  have hψ₀ : stereographic' 3 q ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : E4) 1) :=
    IsManifold.subset_maximalAtlas ⟨q, rfl⟩
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : E4) 1) := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · have h1 : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun u : EuclideanSpace ℝ (Fin 3) => u + L shift) :=
        contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)
      refine h1.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas hψ₀).mono ?_)
      simp [ψ]
    · have h1 : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun u : EuclideanSpace ℝ (Fin 3) => u + -L shift) :=
        contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)
      refine (contMDiffOn_symm_of_mem_maximalAtlas hψ₀).comp h1.contMDiffOn ?_
      intro u hu
      simp only [ψ, OpenPartialHomeomorph.trans_target, mem_inter_iff] at hu
      simpa [tr] using hu.2
  let F := (LinearMap.range L)ᗮ
  have hc : IsCompl (LinearMap.range L) F := Submodule.isCompl_orthogonal _
  let eqv : (E2 × F) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (((LinearEquiv.ofInjective L hLinj).prodCongr (LinearEquiv.refl ℝ F)).trans
      (Submodule.prodEquivOfIsCompl _ _ hc)).toContinuousLinearEquiv
  have hF : finrank ℝ F = finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
    show finrank ℝ (LinearMap.range L)ᗮ = _
    have h1 := Submodule.finrank_add_finrank_orthogonal (LinearMap.range L)
    rw [LinearMap.finrank_range_of_inj hLinj] at h1
    simp only [finrank_euclideanSpace_fin] at h1 ⊢
    omega
  have hxq : x.1 ∈ ψ.source := by
    have h : x.1 ∈ (stereographic' 3 q).source := by
      rw [stereographic'_source]
      intro h
      have hd := (mem_source_idxS x).1
      have h' : x.1.1 = pole b := congrArg Subtype.val h
      rw [h'] at hd
      simp [pole, e, b, sg_mul_self] at hd
    simp [ψ, tr] at h ⊢
    exact h
  have himm :
      Manifold.IsImmersionAtOfComplement F (𝓡∂ 2) (𝓡 3) ∞ (fun p : Sphere2 => p.1) x := by
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
      continuous_subtype_val.continuousAt eqv (chartAt _ x) ψ
      (mem_chart_source _ x) hxq (IsManifold.chart_mem_maximalAtlas x) hψ ?_
    intro u hu
    rw [OpenPartialHomeomorph.extend_target] at hu
    have hu0 : 0 ≤ u 0 := by have := hu.2; rwa [range_modelWithCornersEuclideanHalfSpace] at this
    have hsymm : (𝓡∂ 2).symm u = ⟨u, hu0⟩ := Subtype.ext (symm_val hu0)
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe, id]
    rw [hsymm]
    change stereographic' 3 q (psiS b ⟨u, hu0⟩).1 + L shift = _
    rw [key, map_sub]
    simp [eqv, Submodule.coe_prodEquivOfIsCompl']
  exact himm.trans_F (ContinuousLinearEquiv.ofFinrankEq hF)

/-- The derivative of the inclusion of the sphere has no `x₃` component. -/
theorem mfderiv_val_three (x : Sphere2) (v : E2) :
    WithLp.ofLp (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (fun y : Sphere2 => (y.1 : E4)) x v) 3 = 0 := by
  by_cases h : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E4) (fun y : Sphere2 => (y.1 : E4)) x
  · have hc := ((EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt).comp x
      h.hasMFDerivAt
    have h0 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun y : Sphere2 => (y.1 : E4) 3) x 0 := by
      have he : (fun y : Sphere2 => (y.1 : E4) 3) = fun _ => (0 : ℝ) := funext fun y => y.2
      rw [he]
      exact hasMFDerivAt_const _ _
    have := congrArg (fun D => D v) (hasMFDerivAt_unique hc h0)
    exact this
  · rw [mfderiv_zero_of_not_mdifferentiableAt h]
    rfl

end

end SeifertSurface.Equator
