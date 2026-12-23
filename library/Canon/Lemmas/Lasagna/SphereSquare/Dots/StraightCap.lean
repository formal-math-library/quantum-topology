/-
A cap diagram whose framing is horizontal near the axis of its sphere.
-/
import Canon.Lasagna.CabledHomology
import Canon.Lemmas.Lasagna.CapDiagram
import Canon.Lemmas.Lasagna.EmptyFilling
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A cap with straight framing near two points

The cap diagram lies on the 2-sphere `‖x‖ = 1 / 2`, `x₃ = 0`.  Near its two points on the axis of
`x₀` its field is bent to `-2 x₀ e₀`, so that the map `x₀ ↦ x₀ / (2 √(1/4 - x₁² - x₂²))` makes
the two neighbourhoods flat discs with constant fields.

## Main results

* `Lasagna.CapDiagram.hasFDerivAt_param_pair`: the differential of the parametrisation, in the
  coordinates `(x₁, x₂)`.
* `Lasagna.CapDiagram.exists_straightCap`: the diagram, with its field and positive frames near
  the axis.
-/

open scoped Manifold ContDiff
open Metric Module Knot Kirby.UnknotZeroTrace Set Function

noncomputable section

namespace Lasagna.CapDiagram

local instance : ChartedSpace (EuclideanHalfSpace 2) SeifertSurface.Hemisphere.Hemi :=
  SeifertSurface.Hemisphere.hemiChartedSpace

local instance : IsManifold (𝓡∂ 2) ∞ SeifertSurface.Hemisphere.Hemi :=
  SeifertSurface.Hemisphere.hemiIsManifold

/-- The squared distance from the axis of `x₀`, in the hyperplane `x₃ = 0`. -/
def axisSq (X : Space) : ℝ := X 1 ^ 2 + X 2 ^ 2

/-- The squared distance from the axis is smooth. -/
theorem contDiff_axisSq : ContDiff ℝ ∞ axisSq := by
  unfold axisSq
  fun_prop

/-- A cutoff that is `1` on `[0, 1/64]` and `0` beyond `1/50`. -/
def axisCutoff (s : ℝ) : ℝ := Real.smoothTransition ((1 / 50 - s) / (1 / 50 - 1 / 64))

/-- Near the axis the cutoff is `1`. -/
theorem axisCutoff_eq_one {s : ℝ} (h : s ≤ 1 / 64) : axisCutoff s = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

/-- Away from the axis the cutoff is `0`. -/
theorem axisCutoff_eq_zero {s : ℝ} (h : 1 / 50 ≤ s) : axisCutoff s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

/-- The cutoff is smooth. -/
theorem contDiff_axisCutoff : ContDiff ℝ ∞ axisCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

/-- The ball of the cap stays away from the axis. -/
theorem one_div_fifty_le_axisSq {X : Space} (hX : X ∈ capBall.image) : 1 / 50 ≤ axisSq X := by
  obtain ⟨p, hp, rfl⟩ := hX
  rw [mem_closedBall_zero_iff] at hp
  have h2 : p 2 ≤ 1 := by
    nlinarith [norm_sq_four p, norm_nonneg p, sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 3)]
  have hh := two_fifths_le_height hp
  show 1 / 50 ≤ (ballMap p) 1 ^ 2 + (ballMap p) 2 ^ 2
  rw [ballMap_apply]
  simp
  nlinarith [sq_nonneg (3 / 10 * p 1)]

/-- The field of the cap, bent to `-2 x₀ e₀` near the axis. -/
def straightFun (y : Plane) : Space :=
  (1 - axisCutoff (axisSq (param y))) • normalFun y +
    axisCutoff (axisSq (param y)) • (-2 * (param y) 0) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)

/-- The bent field is smooth. -/
theorem contDiff_straightFun : ContDiff ℝ ∞ straightFun := by
  have hρ : ContDiff ℝ ∞ fun y => axisCutoff (axisSq (param y)) :=
    contDiff_axisCutoff.comp (contDiff_axisSq.comp contDiff_param)
  have h0 : ContDiff ℝ ∞ fun y => (param y) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp contDiff_param
  exact ((contDiff_const.sub hρ).smul contDiff_normalFun).add
    (hρ.smul ((contDiff_const.mul h0).smul contDiff_const))

/-- The bent field points into the sphere. -/
theorem inner_param_straightFun_neg {y : Plane} (hy : ‖y‖ ≤ 1) :
    inner ℝ (param y) (straightFun y) < (0 : ℝ) := by
  set ρ := axisCutoff (axisSq (param y))
  have hρ0 : 0 ≤ ρ := Real.smoothTransition.nonneg _
  have hρ1 : ρ ≤ 1 := Real.smoothTransition.le_one _
  have hn := inner_param_normalFun_neg hy
  rw [straightFun, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
    EuclideanSpace.inner_single_right]
  simp only [RCLike.conj_to_real, one_mul]
  change (1 - ρ) * _ + ρ * _ < 0
  rcases eq_or_lt_of_le hρ0 with h | h
  · rw [← h]
    simpa using hn
  · have hs : axisSq (param y) < 1 / 50 := lt_of_not_ge fun h' =>
      h.ne' (axisCutoff_eq_zero h')
    have hX := (mem_twoSphere_iff _).1 (param_mem_twoSphere y)
    have hpos : 0 < (param y) 0 * (param y) 0 := by
      rw [axisSq] at hs
      nlinarith [hX.1]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hρ1) hn.le, mul_pos h hpos]

/-- The bent field along the surface. -/
def straightField (s : Disc) : TangentBundle (𝓡 4) Space := ⟨capDisc s, straightFun s.val⟩

/-- The bent field along the surface is smooth. -/
theorem contMDiff_straightField : ContMDiff (𝓡∂ 2) (𝓡 4).tangent ∞ straightField := by
  intro s
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiff_capDisc s, ?_⟩
  simp only [straightField]
  exact ((contDiff_straightFun.contMDiff.comp Disc.contMDiff_val) s).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by simp)

/-- The bent field is nowhere tangent to the surface. -/
theorem straightField_ne (s : Disc) (w : TangentSpace (𝓡∂ 2) s) :
    straightField s ≠ ⟨capDisc s, mfderiv (𝓡∂ 2) (𝓡 4) capDisc s w⟩ := fun h => by
  have h2 := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2
  have h3 := inner_param_straightFun_neg s.norm_val_le
  rw [show straightFun s.val = _ from h2.trans (mfderiv_capDisc s w), inner_param_fderiv] at h3
  exact lt_irrefl _ h3

/-- The surface of the cap with the bent field. -/
def straightSurface : Surface (𝓡 4) Space where
  carrier := capSurface.carrier
  boundary := capSurface.boundary
  frames := capSurface.frames
  normal := range straightField
  exists_parametrization' := ⟨Disc, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Disc.orientation, capDisc, straightField, contMDiff_capDisc, capDisc_injective,
    mfderiv_capDisc_injective, contMDiff_straightField, fun _ => rfl, straightField_ne, rfl, rfl,
    rfl, rfl⟩

/-- On the sphere of the ball the two fields agree, so the crossing is the same. -/
theorem crosses_straightSurface : straightSurface.Crosses capBall roundUnknot := by
  refine ⟨crosses.1, crosses.2.1, fun w hw => ?_⟩
  obtain ⟨s, hs⟩ := crosses.2.2 hw
  obtain ⟨v, -, rfl⟩ := hw
  have hmem : capDisc s ∈ capBall.image := by
    have h : capDisc s = capBall.sphereMap v.proj := congrArg Bundle.TotalSpace.proj hs
    rw [h]
    exact mem_image_of_mem capBall.toFun (sphere_subset_closedBall v.proj.2)
  refine ⟨s, ?_⟩
  rw [← hs]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show straightFun s.val = normalFun s.val
  rw [straightFun, show param s.val = capDisc s from rfl,
    axisCutoff_eq_zero (one_div_fifty_le_axisSq hmem), sub_zero, one_smul, zero_smul, add_zero]

/-- The differential of the parametrisation in the coordinates `(x₁, x₂)`. -/
theorem hasFDerivAt_param_pair (y : Plane) :
    (fderiv ℝ param y (EuclideanSpace.single 0 1)) 1 =
        54 * y 0 * y 1 / (1 + 9 * (y 0 ^ 2 + y 1 ^ 2)) ^ 2 ∧
      (fderiv ℝ param y (EuclideanSpace.single 1 1)) 1 =
        (54 * y 1 ^ 2 - 3 * (1 + 9 * (y 0 ^ 2 + y 1 ^ 2))) /
          (1 + 9 * (y 0 ^ 2 + y 1 ^ 2)) ^ 2 ∧
      (fderiv ℝ param y (EuclideanSpace.single 0 1)) 2 =
        -(18 * y 0) / (1 + 9 * (y 0 ^ 2 + y 1 ^ 2)) ^ 2 ∧
      (fderiv ℝ param y (EuclideanSpace.single 1 1)) 2 =
        -(18 * y 1) / (1 + 9 * (y 0 ^ 2 + y 1 ^ 2)) ^ 2 := by
  rw [(hasFDerivAt_param y).fderiv]
  have := denom_pos y
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [turn, FlatDisc.normalVector] <;> field_simp <;> ring

/-- Near the axis any two pairs of coordinates `(x₁, x₂)` with the sign of the sphere are shown
by a positive frame of the cap. -/
theorem exists_frame_of_pair {y : Plane} (hy : ‖y‖ ≤ 1) {u v : ℝ × ℝ}
    (h : (param y) 0 * (u.1 * v.2 - u.2 * v.1) < 0) :
    ∃ u' v' : Plane,
      ((⟨param y, fderiv ℝ param y u'⟩, ⟨param y, fderiv ℝ param y v'⟩) :
        TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space) ∈ capSurface.frames ∧
      (fderiv ℝ param y u') 1 = u.1 ∧ (fderiv ℝ param y u') 2 = u.2 ∧
      (fderiv ℝ param y v') 1 = v.1 ∧ (fderiv ℝ param y v') 2 = v.2 := by
  obtain ⟨ha, hb, hc, hd⟩ := hasFDerivAt_param_pair y
  set n := 1 + 9 * (y 0 ^ 2 + y 1 ^ 2)
  have hn : 0 < n := denom_pos y
  set a := (fderiv ℝ param y (EuclideanSpace.single 0 1)) 1
  set b := (fderiv ℝ param y (EuclideanSpace.single 1 1)) 1
  set c := (fderiv ℝ param y (EuclideanSpace.single 0 1)) 2
  set d := (fderiv ℝ param y (EuclideanSpace.single 1 1)) 2
  have hX : (param y) 0 = 3 * y 0 / n := by rw [param_apply]; simp [n]
  have hy0 : y 0 ≠ 0 := fun h0 => by rw [hX, h0] at h; simp at h
  have hdet : a * d - b * c = -(54 * y 0) / n ^ 3 := by
    rw [ha, hb, hc, hd]
    field_simp
    ring
  have hne : a * d - b * c ≠ 0 := by
    rw [hdet]
    exact div_ne_zero (by simpa using hy0) (pow_ne_zero _ hn.ne')
  have hw : ∀ (w : Plane) (i : Fin 4), (fderiv ℝ param y w) i =
      w 0 * (fderiv ℝ param y (EuclideanSpace.single 0 1)) i +
        w 1 * (fderiv ℝ param y (EuclideanSpace.single 1 1)) i := fun w i => by
    have e : w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
      ext j
      fin_cases j <;> simp
    conv_lhs => rw [e, map_add, map_smul, map_smul]
    simp
  let pre : ℝ × ℝ → Plane := fun p => (a * d - b * c)⁻¹ • !₂[d * p.1 - b * p.2, a * p.2 - c * p.1]
  have hpre : ∀ p, (fderiv ℝ param y (pre p)) 1 = p.1 ∧ (fderiv ℝ param y (pre p)) 2 = p.2 := by
    intro p
    rw [hw (pre p) 1, hw (pre p) 2]
    constructor <;> simp [pre] <;> field_simp <;> ring
  refine ⟨pre u, pre v, exists_frame hy ?_, (hpre u).1, (hpre u).2, (hpre v).1, (hpre v).2⟩
  have e : (pre u) 0 * (pre v) 1 - (pre u) 1 * (pre v) 0 =
      (a * d - b * c)⁻¹ * (u.1 * v.2 - u.2 * v.1) := by
    simp [pre]
    field_simp
    ring
  rw [e, hdet, inv_div, div_mul_eq_mul_div]
  rw [hX] at h
  have hs : y 0 * (u.1 * v.2 - u.2 * v.1) < 0 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hn] at h
    linarith
  rcases lt_or_gt_of_ne hy0 with h0 | h0
  · exact div_pos (mul_pos (pow_pos hn 3) (pos_of_mul_neg_right hs h0.le)) (by linarith)
  · exact div_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (pow_pos hn 3) (neg_of_mul_neg_right hs h0.le)) (by linarith)

/-- A cap diagram with straight field near the axis: the ball keeps away from the axis, and near
it every point of the sphere is in the surface with the field `-2 x₀ e₀` and with positive frames
over every pair of the sign of `-x₀`. -/
theorem exists_straightCap :
    ∃ D : Diagram (fun _ : Unit => roundUnknot) SphereLink.empty,
      D.IsCap ∧
      D.surface.carrier = range capDisc ∧
      (∀ X ∈ (D.ball ()).image, 1 / 50 ≤ axisSq X) ∧
      ∀ X ∈ twoSphere, axisSq X ≤ 1 / 64 → ∃ y : Plane, ‖y‖ ≤ 1 ∧ param y = X ∧
        (⟨X, (-2 * X 0) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)⟩ :
          TangentBundle (𝓡 4) Space) ∈ D.surface.normal ∧
        ∀ u v : ℝ × ℝ, X 0 * (u.1 * v.2 - u.2 * v.1) < 0 → ∃ u' v' : Plane,
          ((⟨param y, fderiv ℝ param y u'⟩, ⟨param y, fderiv ℝ param y v'⟩) :
            TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space) ∈ D.surface.frames ∧
          (fderiv ℝ param y u') 1 = u.1 ∧ (fderiv ℝ param y u') 2 = u.2 ∧
          (fderiv ℝ param y v') 1 = v.1 ∧ (fderiv ℝ param y v') 2 = v.2 := by
  obtain ⟨E, hball, hsurf⟩ := exists_diagram straightSurface rfl rfl crosses_straightSurface
  refine ⟨E, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · show (E.ball ()).toFun '' closedBall 0 1 ∩ twoSphere = (E.ball ()).toFun '' _
    rw [hball]
    exact ballMap_image_inter
  · show E.surface.carrier = twoSphere \ (E.ball ()).toFun '' Metric.ball 0 1
    rw [hball, hsurf]
    exact range_capDisc
  · show E.surface.carrier = _
    rw [hsurf]
    rfl
  · intro X hX
    have hX' : X ∈ (E.ball ()).image := hX
    rw [hball] at hX'
    exact one_div_fifty_le_axisSq hX'
  · intro X hX hs
    have hnot : X ∉ ballMap '' Metric.ball 0 1 := fun h => by
      have := one_div_fifty_le_axisSq (image_mono ball_subset_closedBall h)
      linarith
    obtain ⟨s, hsX⟩ := range_capDisc.symm.subset ⟨hX, hnot⟩
    refine ⟨s.val, s.norm_val_le, hsX, ?_, fun u v h => ?_⟩
    · show _ ∈ E.surface.normal
      rw [hsurf]
      refine ⟨s, Bundle.TotalSpace.ext hsX (heq_of_eq ?_)⟩
      show straightFun s.val = _
      rw [straightFun, show param s.val = X from hsX, axisCutoff_eq_one hs, sub_self, zero_smul,
        one_smul, zero_add]
    · obtain ⟨u', v', hf, hrest⟩ := exists_frame_of_pair s.norm_val_le
        (show (param s.val) 0 * (u.1 * v.2 - u.2 * v.1) < 0 by
          rw [show param s.val = X from hsX]; exact h)
      refine ⟨u', v', ?_, hrest⟩
      show _ ∈ E.surface.frames
      rw [hsurf]
      exact hf

end Lasagna.CapDiagram

end
