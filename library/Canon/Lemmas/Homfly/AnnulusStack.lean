/-
The two halves of the annulus form a family of orientation-preserving embeddings with disjoint
images.
-/
import Canon.Homfly.AnnulusStack
import Canon.Lemmas.Homfly.SkeinPush
import Canon.Lemmas.Knot.PlaneCurves
import Canon.Lemmas.Manifold3.FlatCrossing
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The halves of the annulus

* `Homfly.Annulus.mem_thickening_region`: the thickened interior of the annulus is `1 < r < 2`.
* `Homfly.Annulus.planar_region`: the annulus is a compact planar surface.
* `Homfly.Annulus.exists_hasFDerivAt_radialHalf`: the differential of a radial map.
* `Homfly.Annulus.isEmbeddingFamily_halves`: the two halves are disjoint embeddings.
-/

noncomputable section

namespace Homfly.Annulus

open Set Metric Manifold
open scoped ContDiff

/-- The interior of the annulus is `1 < ‖w‖ < 2`. -/
theorem mem_interior_region {w : ℂ} : w ∈ interior region ↔ 1 < ‖w‖ ∧ ‖w‖ < 2 := by
  rw [region, Knot.PlaneCurve.interior_annulus one_pos two_pos]
  simp [and_comm]

/-- A point lies in the thickened interior of the annulus when its distance from the vertical axis
is strictly between `1` and `2`. -/
theorem mem_thickening_region {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ thickening region ↔ 1 < ‖shadow p‖ ∧ ‖shadow p‖ < 2 :=
  mem_interior_region

/-- The distance of a point from the vertical axis. -/
theorem norm_shadow (p : EuclideanSpace ℝ (Fin 3)) :
    ‖shadow p‖ = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [shadow, sq]

/-- Off the axis the radial map multiplies the horizontal coordinates by one factor. -/
theorem radialHalf_eq (a : ℝ) {p : EuclideanSpace ℝ (Fin 3)} (hp : shadow p ≠ 0) :
    radialHalf a p =
      !₂[(1 / 2 + a / (2 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2))) * p 0,
        (1 / 2 + a / (2 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2))) * p 1, p 2] := by
  rw [← norm_shadow]
  have hr : ‖shadow p‖ ≠ 0 := by simpa using hp
  have e : shadow p / (‖shadow p‖ : ℂ) * (((‖shadow p‖ + a) / 2 : ℝ) : ℂ) =
      (((1 / 2 + a / (2 * ‖shadow p‖) : ℝ)) : ℂ) * shadow p := by
    have hc : (‖shadow p‖ : ℂ) ≠ 0 := by exact_mod_cast hr
    push_cast
    field_simp
  simp only [radialHalf, e, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  simp [shadow]

/-- Off the axis the radial map takes the distance `r` from the axis to `(r + a) / 2`. -/
theorem norm_shadow_radialHalf {a : ℝ} (ha : 0 ≤ a) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : shadow p ≠ 0) : ‖shadow (radialHalf a p)‖ = (‖shadow p‖ + a) / 2 := by
  have hr : ‖shadow p‖ ≠ 0 := by simpa using hp
  have e : shadow (radialHalf a p) =
      shadow p / (‖shadow p‖ : ℂ) * (((‖shadow p‖ + a) / 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [shadow, radialHalf]
  rw [e, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    abs_norm, div_self hr, one_mul, Real.norm_eq_abs, abs_of_nonneg]
  positivity

/-- Near a point off the axis the radial map has this differential at it. -/
theorem exists_hasFDerivAt_radialHalf (a : ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : shadow p ≠ 0) :
    ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (radialHalf a) D p ∧ ∀ u : EuclideanSpace ℝ (Fin 3),
        D u = !₂[(1 / 2 + a / (2 * ‖shadow p‖)) * u 0
              - a / (2 * ‖shadow p‖ ^ 3) * (p 0 * u 0 + p 1 * u 1) * p 0,
            (1 / 2 + a / (2 * ‖shadow p‖)) * u 1
              - a / (2 * ‖shadow p‖ ^ 3) * (p 0 * u 0 + p 1 * u 1) * p 1, u 2] := by
  have hr : 0 < ‖shadow p‖ := norm_pos_iff.2 hp
  have hs : 0 < p 0 ^ 2 + p 1 ^ 2 := by
    have := hr
    rw [norm_shadow] at this
    exact Real.sqrt_pos.1 this
  set π : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have h0 : ∀ i : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q i) (π i) p :=
    fun i => (π i).hasFDerivAt
  have hsq : 0 < Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := Real.sqrt_pos.2 hs
  have hk : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 3) => 1 / 2 + a / 2 * (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))⁻¹)
      ((-(a / (2 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 3))) • (p 0 • π 0 + p 1 • π 1)) p := by
    have h := (((hasDerivAt_inv hsq.ne').comp_hasFDerivAt p
      ((((h0 0).pow 2).fun_add ((h0 1).pow 2)).sqrt hs.ne')).const_mul (a / 2)).const_add (1 / 2)
    refine HasFDerivAt.congr_fderiv h ?_
    ext u
    simp
    field_simp
  set k : ℝ := 1 / 2 + a / 2 * (Real.sqrt (p 0 ^ 2 + p 1 ^ 2))⁻¹
  set dk : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (-(a / (2 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ^ 3))) • (p 0 • π 0 + p 1 • π 1)
  have hpi : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) =>
      ![(1 / 2 + a / 2 * (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))⁻¹) * q 0,
        (1 / 2 + a / 2 * (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))⁻¹) * q 1, q 2])
      (ContinuousLinearMap.pi ![k • π 0 + p 0 • dk, k • π 1 + p 1 • dk, π 2]) p := by
    refine hasFDerivAt_pi'' fun i => ?_
    fin_cases i <;> simp only [ContinuousLinearMap.proj_pi]
    · exact hk.mul (h0 0)
    · exact hk.mul (h0 1)
    · exact h0 2
  have hg := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp p hpi
  have hev : radialHalf a =ᶠ[nhds p] fun q : EuclideanSpace ℝ (Fin 3) =>
      !₂[(1 / 2 + a / 2 * (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))⁻¹) * q 0,
        (1 / 2 + a / 2 * (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))⁻¹) * q 1, q 2] := by
    have hne : {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 1 ^ 2 ≠ 0} ∈ nhds p :=
      (isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hs.ne'
    filter_upwards [hne] with q hq
    have hq' : shadow q ≠ 0 := by
      intro h
      have h0 : q 0 = 0 := congrArg Complex.re h
      have h1 : q 1 = 0 := congrArg Complex.im h
      simp [h0, h1] at hq
    rw [radialHalf_eq a hq']
    ext i
    fin_cases i <;> simp <;> ring_nf <;> simp
  refine ⟨_, hg.congr_of_eventuallyEq hev, fun u => ?_⟩
  rw [norm_shadow]
  ext i
  fin_cases i <;> simp [π, k, dk] <;> field_simp <;> ring

/-- The radial maps preserve the orientation off the axis when `0 ≤ a`. -/
theorem preservesAt_radialHalf {a : ℝ} (ha : 0 ≤ a) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : shadow p ≠ 0) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (radialHalf a) p := by
  obtain ⟨D, hD, hDu⟩ := exists_hasFDerivAt_radialHalf a hp
  have hr : 0 < ‖shadow p‖ := norm_pos_iff.2 hp
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, hD.fderiv,
    Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, hDu]
  simp
  have hn : ‖shadow p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [norm_shadow, Real.sq_sqrt (by positivity)]
  have hk : 0 < 1 / 2 + a / (2 * ‖shadow p‖) := by positivity
  have key : a / (2 * ‖shadow p‖ ^ 3) * (p 0 ^ 2 + p 1 ^ 2) = a / (2 * ‖shadow p‖) := by
    rw [← hn]
    field_simp
  nlinarith [key, hk, mul_pos hk hk]

/-- The radial maps are smooth off the axis. -/
theorem contDiffAt_radialHalf (a : ℝ) {p : EuclideanSpace ℝ (Fin 3)} (hp : shadow p ≠ 0) :
    ContDiffAt ℝ ∞ (radialHalf a) p := by
  have hs : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by
    intro h
    apply hp
    have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    apply Complex.ext <;> simp [shadow, h0, h1]
  have hne : {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 1 ^ 2 ≠ 0} ∈ nhds p :=
    (isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hs
  have hev : radialHalf a =ᶠ[nhds p] fun q : EuclideanSpace ℝ (Fin 3) =>
      !₂[(1 / 2 + a / (2 * Real.sqrt (q 0 ^ 2 + q 1 ^ 2))) * q 0,
        (1 / 2 + a / (2 * Real.sqrt (q 0 ^ 2 + q 1 ^ 2))) * q 1, q 2] := by
    filter_upwards [hne] with q hq
    refine radialHalf_eq a fun h => hq ?_
    have h0 : q 0 = 0 := congrArg Complex.re h
    have h1 : q 1 = 0 := congrArg Complex.im h
    simp [h0, h1]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hk : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 3) => 1 / 2 + a / (2 * Real.sqrt (q 0 ^ 2 + q 1 ^ 2))) p := by
    refine contDiffAt_const.add (contDiffAt_const.div
      (contDiffAt_const.mul (ContDiffAt.sqrt (by fun_prop) hs)) ?_)
    exact mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (by positivity) hs.symm))
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact hk.mul (contDiffAt_piLp_apply (p := 2) (i := 0))
  · exact hk.mul (contDiffAt_piLp_apply (p := 2) (i := 1))
  · exact contDiffAt_piLp_apply (p := 2) (i := 2)

/-- A radial map with `1 ≤ a ≤ 2` carries the thickened annulus into itself. -/
theorem mapsTo_radialHalf {a : ℝ} (h1 : 1 ≤ a) (h2 : a ≤ 2) :
    MapsTo (radialHalf a) (thickening region) (thickening region) := by
  intro p hp
  rw [mem_thickening_region] at hp ⊢
  have hne : shadow p ≠ 0 := norm_pos_iff.1 (by linarith [hp.1])
  rw [norm_shadow_radialHalf (by linarith) hne]
  constructor <;> linarith [hp.1, hp.2]

/-- A radial map is injective off the axis. -/
theorem injOn_radialHalf {a : ℝ} (ha : 0 ≤ a) :
    InjOn (radialHalf a) {p | shadow p ≠ 0} := by
  intro p hp q hq h
  have hn := congrArg (fun y => ‖shadow y‖) h
  simp only [norm_shadow_radialHalf ha hp, norm_shadow_radialHalf ha hq] at hn
  have hpq : ‖shadow p‖ = ‖shadow q‖ := by linarith
  rw [radialHalf_eq a hp, radialHalf_eq a hq, ← norm_shadow, ← norm_shadow, hpq] at h
  have hr : 0 < ‖shadow q‖ := norm_pos_iff.2 hq
  have hk : (1 / 2 + a / (2 * ‖shadow q‖)) ≠ 0 := by positivity
  have e0 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h
  have e1 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) h
  have e2 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
  simp at e0 e1 e2
  ext i
  fin_cases i
  · simpa using mul_left_cancel₀ hk (by simpa using e0)
  · simpa using mul_left_cancel₀ hk (by simpa using e1)
  · simpa using e2

/-- The outer and inner halves, in this order, are disjoint orientation-preserving embeddings of
the thickened annulus into itself. -/
theorem isEmbeddingFamily_halves :
    IsEmbeddingFamily (fun _ => region) region ![outerHalf, innerHalf] := by
  have hne : ∀ p ∈ thickening region, shadow p ≠ 0 := fun p hp =>
    norm_pos_iff.1 (by linarith [(mem_thickening_region.1 hp).1])
  refine ⟨fun i p hp => ?_, fun i p hp => ?_, fun i j p hp q hq h => ?_, fun i => ?_⟩
  · fin_cases i
    · exact (contDiffAt_radialHalf 2 (hne p hp)).contDiffWithinAt
    · exact (contDiffAt_radialHalf 1 (hne p hp)).contDiffWithinAt
  · fin_cases i
    · exact preservesAt_radialHalf two_pos.le (hne p hp)
    · exact preservesAt_radialHalf one_pos.le (hne p hp)
  · have hp' := mem_thickening_region.1 hp
    have hq' := mem_thickening_region.1 hq
    have hn := congrArg (fun y => ‖shadow y‖) h
    fin_cases i <;> fin_cases j
    · exact ⟨rfl, injOn_radialHalf two_pos.le (hne p hp) (hne q hq) h⟩
    · simp [outerHalf, innerHalf, norm_shadow_radialHalf two_pos.le (hne p hp),
        norm_shadow_radialHalf one_pos.le (hne q hq)] at hn
      linarith [hp'.1, hq'.2]
    · simp [outerHalf, innerHalf, norm_shadow_radialHalf one_pos.le (hne p hp),
        norm_shadow_radialHalf two_pos.le (hne q hq)] at hn
      linarith [hp'.2, hq'.1]
    · exact ⟨rfl, injOn_radialHalf one_pos.le (hne p hp) (hne q hq) h⟩
  · fin_cases i
    · exact mapsTo_radialHalf one_le_two le_rfl
    · exact mapsTo_radialHalf le_rfl one_le_two

/-- The annulus is a compact planar surface. -/
theorem planar_region : Knot.IsPlanarSurface region :=
  Knot.PlaneCurve.annulus_planar one_pos one_lt_two

/-- The annulus is one of the surfaces that have a framed Homfly skein. -/
theorem planar_or_univ_region : Knot.IsPlanarSurface region ∨ region = univ :=
  Or.inl planar_region

end Homfly.Annulus
