/-
Unit normal fields of surfaces of the 3-sphere and of Euclidean 3-space.
-/
import Canon.Knot.SphereSeifertMatrix
import Canon.Lemmas.Knot.OrientedSpanNormal
import Canon.Lemmas.Knot.OrientedSurfaceOfSphere
import Canon.Lemmas.StandardForms.Blanchfield.PushOffNormal

/-!
# Normal fields of surfaces of the 3-sphere

A rotated stereographic chart shows a surface of the 3-sphere that misses a point as a surface of
`ℝ³`.  The chart is conformal and preserves orientation, so it takes the positive unit normal field
of an oriented surface of `ℝ³` to that of the surface of the sphere.

## Main definitions

* `Knot.Link.IsPositiveNormal L F μ`: the field `μ` is the positive unit normal field of the surface
  `F` of the 3-sphere with oriented boundary `L`.
* `Knot.chartFrame R x`: the derivative of the rotated chart at `x`, scaled to an isometry.

## Main results

* `Knot.exists_normal_of_sphere`: the positive unit normal field of the surface of the sphere gives
  that of the surface of `ℝ³`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Metric Set Filter

noncomputable section

namespace Knot

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ}

/-- The field `μ` along the surface `F` of the 3-sphere is its **positive unit normal field**, for
the orientation of `F` with oriented boundary `L`: at every point `x` of `F` it is a unit vector
tangent to the sphere and orthogonal to the velocity `w` of every curve that starts at `x` and stays
in `F`, and where `x` is a point of the link, `det (x, w, μ x, L') ≥ 0`. -/
def Link.IsPositiveNormal (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (μ : C(F, EuclideanSpace ℝ (Fin 4))) :
    Prop :=
  (∀ x : F, ‖μ x‖ = 1 ∧
    ⟪μ x, ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))⟫ = 0) ∧
  ∀ (x : F) (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (w : EuclideanSpace ℝ (Fin 4)),
    γ 0 = ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) →
    (∀ s, 0 ≤ s → ∃ y : F,
      γ s = ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) →
    HasDerivWithinAt γ w (Set.Ici 0) 0 →
      ⟪μ x, w⟫ = 0 ∧
        ∀ i s, (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = L i s →
          0 ≤ (Matrix.of ![(γ 0).ofLp, w.ofLp, (μ x).ofLp,
            (deriv (fun u => (L i u : EuclideanSpace ℝ (Fin 4))) s).ofLp]).det

variable (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))

/-- The derivative at `x` of the inverse stereographic projection followed by the isometry `R`,
divided by the conformal factor. -/
def chartFrame (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ((‖x‖ ^ 2 + 1) / 2) • (R.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x)

theorem chartFrame_apply (x a : E3) :
    chartFrame R x a = ((‖x‖ ^ 2 + 1) / 2) • R (fderiv ℝ (fun y : E3 => (stereoInv y : E4)) x a) :=
  rfl

theorem continuous_chartFrame : Continuous (chartFrame R) := by
  have h : Continuous (fderiv ℝ fun y : E3 => (stereoInv y : E4)) :=
    contDiff_coe_stereoInv.continuous_fderiv (by simp)
  unfold chartFrame
  fun_prop

/-- The frame is isometric. -/
theorem inner_chartFrame (x a b : E3) : ⟪chartFrame R x a, chartFrame R x b⟫ = ⟪a, b⟫ := by
  have hq : (‖x‖ ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  rw [chartFrame_apply, chartFrame_apply, inner_smul_left, inner_smul_right,
    LinearIsometryEquiv.inner_map_map, inner_fderiv_stereoInv]
  simp only [conj_trivial]
  field_simp
  ring

/-- The frame is tangent to the sphere. -/
theorem inner_chartFrame_stereoInv (x a : E3) : ⟪chartFrame R x a, R (stereoInv x : E4)⟫ = 0 := by
  rw [chartFrame_apply, inner_smul_left, LinearIsometryEquiv.inner_map_map, real_inner_comm,
    inner_stereoInv_fderiv, mul_zero]

/-- The frame spans the tangent space of the sphere. -/
theorem exists_chartFrame_eq (x : E3) {v : E4} (hv : ⟪v, R (stereoInv x : E4)⟫ = 0) :
    ∃ a, chartFrame R x a = v := by
  have hq : (‖x‖ ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  obtain ⟨u, hu⟩ := exists_fderiv_stereoInv_eq x (v := R.symm v) (by
    rw [← R.inner_map_map, R.apply_symm_apply, real_inner_comm, hv])
  refine ⟨(2 / (‖x‖ ^ 2 + 1)) • u, ?_⟩
  rw [map_smul, chartFrame_apply, hu, R.apply_symm_apply, smul_smul,
    show 2 / (‖x‖ ^ 2 + 1) * ((‖x‖ ^ 2 + 1) / 2) = 1 by field_simp, one_smul]

/-- The chart carries a curve to a curve whose velocity is a multiple of its image by the frame. -/
theorem hasDerivWithinAt_chart {γ : ℝ → E3} {w : E3} (hw : HasDerivWithinAt γ w (Ici 0) 0) :
    HasDerivWithinAt (fun s => R (stereoInv (γ s) : E4))
      ((2 / (‖γ 0‖ ^ 2 + 1)) • chartFrame R (γ 0) w) (Ici 0) 0 := by
  have hq : (‖γ 0‖ ^ 2 + 1 : ℝ) ≠ 0 := by positivity
  rw [chartFrame_apply, smul_smul,
    show 2 / (‖γ 0‖ ^ 2 + 1) * ((‖γ 0‖ ^ 2 + 1) / 2) = 1 by field_simp, one_smul]
  exact R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ)
    ((contDiff_coe_stereoInv.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivWithinAt
      (0 : ℝ) hw)

/-- The frame preserves orientation, with the position vector first. -/
theorem exists_det_chartFrame (hdet : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = 1) (x : E3) :
    ∃ J : ℝ, 0 < J ∧ ∀ a b c : E3, (Matrix.of ![(R (stereoInv x : E4)).ofLp,
      (chartFrame R x a).ofLp, (chartFrame R x b).ofLp, (chartFrame R x c).ofLp]).det =
        J * (Matrix.of ![a.ofLp, b.ofLp, c.ofLp]).det := by
  obtain ⟨J, hJ, h⟩ := StandardForms.Blanchfield.det_rotated_frame R hdet x
  have hq : (0 : ℝ) < (‖x‖ ^ 2 + 1) / 2 := by positivity
  refine ⟨((‖x‖ ^ 2 + 1) / 2) ^ 3 * J, by positivity, fun a b c => ?_⟩
  have hD : ∀ v, chartFrame R x v =
      fderiv ℝ (fun y : E3 => R (stereoInv y : E4)) x (((‖x‖ ^ 2 + 1) / 2) • v) := fun v => by
    have h1 := (R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
      (contDiff_coe_stereoInv.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [map_smul]
    exact congrArg (((‖x‖ ^ 2 + 1) / 2) • ·) (DFunLike.congr_fun h1 v).symm
  rw [hD, hD, hD, h]
  simp only [tripleProduct, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    PiLp.smul_apply, smul_eq_mul]
  ring

variable {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {S : Set (EuclideanSpace ℝ (Fin 3))}
  {R}

/-- The velocity of the link of the sphere. -/
theorem deriv_link_eq_chartFrame (hk : ∀ i s, (L i s : E4) = R (stereoInv (k i s))) (i : Fin n)
    (t : ℝ) : deriv (fun u => (L i u : E4)) t =
      (2 / (‖k i t‖ ^ 2 + 1)) • chartFrame R (k i t) (deriv (k i) t) := by
  have h1 : HasDerivAt (fun s => k i (t + s)) (deriv (k i) t) 0 := by
    refine HasDerivAt.comp_const_add t 0 ?_
    rw [add_zero]
    exact ((k.contDiff i).differentiable (by simp) t).hasDerivAt
  have h2 := hasDerivWithinAt_chart R h1.hasDerivWithinAt
  have h3 : HasDerivAt (fun u => (L i u : E4)) (deriv (fun u => (L i u : E4)) t) t := by
    simp only [hk]
    have h : ContDiff ℝ ∞ fun s => R (stereoInv (k i s) : E4) :=
      R.contDiff.comp (contDiff_coe_stereoInv.comp (k.contDiff i))
    exact (h.differentiable (by simp) t).hasDerivAt
  have h4 : HasDerivWithinAt (fun s => R (stereoInv (k i (t + s)) : E4))
      (deriv (fun u => (L i u : E4)) t) (Ici 0) 0 := by
    simp only [← hk]
    have h : HasDerivAt (fun s => (L i (t + s) : E4)) (deriv (fun u => (L i u : E4)) t) 0 :=
      HasDerivAt.comp_const_add t 0 (by rwa [add_zero])
    exact h.hasDerivWithinAt
  have h5 := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici) h4 h2
  rwa [add_zero] at h5

/-- **From the sphere to space.**  The positive unit normal field of a Seifert surface in the
3-sphere is the image of that of the corresponding surface of `ℝ³` by the frame of the chart. -/
theorem exists_normal_of_sphere
    (hdet : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = 1) (χ : S ≃ₜ F)
    (hχ : ∀ x : S, ((χ x : S3) : E4) = R (stereoInv (x : E3)))
    (hk : ∀ i s, (L i s : E4) = R (stereoInv (k i s))) (hS : k.IsSeifertSurface S)
    {μ : C(F, EuclideanSpace ℝ (Fin 4))} (hμ : L.IsPositiveNormal F μ) :
    ∃ ν, IsSphereSeifertMatrix.IsOrientedSurface k S ν ∧
      ∀ x : S, μ (χ x) = chartFrame R x (ν x) := by
  classical
  obtain ⟨hμ1, hμ2⟩ := hμ
  let ν₀ : E3 → E3 := fun x => if h : x ∈ S then (chartFrame R x).adjoint (μ (χ ⟨x, h⟩)) else 0
  have hν₀ : ∀ x : S, ν₀ x = (chartFrame R x).adjoint (μ (χ x)) := fun x => by simp [ν₀]
  have hframe : ∀ x : S, μ (χ x) = chartFrame R x (ν₀ x) := fun x => by
    obtain ⟨a, ha⟩ := exists_chartFrame_eq R x (v := μ (χ x)) (by rw [← hχ]; exact (hμ1 _).2)
    have h1 : ν₀ x = a := ext_inner_right ℝ fun b => by
      rw [hν₀, ContinuousLinearMap.adjoint_inner_left, ← ha, inner_chartFrame]
    rw [h1, ha]
  have hunit : ∀ x ∈ S, ‖ν₀ x‖ = 1 := fun x hx => by
    have h1 := inner_chartFrame R x (ν₀ x) (ν₀ x)
    rw [← hframe ⟨x, hx⟩, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, (hμ1 _).1,
      one_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1.symm
  have hcont : ContinuousOn ν₀ S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : S.domRestrict ν₀ = fun x : S => (chartFrame R x).adjoint (μ (χ x)) := funext hν₀
    rw [e]
    exact (ContinuousLinearMap.adjoint.continuous.comp
      ((continuous_chartFrame R).comp continuous_subtype_val)).clm_apply
        (μ.continuous.comp χ.continuous)
  -- the curves of the surface of space are curves of the surface of the sphere
  have hcurve : ∀ (γ : ℝ → E3) (w : E3) (hγ : ∀ s, 0 ≤ s → γ s ∈ S),
      HasDerivWithinAt γ w (Ici 0) 0 → ⟪ν₀ (γ 0), w⟫ = 0 ∧ ∀ i t, γ 0 = k i t →
        0 ≤ (Matrix.of ![w.ofLp, (ν₀ (γ 0)).ofLp, (deriv (k i) t).ofLp]).det := by
    intro γ w hγ hw
    let x : S := ⟨γ 0, hγ 0 le_rfl⟩
    have hc : (0 : ℝ) < 2 / (‖γ 0‖ ^ 2 + 1) := by positivity
    obtain ⟨h1, h2⟩ := hμ2 (χ x) _ _ (hχ x).symm
      (fun s hs => ⟨χ ⟨γ s, hγ s hs⟩, (hχ ⟨γ s, hγ s hs⟩).symm⟩) (hasDerivWithinAt_chart R hw)
    rw [hframe x, inner_smul_right, inner_chartFrame, mul_eq_zero] at h1
    refine ⟨h1.resolve_left hc.ne', fun i t hit => ?_⟩
    have h3 := h2 i t (Subtype.ext ((hχ x).trans (by rw [hk, ← hit])))
    rw [deriv_link_eq_chartFrame hk, ← hit, hframe x] at h3
    obtain ⟨J, hJ, hJdet⟩ := exists_det_chartFrame R hdet (γ 0)
    rw [← map_smul, ← map_smul, hJdet] at h3
    have h4 : (Matrix.of ![((2 / (‖γ 0‖ ^ 2 + 1)) • w).ofLp, (ν₀ x).ofLp,
        ((2 / (‖γ 0‖ ^ 2 + 1)) • deriv (k i) t).ofLp]).det = (2 / (‖γ 0‖ ^ 2 + 1)) ^ 2 *
        (Matrix.of ![w.ofLp, (ν₀ (γ 0)).ofLp, (deriv (k i) t).ofLp]).det := by
      simp [Matrix.det_fin_three, x]
      ring
    rw [h4] at h3
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h3 hJ) (by positivity)
  obtain ⟨ν, hν, hνS⟩ := exists_contDiff_normal_of_charts hS.1.isClosed hS.2.1 hS.2.2.1 hcont hunit
    fun γ w hγ hw => (hcurve γ w hγ hw).1
  refine ⟨ν, ⟨hS, hν, fun p hp => by rw [hνS p hp, hunit p hp], fun γ w hγ hw => ?_⟩,
    fun x => by rw [hνS x x.2, hframe x]⟩
  rw [hνS _ (hγ 0 le_rfl)]
  exact hcurve γ w hγ hw

end Knot
