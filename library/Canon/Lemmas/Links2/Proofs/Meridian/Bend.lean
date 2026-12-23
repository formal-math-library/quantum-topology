/-
Space squeezed into a thin neighbourhood of the flat unit disc and bent along a curve.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Other.Proofs.Lemmas.Manifold.Graph.TransverseDisc
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Chart
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Bending a neighbourhood of a flat disc along a curve

A curve of space crosses the horizontal unit disc upwards at its centre.  Space is embedded in a
thin neighbourhood of the disc so that the vertical axis runs along the curve, on one side of the
disc, and the unit circle stays where it is.

## Main results

* `Published2.Links.Meridian.exists_squeeze`: space squeezed into a flat round box.
* `Published2.Links.Meridian.bend`: the box bent along the curve.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Skein

noncomputable section

namespace Published2.Links.Meridian

/-- Euclidean space of dimension three. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The map that multiplies the two horizontal coordinates by `a` and the vertical one by `b`. -/
def scale (a b : ℝ) : E3 →L[ℝ] E3 :=
  ofCoords3.comp ((a • (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)).prod
    ((a • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)).prod
      (b • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ))))

theorem scale_apply (a b : ℝ) (x : E3) : scale a b x = !₂[a * x 0, a * x 1, b * x 2] := by
  simp [scale, ofCoords3_apply]

theorem det_scale (a b : ℝ) : LinearMap.det (scale a b).toLinearMap = a * a * b := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, scale_apply]

theorem scale_injective {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : Function.Injective (scale a b) := by
  intro x y h
  simp only [scale_apply] at h
  have h0 := congrArg (fun v : E3 => v 0) h
  have h1 := congrArg (fun v : E3 => v 1) h
  have h2 := congrArg (fun v : E3 => v 2) h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_eq_mul_left_iff, ha,
    hb, or_false] at h0 h1 h2
  ext i
  fin_cases i
  exacts [h0, h1, h2]

/-- A smooth map of space with positive Jacobian keeps the standard orientation. -/
theorem preservesAt_of_det {f : E3 → E3} {x : E3}
    (h : 0 < LinearMap.det (fderiv ℝ f x).toLinearMap) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) f x := by
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  rw [← Manifold.Orientation.basisFun_det_apply_single] at h
  exact h

/-- Space squeezed into the unit ball. -/
theorem univBall_apply (x : E3) :
    OpenPartialHomeomorph.univBall (0 : E3) 1 x = (√(1 + ‖x‖ ^ 2))⁻¹ • x := by
  rw [OpenPartialHomeomorph.univBall, dif_pos one_pos]
  show (1 : ℝ) • ((√(1 + ‖x‖ ^ 2))⁻¹ • x) +ᵥ (0 : E3) = _
  simp

theorem norm_sq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp

/-- **Space squeezed into a flat round box** of radius `ρ > 1` and height `ε`: the squeeze is
smooth, keeps the orientation and the vertical axis, and fixes the unit circle of the horizontal
plane. -/
theorem exists_squeeze {ρ ε : ℝ} (hρ : 1 < ρ) (hε : 0 < ε) :
    ∃ b : E3 → E3, (∀ x, ContMDiffAt (𝓡 3) (𝓡 3) ∞ b x) ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) b ∧
      Function.Injective b ∧ (∀ x, b x 0 ^ 2 + b x 1 ^ 2 < ρ ^ 2 ∧ |b x 2| < ε) ∧
      (∀ x, b x 0 = 0 ∧ b x 1 = 0 ↔ x 0 = 0 ∧ x 1 = 0) ∧
      (∃ ζ : ℝ → ℝ, StrictMono ζ ∧ Continuous ζ ∧ ∀ z, b !₂[0, 0, z] = !₂[0, 0, ζ z]) ∧
      ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → b !₂[x, y, 0] = !₂[x, y, 0] := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hρ2 : 0 < ρ ^ 2 - 1 := by nlinarith
  set l : ℝ := (√(ρ ^ 2 - 1))⁻¹ with hl
  have hl0 : 0 < l := inv_pos.2 (Real.sqrt_pos.2 hρ2)
  have hl2 : l ^ 2 * (ρ ^ 2 - 1) = 1 := by
    rw [hl, inv_pow, Real.sq_sqrt hρ2.le, inv_mul_cancel₀ hρ2.ne']
  set u := OpenPartialHomeomorph.univBall (0 : E3) 1 with hu
  have hus : ∀ x, ContMDiffAt (𝓡 3) (𝓡 3) ∞ u x := fun x =>
    (Canon.isLocalDiffeomorphAt_univBall one_pos x).contMDiffAt
  have hup : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) u :=
    ((Manifold.Orientation.euclidean 3).preserves_toOther_iff _ _).1
      (by rw [Manifold.Orientation.toOther_euclidean]
          exact Canon.isOrientationPreserving_univBall one_pos)
  have hsp : ∀ {a b : ℝ}, 0 < a → 0 < b → (Manifold.Orientation.euclidean 3).Preserves
      (Manifold.Orientation.euclidean 3) (scale a b) := fun ha hb x =>
    preservesAt_of_det (by rw [ContinuousLinearMap.fderiv, det_scale]; positivity)
  have hb : ∀ x, scale ρ ε (u (scale l 1 x)) =
      !₂[ρ * ((√(1 + ‖scale l 1 x‖ ^ 2))⁻¹ * (l * x 0)),
        ρ * ((√(1 + ‖scale l 1 x‖ ^ 2))⁻¹ * (l * x 1)),
        ε * ((√(1 + ‖scale l 1 x‖ ^ 2))⁻¹ * x 2)] := fun x => by
    rw [scale_apply ρ, hu, univBall_apply]
    simp [scale_apply]
  have hD : ∀ x : E3, 0 < √(1 + ‖scale l 1 x‖ ^ 2) := fun x => Real.sqrt_pos.2 (by positivity)
  have hball : ∀ x, u x 0 ^ 2 + u x 1 ^ 2 + u x 2 ^ 2 < 1 := fun x => by
    have h : u x ∈ ball (0 : E3) 1 := by
      rw [← OpenPartialHomeomorph.univBall_target _ one_pos]
      exact u.map_source (by simp [hu])
    rw [← norm_sq, mem_ball_zero_iff] at *
    exact pow_lt_one₀ (norm_nonneg _) h two_ne_zero
  refine ⟨fun x => scale ρ ε (u (scale l 1 x)), fun x => ?_, fun x => ?_, fun x y h => ?_,
    fun x => ?_, fun x => ?_, ⟨fun z => ε * (z / √(1 + z ^ 2)), fun z z' h => ?_, ?_, fun z => ?_⟩,
    fun x y h => ?_⟩
  · exact (scale ρ ε).contMDiff.contMDiffAt.comp x
      ((hus _).comp x (scale l 1).contMDiff.contMDiffAt)
  · exact (hsp hρ0 hε _).comp (g := scale ρ ε) (f := u ∘ scale l 1)
      ((hup _).comp (g := u) (f := scale l 1) (hsp hl0 one_pos x)
        ((hus _).mdifferentiableAt (by simp)) (scale l 1).differentiableAt.mdifferentiableAt)
      (scale ρ ε).differentiableAt.mdifferentiableAt
      (((hus _).comp x (scale l 1).contMDiff.contMDiffAt).mdifferentiableAt (by simp))
  · exact scale_injective hl0.ne' one_ne_zero (u.injOn (by simp [hu]) (by simp [hu])
      (scale_injective hρ0.ne' hε.ne' h))
  · have h := hball (scale l 1 x)
    dsimp only
    rw [scale_apply ρ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    set v := u (scale l 1 x)
    have h2 : |v 2| < 1 := (sq_lt_one_iff_abs_lt_one _).1
      (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])
    refine ⟨?_, ?_⟩
    · rw [mul_pow, mul_pow, ← mul_add]
      exact (mul_lt_iff_lt_one_right (by positivity)).2 (by nlinarith [sq_nonneg (v 2)])
    · rw [abs_mul, abs_of_pos hε]
      exact (mul_lt_iff_lt_one_right hε).2 h2
  · dsimp only
    rw [hb]
    simp [hρ0.ne', hl0.ne', (hD x).ne']
  · dsimp only
    rw [← Real.sin_arctan, ← Real.sin_arctan]
    refine mul_lt_mul_of_pos_left (Real.strictMonoOn_sin ?_ ?_ (Real.arctan_strictMono h)) hε
    · exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    · exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  · exact continuous_const.mul (continuous_id.div (by fun_prop)
      fun z => (Real.sqrt_pos.2 (by positivity)).ne')
  · dsimp only
    rw [hb, norm_sq, scale_apply]
    ext i
    fin_cases i <;> simp [div_eq_inv_mul]
  · dsimp only
    have hr : √(1 + ‖scale l 1 !₂[x, y, 0]‖ ^ 2) = l * ρ := by
      rw [norm_sq, scale_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      linear_combination (l ^ 2) * h - hl2
    rw [hb, hr]
    ext i
    fin_cases i <;> simp <;> field_simp

/-- A smooth function of the horizontal coordinates: it is `1` over the disc of radius `1 / 2` and
`0` outside the unit disc. -/
def bump (y : E3) : ℝ := Real.smoothTransition ((1 - (y 0 ^ 2 + y 1 ^ 2)) * (4 / 3))

/-- The parameter of the curve at which a point of the box is put, called its rise: near the axis it
lies on the side `κ` of zero, and outside the unit disc it is the height of the point. -/
def rise (κ ε : ℝ) (y : E3) : ℝ := y 2 * (1 - bump y / 2) + κ * ε * bump y / 2

/-- The box bent along the curve `c`: a point goes to the point of the curve at its rise, moved
by its horizontal coordinates. -/
def bend (c : ℝ → ℝ × ℝ × ℝ) (κ ε : ℝ) (y : E3) : E3 :=
  ofCoords3 (c (rise κ ε y) + (y 0, y 1, 0))

theorem bump_nonneg (y : E3) : 0 ≤ bump y := Real.smoothTransition.nonneg _

theorem bump_le_one (y : E3) : bump y ≤ 1 := Real.smoothTransition.le_one _

theorem contDiff_bump : ContDiff ℝ ∞ bump := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y : E3 => y i) := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (((hp 0).pow 2).add ((hp 1).pow 2))).mul contDiff_const)

theorem contDiff_rise (κ ε : ℝ) : ContDiff ℝ ∞ (rise κ ε) :=
  (((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff).mul
    (contDiff_const.sub (contDiff_bump.div_const 2))).add
      ((contDiff_const.mul contDiff_bump).div_const 2)

/-- In a box of height `ε` the rise lies between `-ε` and `ε`. -/
theorem abs_rise_lt {κ ε : ℝ} (hκ : |κ| = 1) {y : E3} (hy : |y 2| < ε) : |rise κ ε y| < ε := by
  have h0 := bump_nonneg y
  have h1 := bump_le_one y
  have hε : 0 < ε := (abs_nonneg _).trans_lt hy
  calc |rise κ ε y| ≤ |y 2| * (1 - bump y / 2) + ε * bump y / 2 := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_div, abs_mul, abs_mul, hκ, abs_of_pos hε, abs_of_nonneg h0, one_mul,
          abs_of_nonneg (by linarith : 0 ≤ 1 - bump y / 2), abs_two]
    _ < ε * (1 - bump y / 2) + ε * bump y / 2 := by
        have := mul_lt_mul_of_pos_right hy (by linarith : 0 < 1 - bump y / 2)
        linarith
    _ = ε := by ring

/-- Near the axis the rise lies on one side of zero. -/
theorem rise_pos {κ ε : ℝ} (hκ : |κ| = 1) {y : E3} (hy : |y 2| < ε)
    (h : y 0 ^ 2 + y 1 ^ 2 ≤ 1 / 4) : 0 < κ * rise κ ε y := by
  have hb : bump y = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hκ2 : κ * κ = 1 := by rw [← abs_mul_abs_self, hκ, one_mul]
  have h1 : -ε < κ * y 2 := by
    have : |κ * y 2| < ε := by rwa [abs_mul, hκ, one_mul]
    exact (abs_lt.1 this).1
  rw [rise, hb]
  linear_combination h1 / 2 - ε / 2 * hκ2

/-- Points with the same horizontal coordinates and the same rise are equal. -/
theorem eq_of_rise_eq {κ ε : ℝ} {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h : rise κ ε x = rise κ ε y) : x = y := by
  have hb : bump x = bump y := by rw [bump, bump, h0, h1]
  have h2 : x 2 = y 2 := by
    rw [rise, rise, hb] at h
    exact mul_right_cancel₀ (by linarith [bump_le_one y] : 1 - bump y / 2 ≠ 0)
      (add_right_cancel h)
  ext i
  fin_cases i
  exacts [h0, h1, h2]

theorem coords3_bend (c : ℝ → ℝ × ℝ × ℝ) (κ ε : ℝ) (y : E3) :
    Knot.coords3 (bend c κ ε y) = c (rise κ ε y) + (y 0, y 1, 0) :=
  coords3_ofCoords3 _

theorem contDiffAt_bend {c : ℝ → ℝ × ℝ × ℝ} {κ ε : ℝ} {y : E3}
    (hc : ContDiffAt ℝ ∞ c (rise κ ε y)) : ContDiffAt ℝ ∞ (bend c κ ε) y := by
  have hp : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun y : E3 => y i) y := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.contDiffAt
  exact ofCoords3.contDiff.contDiffAt.comp y
    ((hc.comp y (contDiff_rise κ ε).contDiffAt).add
      ((hp 0).prodMk ((hp 1).prodMk contDiffAt_const)))

/-- The rate of the rise in the vertical direction. -/
theorem fderiv_rise_single (κ ε : ℝ) (y : E3) :
    fderiv ℝ (rise κ ε) y (EuclideanSpace.single 2 1) = 1 - bump y / 2 := by
  have h := ((contDiff_rise κ ε).differentiable (by simp) y).hasFDerivAt.hasLineDerivAt
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  refine h.unique ?_
  have hl : (fun t : ℝ => rise κ ε (y + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) =
      fun t => (y 2 + t) * (1 - bump y / 2) + κ * ε * bump y / 2 := by
    funext t
    simp [rise, bump]
  rw [HasLineDerivAt, hl]
  simpa using (((hasDerivAt_id (0 : ℝ)).const_add (y 2)).mul_const (1 - bump y / 2)).add_const
    (κ * ε * bump y / 2)

theorem det_fderiv_bend {c : ℝ → ℝ × ℝ × ℝ} {κ ε : ℝ} {y : E3}
    (hc : DifferentiableAt ℝ c (rise κ ε y)) :
    LinearMap.det (fderiv ℝ (bend c κ ε) y).toLinearMap =
      (deriv c (rise κ ε y)).2.2 * (1 - bump y / 2) := by
  set l := fderiv ℝ (rise κ ε) y with hl
  have h1 : HasFDerivAt (rise κ ε) l y :=
    ((contDiff_rise κ ε).differentiable (by simp) y).hasFDerivAt
  have h : HasFDerivAt (bend c κ ε) (ofCoords3.comp (l.smulRight (deriv c (rise κ ε y)) +
      (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).prod
        ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).prod 0))) y :=
    ofCoords3.hasFDerivAt.comp y
      (((hc.hasDerivAt.hasFDerivAt.comp y h1).congr_fderiv
        (ContinuousLinearMap.ext fun x => by simp)).add
        ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.prodMk
          ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.prodMk
            (hasFDerivAt_const 0 y))))
  rw [h.fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three, ← fderiv_rise_single κ ε y, ← hl]
  simp [LinearMap.toMatrix_apply, ofCoords3_apply]
  ring

end Published2.Links.Meridian

end
