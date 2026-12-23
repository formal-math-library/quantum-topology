/-
A field normal to tori that turns beside them, and a structure that is a product at a point alone.
-/
import Canon.TopologicalTheories.Excision.StandardCobordism
import Canon.Lemmas.TopologicalTheories.Excision.LineModel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Conditions on the tori and in a band

An adapted field is the normal of the two tori and is free beside them: a field that starts to turn
at height zero is adapted.  A product field is a product in a band around the four rays `Im u² = 0`
of the neck: the structure that turns along the real rays is a product around the origin of the
plane alone, and does not satisfy the condition.

## Main results

* `GaugeAnalysis.Excision.isPositiveNormal_twistingField`: the field that turns beside the tori.
* `GaugeAnalysis.Excision.not_isNearCore_rayTurned`: a product around the origin alone is not enough.
-/

open scoped Manifold ContDiff Matrix
open Set InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision FarTopology.Excision.LineModel

noncomputable section

namespace GaugeAnalysis.Excision

/-- The height as a direction of space. -/
def upMap : ℝ →L[ℝ] Coord 3 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 2 1)

/-- Two flattened collars along the third axis. -/
def upCollar (_ : Fin 2) (p : TorusLine) : Coord 3 := upMap p.2

/-- The derivative of a flattened collar. -/
theorem hasMFDerivAt_upCollar (k : Fin 2) (p : TorusLine) :
    HasMFDerivAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (upCollar k) p
      (upMap.comp (ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ℝ)) :=
  upMap.hasFDerivAt.hasMFDerivAt.comp p (hasMFDerivAt_snd p)

/-- The field that turns from the third axis to the first with the height as angle. -/
def twistingField : OrbifoldField flatMetric where
  toFun _ x := pt (Real.sin (x 2)) 0 (Real.cos (x 2))
  contDiffOn_toFun _ := by
    have h : ContDiff ℝ ∞ fun x : Coord 3 => x 2 := by fun_prop
    refine ((contDiff_piLp' 2 fun k => ?_).contDiffOn)
    fin_cases k
    · exact Real.contDiff_sin.comp h
    · exact contDiff_const
    · exact Real.contDiff_cos.comp h
  unit _ x _ := by
    simp [flatMetric, Matrix.one_apply, Fin.sum_univ_three, pt, ← sq]
  fderiv_lift i j U ψ hl r hr := by
    simp [(smoothAtlas_lift hl hr).1.fderiv_eq, (smoothAtlas_lift hl hr).2, fderiv_id]

/-- **It is the positive normal of the tori.** -/
theorem isPositiveNormal_twistingField :
    TorusExcision.IsAdapted.IsPositiveNormal upCollar twistingField := by
  intro i x _ k θ e v w h hv
  rw [(hasMFDerivAt_upCollar k _).mfderiv, show (smoothAtlas 3).chart i = id from rfl,
    mfderiv_id] at hv
  have hx : x = 0 := e.trans (map_zero upMap)
  rw [show v = upMap h from hv, hx]
  simp [OrbifoldField.flat, twistingField, flatMetric, Matrix.one_apply, pt, upMap]

/-- Beside the tori it is not the derivative in the height. -/
theorem twistingField_ne (k : Fin 2) (θ : Circle × Circle) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) ((smoothAtlas 3).chart ()) (upCollar k (θ, s))
        (twistingField.toFun () (upCollar k (θ, s))) ≠
      mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (upCollar k) (θ, s) ((0, 0), (1 : ℝ)) := by
  intro h1
  rw [(hasMFDerivAt_upCollar k _).mfderiv, show (smoothAtlas 3).chart () = id from rfl,
    mfderiv_id] at h1
  have h2 := congrArg (fun v : Coord 3 => v 0) (show
    twistingField.toFun () (upCollar k (θ, s)) = upMap 1 from h1)
  have h3 : Real.sin s = 0 := by simpa [twistingField, upCollar, upMap, pt] using h2
  exact (Real.sin_pos_of_pos_of_lt_pi hs (hs1.trans (by linarith [Real.two_le_pi]))).ne' h3

/-- The plane of the neck as the first two axes of four-space. -/
def coreMap : ℂ →L[ℝ] Coord 4 :=
  Complex.reCLM.smulRight (EuclideanSpace.single 0 1) +
    Complex.imCLM.smulRight (EuclideanSpace.single 1 1)

/-- A flattened neck. -/
def flatNeck (q : (Circle × Circle) × ℂ) : Coord 4 := coreMap q.2

/-- The derivative of the flattened neck. -/
theorem hasMFDerivAt_flatNeck (q : (Circle × Circle) × ℂ) :
    HasMFDerivAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) flatNeck q
      (coreMap.comp (ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ℂ)) :=
  coreMap.hasFDerivAt.hasMFDerivAt.comp q (hasMFDerivAt_snd q)

/-- The structure that exchanges the plane of the neck with the other two axes. -/
def exchangeJ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0]

/-- The angle of turning: zero for `|t| ≤ 1` and a quarter turn from `t² = 2` on. -/
def rayAngle (t : ℝ) : ℝ := Real.pi / 2 * Real.smoothTransition (t ^ 2 - 1)

/-- The standard structure near the origin of the plane, turned far along the real rays. -/
def rayTurned : ComplexField lineMetric where
  toFun _ z := Real.cos (rayAngle (z 0)) • FlatChart.flatJ + Real.sin (rayAngle (z 0)) • exchangeJ
  contDiffOn_toFun _ μ ν := by
    have h : ContDiff ℝ ∞ fun z : Coord 4 => rayAngle (z 0) :=
      contDiff_const.mul (Real.smoothTransition.contDiff.comp
        ((contDiff_id.pow 2).sub contDiff_const |>.comp (by fun_prop)))
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (((Real.contDiff_cos.comp h).mul contDiff_const).add
      ((Real.contDiff_sin.comp h).mul contDiff_const)).contDiffOn
  square _ z _ := by
    have := Real.sin_sq_add_cos_sq (rayAngle (z 0))
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [FlatChart.flatJ, exchangeJ, Matrix.mul_apply, Fin.sum_univ_four] <;> linarith
  orthogonal _ z _ := by
    have := Real.sin_sq_add_cos_sq (rayAngle (z 0))
    show (_ + _)ᵀ * 1 * _ = 1
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [FlatChart.flatJ, exchangeJ, Matrix.mul_apply, Fin.sum_univ_four] <;> linarith
  positive _ z _ v u := by
    generalize Real.cos (rayAngle (z 0)) = c
    generalize Real.sin (rayAngle (z 0)) = s
    have key : (Matrix.of ![v, (c • FlatChart.flatJ + s • exchangeJ) *ᵥ v, u,
        (c • FlatChart.flatJ + s • exchangeJ) *ᵥ u]).det =
        (c ^ 2 + s ^ 2) * (v 0 * u 3 + v 1 * u 2 - v 2 * u 1 - v 3 * u 0) ^ 2 +
          (c * (v 0 * u 2 - v 1 * u 3 - v 2 * u 0 + v 3 * u 1) +
            s * (v 1 * u 0 - v 0 * u 1 + v 3 * u 2 - v 2 * u 3)) ^ 2 := by
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, FlatChart.flatJ, exchangeJ, dotProduct,
        Fin.succAbove]
      ring
    rw [key]
    positivity
  comm_lift i j U ψ hl r hr := by simp [(lift_eq hl hr).1, (lift_eq hl hr).2]

/-- Within distance one of the origin it multiplies the plane by `i`. -/
theorem product_near_origin_rayTurned {u : ℂ} (hu : ‖u‖ < 1) (c : ℂ) :
    WithLp.toLp 2 (rayTurned.toFun (0 : Fin 3) (coreMap u) *ᵥ fun μ => coreMap c μ) =
      coreMap (Complex.I * c) := by
  have hz : rayAngle u.re = 0 := by
    have h1 := (Complex.abs_re_le_norm u).trans_lt hu
    rw [rayAngle, Real.smoothTransition.zero_of_nonpos, mul_zero]
    nlinarith [abs_lt.1 h1]
  refine coord_ext fun l => ?_
  fin_cases l <;>
    simp [rayTurned, hz, FlatChart.flatJ, exchangeJ, coreMap, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]

/-- **It is no product near the core**: on the real ray, at distance two, it leaves the plane. -/
theorem not_isNearCore_rayTurned :
    ¬ TorusExcision.StandardCobordism.IsProductField.IsNearCore flatNeck rayTurned := by
  rintro ⟨ε, hε, _, k, -, h⟩
  have h1 := (h (0 : Fin 3) (coreMap 2) (mem_univ _) ((1 : Circle), (1 : Circle)) 2
    (by simpa [sq] using hε) rfl (coreMap 1)).2 1
  rw [(hasMFDerivAt_flatNeck _).mfderiv, show lineAtlas.chart (0 : Fin 3) = id from rfl,
    mfderiv_id] at h1
  have hz : rayAngle 2 = Real.pi / 2 := by
    rw [rayAngle, Real.smoothTransition.one_of_one_le (by norm_num), mul_one]
  have h2 : (WithLp.toLp 2 (rayTurned.toFun (0 : Fin 3) (coreMap 2) *ᵥ fun μ => coreMap 1 μ) :
      Coord 4) = coreMap (k 2 1) := h1 rfl
  have h3 := congrArg (fun v : Coord 4 => v 2) h2
  simp [rayTurned, hz, FlatChart.flatJ, exchangeJ, coreMap, Matrix.mulVec, dotProduct] at h3

end GaugeAnalysis.Excision

end
