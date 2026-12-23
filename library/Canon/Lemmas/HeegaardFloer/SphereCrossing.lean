/-
A crossing of two curves on the equatorial sphere of the 3-sphere.
-/
import Canon.Lemmas.HeegaardFloer.SphereEmbedding
import Canon.Lemmas.Kuperberg.FramedSphere
import Canon.Lemmas.Manifold3.UnknotDiagram
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# A crossing of two curves of the Riemann sphere on the equatorial sphere

The Riemann sphere is embedded onto the equatorial sphere `x₁ = 0` of the unit sphere of `ℝ⁴`,
the Heegaard surface of the splitting into the hemispheres `0 ≤ x₁` and `x₁ ≤ 0`.  The images of
the unit circle and of the real line, two great circles, cross at the image of the point `1`
with the sign `-1`, for the standard orientation of the 3-sphere; the velocities of the two
curves there are `i` and `1`.

## Main results

* `HeegaardFloer.SphereDiagram.equatorTurn`: a chart of the 3-sphere which straightens the
  equatorial sphere and the two great circles.
* `HeegaardFloer.SphereDiagram.isHeegaardCrossing_unitCircle_realLine`: the crossing.
* `HeegaardFloer.SphereDiagram.deriv_chartAt_unitCircle`,
  `HeegaardFloer.SphereDiagram.deriv_chartAt_realLine`: the two velocities.
-/

noncomputable section

namespace HeegaardFloer

namespace SphereDiagram

open Set Metric Topology Filter Manifold3 Manifold3.UnknotDiagram
open Canon.Models.RiemannSphereOnePoint

open scoped Manifold ContDiff Real

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold

/-! ### A chart of the 3-sphere at the point `(0, 0, 1, 0)` of the equatorial sphere -/

/-- The rotation `(w₀, w₁, w₂, w₃) ↦ (-w₁, w₀, -w₃, w₂)` of `ℝ⁴`. -/
def turn : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => !₂[-w 1, w 0, -w 3, w 2]
      map_add' := fun w w' => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c w => by
        ext i
        fin_cases i <;> simp }

theorem turn_apply (w : EuclideanSpace ℝ (Fin 4)) : turn w = !₂[-w 1, w 0, -w 3, w 2] := rfl

/-- The rotation keeps the norm. -/
theorem norm_turn (w : EuclideanSpace ℝ (Fin 4)) : ‖turn w‖ = ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_four,
    turn_apply]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- The rotation is injective. -/
theorem turn_injective : Function.Injective turn := by
  intro w w' h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h
  have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h
  simp only [turn_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  ext i
  fin_cases i
  · exact h1
  · exact neg_injective h0
  · exact h3
  · exact neg_injective h2

/-- A chart of the 3-sphere around the point `(0, 0, 1, 0)`: the chart
`Kuperberg.equatorChart`, which straightens the sphere `x₀ = 0`, followed by the rotation
`turn`; it straightens the equatorial sphere `x₁ = 0`. -/
def equatorTurn (v : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨turn (Kuperberg.equatorChartMap v), mem_sphere_zero_iff_norm.2
    ((norm_turn _).trans (Kuperberg.norm_equatorChartMap v))⟩

theorem coe_equatorTurn (v : EuclideanSpace ℝ (Fin 3)) :
    (equatorTurn v : EuclideanSpace ℝ (Fin 4)) = turn (Kuperberg.equatorChartMap v) := rfl

/-- The chart is smooth. -/
theorem contMDiff_equatorTurn : ContMDiff (𝓡 3) (𝓡 3) ∞ equatorTurn := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere (n := 3)
    (contMDiff_iff_contDiff.2 (turn.contDiff.comp Kuperberg.contDiff_equatorChartMap))
    fun v => mem_sphere_zero_iff_norm.2 ((norm_turn _).trans (Kuperberg.norm_equatorChartMap v))

/-- The chart is injective. -/
theorem equatorTurn_injective : Function.Injective equatorTurn := fun _ _ h =>
  Kuperberg.equatorChartMap_injective (turn_injective (congrArg Subtype.val h))

/-- The chart preserves orientation, for the standard orientations of `ℝ³` and of the
3-sphere. -/
theorem equatorTurn_preserves :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) equatorTurn := by
  intro v
  have hf : MDifferentiableAt (𝓡 3) (𝓡 3) equatorTurn v :=
    contMDiff_equatorTurn.mdifferentiableAt (by simp)
  have hfE : MDifferentiableAt (𝓡 3) (𝓡 3) Kuperberg.equatorChart v :=
    Kuperberg.contMDiff_equatorChart.mdifferentiableAt (by simp)
  have hE := Kuperberg.equatorChart_preserves v
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3 hfE] at hE
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3 hf]
  have hfd : ∀ e : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun y => ((equatorTurn y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4))) v e = turn (fderiv ℝ Kuperberg.equatorChartMap v e) := by
    intro e
    have h1 : HasFDerivAt (fun y => turn (Kuperberg.equatorChartMap y))
        (turn.comp (fderiv ℝ Kuperberg.equatorChartMap v)) v :=
      turn.hasFDerivAt.comp v (Kuperberg.differentiableAt_equatorChartMap v).hasFDerivAt
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) => L e)
      h1.fderiv
  have hcons : (Fin.cons
      ((equatorTurn v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
        (fun j : Fin 3 => fderiv ℝ
            (fun y => ((equatorTurn y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
            EuclideanSpace ℝ (Fin 4))) v
          (EuclideanSpace.single j (1 : ℝ))) : Fin 4 → EuclideanSpace ℝ (Fin 4)) =
      ![turn (Kuperberg.equatorChartMap v),
        turn (fderiv ℝ Kuperberg.equatorChartMap v (EuclideanSpace.single 0 1)),
        turn (fderiv ℝ Kuperberg.equatorChartMap v (EuclideanSpace.single 1 1)),
        turn (fderiv ℝ Kuperberg.equatorChartMap v (EuclideanSpace.single 2 1))] := by
    ext j : 1
    fin_cases j
    · rfl
    · exact hfd _
    · exact hfd _
    · exact hfd _
  have hconsE : (Fin.cons
      ((Kuperberg.equatorChart v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4))
        (fun j : Fin 3 => fderiv ℝ
            (fun y => ((Kuperberg.equatorChart y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
            EuclideanSpace ℝ (Fin 4))) v
          (EuclideanSpace.single j (1 : ℝ))) : Fin 4 → EuclideanSpace ℝ (Fin 4)) =
      ![Kuperberg.equatorChartMap v,
        fderiv ℝ Kuperberg.equatorChartMap v (EuclideanSpace.single 0 1),
        fderiv ℝ Kuperberg.equatorChartMap v (EuclideanSpace.single 1 1),
        fderiv ℝ Kuperberg.equatorChartMap v (EuclideanSpace.single 2 1)] := by
    ext j : 1
    fin_cases j <;> rfl
  rw [hconsE, det_basisFun_fin_four] at hE
  rw [hcons, det_basisFun_fin_four]
  refine lt_of_lt_of_eq hE ?_
  simp only [turn_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! ### Two curves on the Riemann sphere -/

/-- The unit circle of the plane, as a closed curve on the Riemann sphere. -/
def unitCircle (u : Circle) : OnePoint ℂ := ((u : ℂ) : OnePoint ℂ)

/-- The real line with the point at infinity, as a closed curve on the Riemann sphere: the point
`u = exp (i φ)` of the circle goes to `tan (φ / 2) = Im u / (1 + Re u)`, and the point `-1`
to `∞`. -/
def realLine (u : Circle) : OnePoint ℂ :=
  if (u : ℂ).re = -1 then OnePoint.infty else ((((u : ℂ).im / (1 + (u : ℂ).re) : ℝ) : ℂ) :
    OnePoint ℂ)

/-- The real and the imaginary part of a point of the circle. -/
theorem circle_sq_add_sq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe u
  rw [Complex.normSq_apply] at h
  rw [sq, sq]
  exact h

/-- The image of the unit circle is the great circle `u ↦ (0, 0, Re u, Im u)`. -/
theorem coe_embed_unitCircle (u : Circle) :
    ((embed (unitCircle u) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, (u : ℂ).re, (u : ℂ).im] := by
  rw [unitCircle, coe_embed_coe, planeVec_eq]
  have h := circle_sq_add_sq u
  rw [h]
  ext i
  fin_cases i <;> simp <;> ring

/-- The image of the real line is the great circle `u ↦ (-Re u, 0, Im u, 0)`. -/
theorem coe_embed_realLine (u : Circle) :
    ((embed (realLine u) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[-(u : ℂ).re, 0, (u : ℂ).im, 0] := by
  have h := circle_sq_add_sq u
  by_cases hu : (u : ℂ).re = -1
  · have him : (u : ℂ).im = 0 := by
      rw [hu] at h
      have h2 : (u : ℂ).im ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 h2
    rw [realLine, if_pos hu]
    change ((embed OnePoint.infty : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = _
    rw [embed_infty, coe_zPt, hu, him, neg_neg]
  · have h1 : 1 + (u : ℂ).re ≠ 0 := fun h0 => hu (by linarith)
    rw [realLine, if_neg hu, coe_embed_coe, planeVec_eq, Complex.ofReal_re, Complex.ofReal_im]
    have hden : ((u : ℂ).im / (1 + (u : ℂ).re)) ^ 2 + 0 ^ 2 + 1 = 2 / (1 + (u : ℂ).re) := by
      field_simp
      linear_combination h
    have hnum : ((u : ℂ).im / (1 + (u : ℂ).re)) ^ 2 + 0 ^ 2 - 1 =
        -2 * (u : ℂ).re / (1 + (u : ℂ).re) := by
      field_simp
      linear_combination h
    rw [hden, hnum]
    ext i
    fin_cases i
    · change 1 * (-2 * (u : ℂ).re / (1 + (u : ℂ).re)) / (2 / (1 + (u : ℂ).re)) = -(u : ℂ).re
      field_simp
    · rfl
    · change 2 * ((u : ℂ).im / (1 + (u : ℂ).re)) / (2 / (1 + (u : ℂ).re)) = (u : ℂ).im
      field_simp
    · change 1 * (2 * 0) / (2 / (1 + (u : ℂ).re)) = (0 : ℝ)
      simp

/-- The image of the unit circle is a simple closed curve of the 3-sphere. -/
theorem isEmbedding_embed_unitCircle : IsEmbedding (embed ∘ unitCircle) := by
  have hre : Continuous fun u : Circle => (u : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun u : Circle => (u : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  have hc : Continuous (embed ∘ unitCircle) := by
    refine continuous_induced_rng.2 ?_
    have he : (Subtype.val ∘ embed ∘ unitCircle : Circle → EuclideanSpace ℝ (Fin 4)) =
        fun u : Circle => !₂[0, 0, (u : ℂ).re, (u : ℂ).im] := funext coe_embed_unitCircle
    rw [he]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · exact hre
    · exact him
  refine (hc.isClosedEmbedding fun u u' h => ?_).isEmbedding
  have h' := congrArg (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) h
  simp only [Function.comp_apply, coe_embed_unitCircle] at h'
  exact Circle.ext (Complex.ext (congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 2) h')
    (congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 3) h'))

/-- The image of the real line is a simple closed curve of the 3-sphere. -/
theorem isEmbedding_embed_realLine : IsEmbedding (embed ∘ realLine) := by
  have hre : Continuous fun u : Circle => (u : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun u : Circle => (u : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  have hc : Continuous (embed ∘ realLine) := by
    refine continuous_induced_rng.2 ?_
    have he : (Subtype.val ∘ embed ∘ realLine : Circle → EuclideanSpace ℝ (Fin 4)) =
        fun u : Circle => !₂[-(u : ℂ).re, 0, (u : ℂ).im, 0] := funext coe_embed_realLine
    rw [he]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hre.neg
    · exact continuous_const
    · exact him
    · exact continuous_const
  refine (hc.isClosedEmbedding fun u u' h => ?_).isEmbedding
  have h' := congrArg (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) h
  simp only [Function.comp_apply, coe_embed_realLine] at h'
  exact Circle.ext (Complex.ext
    (neg_injective (congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 0) h'))
    (congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 2) h'))

/-! ### The crossing of the unit circle and the real line -/

/-- The cosine of `2 arctan r`. -/
theorem cos_two_mul_arctan (r : ℝ) : Real.cos (2 * Real.arctan r) = (1 - r ^ 2) / (1 + r ^ 2) := by
  have h : (0 : ℝ) < 1 + r ^ 2 := by positivity
  rw [Real.cos_two_mul, Real.cos_sq_arctan]
  field_simp
  ring

/-- The sine of `2 arctan r`. -/
theorem sin_two_mul_arctan (r : ℝ) : Real.sin (2 * Real.arctan r) = 2 * r / (1 + r ^ 2) := by
  have h : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have hs0 : 0 < √(1 + r ^ 2) := Real.sqrt_pos.2 h
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  field_simp
  rw [Real.sq_sqrt h.le]

/-- The angle `2 arctan (2 x)` lies strictly between `-π` and `π` and has the sign of `x`. -/
theorem abs_two_mul_arctan_lt (x : ℝ) :
    |2 * Real.arctan (2 * x)| < π ∧ 0 ≤ x * (2 * Real.arctan (2 * x)) := by
  have h1 := Real.neg_pi_div_two_lt_arctan (2 * x)
  have h2 := Real.arctan_lt_pi_div_two (2 * x)
  refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
  rcases le_total 0 x with hx | hx
  · exact mul_nonneg hx (mul_nonneg zero_le_two (Real.arctan_nonneg.2 (by linarith)))
  · have h3 : Real.arctan (2 * x) ≤ 0 := by
      have := Real.arctan_strictMono.monotone (show 2 * x ≤ 0 by linarith)
      rwa [Real.arctan_zero] at this
    exact mul_nonneg_of_nonpos_of_nonpos hx (by linarith)

/-- **A crossing on the equatorial sphere.** For the splitting of the 3-sphere into the
hemispheres `0 ≤ x₁` and `x₁ ≤ 0` and its standard orientation, the images of the unit circle
and of the real line of the Riemann sphere cross at the image of the point `1` with the sign
`-1`. -/
theorem isHeegaardCrossing_unitCircle_realLine :
    IsHeegaardCrossing (Manifold.sphereOrientation 3) lower upper (embed ∘ unitCircle)
      (embed ∘ realLine) 1 (Circle.exp (π / 2)) (-1) := by
  have hden : ∀ v : EuclideanSpace ℝ (Fin 3), 0 < 4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1 :=
    Kuperberg.equatorChartDen_pos
  have hone : ∀ v : EuclideanSpace ℝ (Fin 3),
      (equatorTurn v : EuclideanSpace ℝ (Fin 4)) 1 =
        -4 * v 2 / (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) := fun v => rfl
  refine ⟨⟨inferInstance, 0, isHeegaardSplitting⟩, isEmbedding_embed_unitCircle,
    isEmbedding_embed_realLine, ?_, ?_, equatorTurn, contMDiff_equatorTurn,
    equatorTurn_injective, equatorTurn_preserves, Subtype.ext ?_, Subtype.ext ?_, fun v => ?_,
    fun v => ?_, fun x => ?_, fun y => ?_⟩
  · rintro _ ⟨u, rfl⟩
    rw [mem_inter_iff, mem_lower_iff, mem_upper_iff, Function.comp_apply, coe_embed_unitCircle]
    exact ⟨le_rfl, le_rfl⟩
  · rintro _ ⟨u, rfl⟩
    rw [mem_inter_iff, mem_lower_iff, mem_upper_iff, Function.comp_apply, coe_embed_realLine]
    exact ⟨le_rfl, le_rfl⟩
  · rw [Function.comp_apply, coe_embed_unitCircle, coe_equatorTurn, turn_apply]
    ext i
    fin_cases i <;> simp [Kuperberg.equatorChartMap]
  · rw [Function.comp_apply, coe_embed_realLine, coe_equatorTurn, turn_apply, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    ext i
    fin_cases i <;> simp [Kuperberg.equatorChartMap]
  · rw [mem_lower_iff, hone]
    constructor
    · intro h
      by_contra hc
      have : -4 * v 2 / (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) < 0 :=
        div_neg_of_neg_of_pos (by linarith [not_le.1 hc]) (hden v)
      linarith
    · intro h
      exact div_nonneg (by linarith) (hden v).le
  · rw [mem_upper_iff, hone]
    constructor
    · intro h
      by_contra hc
      have : 0 < -4 * v 2 / (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) :=
        div_pos (by linarith [not_le.1 hc]) (hden v)
      linarith
    · intro h
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hden v).le
  · refine ⟨2 * Real.arctan (2 * x), (abs_two_mul_arctan_lt x).1, (abs_two_mul_arctan_lt x).2,
      Subtype.ext ?_⟩
    rw [Function.comp_apply, coe_embed_unitCircle, coe_equatorTurn, turn_apply, one_mul,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      cos_two_mul_arctan, sin_two_mul_arctan]
    have h : (0 : ℝ) < 1 + (2 * x) ^ 2 := by positivity
    have h' : (0 : ℝ) < 4 * (x ^ 2 + 0 ^ 2 + 0 ^ 2) + 1 := by positivity
    ext i
    fin_cases i
    · simp [Kuperberg.equatorChartMap]
    · simp [Kuperberg.equatorChartMap]
    · change -((4 * (x ^ 2 + 0 ^ 2 + 0 ^ 2) - 1) / (4 * (x ^ 2 + 0 ^ 2 + 0 ^ 2) + 1)) =
        (1 - (2 * x) ^ 2) / (1 + (2 * x) ^ 2)
      field_simp
      ring
    · change 4 * x / (4 * (x ^ 2 + 0 ^ 2 + 0 ^ 2) + 1) = 2 * (2 * x) / (1 + (2 * x) ^ 2)
      field_simp
      ring
  · refine ⟨-(2 * Real.arctan (2 * y)), by rw [abs_neg]; exact (abs_two_mul_arctan_lt y).1, ?_,
      Subtype.ext ?_⟩
    · have h := (abs_two_mul_arctan_lt y).2
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      linarith
    · rw [Function.comp_apply, coe_embed_realLine, coe_equatorTurn, turn_apply,
        ← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, add_comm (π / 2), Real.cos_add_pi_div_two,
        Real.sin_add_pi_div_two, Real.sin_neg, Real.cos_neg, cos_two_mul_arctan,
        sin_two_mul_arctan]
      have h : (0 : ℝ) < 1 + (2 * y) ^ 2 := by positivity
      have h' : (0 : ℝ) < 4 * (0 ^ 2 + y ^ 2 + 0 ^ 2) + 1 := by positivity
      ext i
      fin_cases i
      · change -(4 * y / (4 * (0 ^ 2 + y ^ 2 + 0 ^ 2) + 1)) =
          - - -(2 * (2 * y) / (1 + (2 * y) ^ 2))
        field_simp
        ring
      · simp [Kuperberg.equatorChartMap]
      · change -((4 * (0 ^ 2 + y ^ 2 + 0 ^ 2) - 1) / (4 * (0 ^ 2 + y ^ 2 + 0 ^ 2) + 1)) =
          (1 - (2 * y) ^ 2) / (1 + (2 * y) ^ 2)
        field_simp
        ring
      · simp [Kuperberg.equatorChartMap]

/-- The unit circle has velocity `i` at the point `1`, in the coordinate `z` of the Riemann
sphere. -/
theorem deriv_chartAt_unitCircle :
    deriv (fun θ : ℝ => chartAt ℂ (unitCircle 1) (unitCircle (1 * Circle.exp θ))) 0 =
      Complex.I := by
  have h1 : HasDerivAt (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
      (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (1 * Complex.I)) 0 :=
    HasDerivAt.cexp (HasDerivAt.mul_const (HasDerivAt.ofReal_comp (hasDerivAt_id 0)) Complex.I)
  have he : (fun θ : ℝ => chartAt ℂ (unitCircle 1) (unitCircle (1 * Circle.exp θ))) =
      fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I) := by
    funext θ
    change chartZero (((1 * Circle.exp θ : Circle) : ℂ) : OnePoint ℂ) = _
    rw [chartZero_coe, one_mul, Circle.coe_exp]
  rw [he, h1.deriv]
  simp

/-- The real line has velocity `1` at the point `1`, which is its point of parameter
`exp (i π / 2)`, in the coordinate `z` of the Riemann sphere. -/
theorem deriv_chartAt_realLine :
    deriv (fun θ : ℝ => chartAt ℂ (realLine (Circle.exp (π / 2)))
      (realLine (Circle.exp (π / 2) * Circle.exp θ))) 0 = 1 := by
  have hre : ∀ θ : ℝ, ((Circle.exp (π / 2) * Circle.exp θ : Circle) : ℂ).re = -Real.sin θ := by
    intro θ
    rw [← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, add_comm,
      Real.cos_add_pi_div_two]
  have him : ∀ θ : ℝ, ((Circle.exp (π / 2) * Circle.exp θ : Circle) : ℂ).im = Real.cos θ := by
    intro θ
    rw [← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, add_comm,
      Real.sin_add_pi_div_two]
  have hval : ∀ θ : ℝ, θ ∈ Ioo (-(π / 2)) (π / 2) →
      realLine (Circle.exp (π / 2) * Circle.exp θ) =
        (((Real.cos θ / (1 - Real.sin θ) : ℝ) : ℂ) : OnePoint ℂ) := by
    intro θ hθ
    have hcos := Real.cos_pos_of_mem_Ioo hθ
    have hne : ((Circle.exp (π / 2) * Circle.exp θ : Circle) : ℂ).re ≠ -1 := by
      rw [hre]
      intro h
      have h1 : Real.sin θ = 1 := by linarith
      have h2 := Real.sin_sq_add_cos_sq θ
      rw [h1] at h2
      have h3 : Real.cos θ ^ 2 = 0 := by linarith
      exact hcos.ne' (pow_eq_zero_iff two_ne_zero |>.1 h3)
    rw [realLine, if_neg hne, hre, him, ← sub_eq_add_neg]
  have h0 : realLine (Circle.exp (π / 2)) = (((1 : ℝ) : ℂ) : OnePoint ℂ) := by
    have := hval 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [Circle.exp_zero, mul_one, Real.cos_zero, Real.sin_zero, sub_zero, div_one] at this
    exact this
  have hd : HasDerivAt (fun θ : ℝ => Real.cos θ / (1 - Real.sin θ)) 1 0 := by
    have h1 := (Real.hasDerivAt_cos 0).div
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (Real.hasDerivAt_sin 0)) (by simp)
    refine h1.congr_deriv ?_
    simp
  have hd' : HasDerivAt (fun θ : ℝ => chartAt ℂ (realLine (Circle.exp (π / 2)))
      (realLine (Circle.exp (π / 2) * Circle.exp θ))) 1 0 := by
    have h2 := hd.ofReal_comp
    rw [Complex.ofReal_one] at h2
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show -(π / 2) < (0 : ℝ) by linarith [Real.pi_pos])
      (show (0 : ℝ) < π / 2 by linarith [Real.pi_pos])] with θ hθ
    rw [h0, hval θ hθ]
    exact chartZero_coe _
  exact hd'.deriv

end SphereDiagram

end HeegaardFloer
