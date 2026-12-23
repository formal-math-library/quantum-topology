/-
The visual measure at the centre of the hyperboloid model of hyperbolic 3-space.
-/
import Canon.Lemmas.Links2.StereographicMeasure
import Canon.Published2.VisualMeasure

/-!
# The visual measure in the boundary plane of the upper half-space

At the point `(1, 0, 0, 0)` of the hyperboloid, the point `(0, 1)` of the upper half-space, the
visual measure has the density `4 / (1 + |w|²)²` on the boundary plane, and the harmonic measure has
the density `1 / (π (1 + |w|²)²)`.
-/

open MeasureTheory

noncomputable section

namespace Published2.VisualMeasure

/-- The unit sphere of `ℝ³` as the sphere at infinity of the projective model: the vector `ξ` is the
point `(1, ξ)`. -/
private def idealPoint (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    KleinModel.idealSphere 3 :=
  ⟨Fin.cons 1 ξ.1.ofLp, by
    have h := EuclideanSpace.norm_sq_eq ξ.1
    rw [mem_sphere_zero_iff_norm.1 ξ.2] at h
    refine ⟨?_, rfl⟩
    rw [MinkowskiSpace.form, Matrix.toBilin'_apply]
    simp [Fin.sum_univ_succ, Matrix.diagonal_apply] at h ⊢
    linear_combination h⟩

private theorem measurable_idealPoint : Measurable idealPoint :=
  (measurable_pi_lambda _ fun i => by
    refine Fin.cases measurable_const (fun i => ?_) i
    simp only [Fin.cons_succ]
    fun_prop).subtype_mk

/-- The point of the sphere at infinity of the projective model that belongs to the complex number
`w` in the boundary plane of the upper half-space:
`(1 + |w|², 2 Re w, 2 Im w, |w|² - 1) / (1 + |w|²)`. -/
def boundaryPoint (w : ℂ) : KleinModel.idealSphere 3 :=
  idealPoint (Stereographic.spherePoint w)

theorem coe_boundaryPoint (w : ℂ) : (boundaryPoint w : Fin 4 → ℝ) =
    ![1, 2 * w.re / (1 + Complex.normSq w), 2 * w.im / (1 + Complex.normSq w),
      (Complex.normSq w - 1) / (1 + Complex.normSq w)] :=
  rfl

theorem measurable_boundaryPoint : Measurable boundaryPoint :=
  measurable_idealPoint.comp Stereographic.continuous_spherePoint.measurable

/-- The visual measure at the centre is the area measure of the unit sphere. -/
private theorem visualMeasure_single_eq : visualMeasure (Pi.single 0 1 : Fin 4 → ℝ) =
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map idealPoint := by
  have h (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      KleinModel.centralProjection ((Pi.single 0 1 : Fin 4 → ℝ) + Hyperboloid.parallelTransport
        (Pi.single 0 1) (Pi.single 0 1) (Fin.cons 0 ξ.1)) = idealPoint ξ := by
    have h0 : Hyperboloid.minkowskiForm (Pi.single 0 1 : Fin 4 → ℝ) (Fin.cons 0 ξ.1) = 0 := by
      simp [Hyperboloid.minkowskiForm]
    rw [Hyperboloid.parallelTransport, h0, zero_div, zero_smul, add_zero]
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [KleinModel.centralProjection, idealPoint]
  have hf : Measurable fun x : Fin 4 → ℝ => MinkowskiSpace.form 4 x x := by
    simp only [MinkowskiSpace.form, Matrix.toBilin'_apply]
    fun_prop
  have hs : MeasurableSet (KleinModel.idealSphere 3) :=
    (hf (measurableSet_singleton 0)).inter (measurable_pi_apply 0 (measurableSet_singleton 1))
  simp only [visualMeasure, h]
  change (Measure.map (Subtype.val ∘ idealPoint) _).comap _ = _
  rw [← Measure.map_map measurable_subtype_coe measurable_idealPoint,
    (MeasurableEmbedding.subtype_coe hs).comap_map]

/-- The visual measure at the centre, in the boundary plane. -/
theorem visualMeasure_single : visualMeasure (Pi.single 0 1 : Fin 4 → ℝ) =
    (volume.withDensity fun w : ℂ => ENNReal.ofReal (4 / (1 + Complex.normSq w) ^ 2)).map
      boundaryPoint := by
  rw [visualMeasure_single_eq, Stereographic.toSphere_eq_map,
    Measure.map_map measurable_idealPoint Stereographic.continuous_spherePoint.measurable]
  rfl

/-- The harmonic measure at the centre, in the boundary plane. -/
theorem harmonicMeasure_single : harmonicMeasure (Pi.single 0 1 : Fin 4 → ℝ) =
    (volume.withDensity fun w : ℂ =>
      ENNReal.ofReal (1 / (Real.pi * (1 + Complex.normSq w) ^ 2))).map boundaryPoint := by
  have h : visualMeasure (Pi.single 0 1 : Fin 4 → ℝ) Set.univ = ENNReal.ofReal (4 * Real.pi) := by
    rw [visualMeasure_single_eq, Measure.map_apply measurable_idealPoint MeasurableSet.univ,
      Set.preimage_univ, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
      EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_pow (by simp), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [harmonicMeasure, h, visualMeasure_single, ← Measure.map_smul, ← withDensity_smul]
  · congr 2
    ext w
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  · have hc : Continuous fun w : ℂ => 4 / (1 + Complex.normSq w) ^ 2 :=
      continuous_const.div ((continuous_const.add Complex.continuous_normSq).pow 2) fun w => by
        positivity [Complex.normSq_nonneg w]
    exact hc.measurable.ennreal_ofReal

end Published2.VisualMeasure
