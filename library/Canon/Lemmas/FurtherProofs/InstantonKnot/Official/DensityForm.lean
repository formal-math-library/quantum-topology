/-
Integrals of top forms which are given by their coefficients in the charts of a bifold metric.
-/
import Canon.InstantonFloer.Admissible.UniversalClass
import Canon.Lemmas.Analysis.AlternatingExterior
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.GeneralPosition
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.InnerProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Oriented

/-!
# Integrals of top forms

A top form on a closed three-manifold is given by its coefficients in the charts of an atlas.  If
these are a function times the density of the metric then its integral is that of the function for
the Riemannian volume.

## Main results

* `FurtherProofs.InstantonKnot.Official.apply_frame_of_hasCoefficient`: the value on the frames.
* `FurtherProofs.InstantonKnot.Official.exists_hasCoefficient`: existence.
* `FurtherProofs.InstantonKnot.Official.integral_of_hasCoefficient`: the integral.
-/

open scoped Manifold ContDiff Matrix
open Set Module Manifold InstantonWeb InstantonFloer.Admissible GaugeAnalysis GaugeAnalysis.Marking
  GaugeAnalysis.ConvexCharts MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {i : A.Index} {p : M} {ρ : A.Index → Coord 3 → ℝ} {φ : M → ℝ}

/-- The determinant of the coordinates of the frame. -/
theorem det_coordinates_frame (hp : p ∈ A.chart i '' A.domain i) :
    (Matrix.of fun μ j => coordinates A i p
      ((frameCover (I := I) g ho hA).toMetricFrame.frame j p) μ).det =
        (Real.sqrt (g.gram i (inv A i p)).det)⁻¹ := by
  obtain ⟨R, hR, h⟩ := exists_turn_chartFrame (I := I) g ho hA (baseChart (I := I) g ho hA p) i
    (mem_baseChart g ho hA p) hp
  have h1 : (Matrix.of fun μ j => coordinates A i p
      ((frameCover (I := I) g ho hA).toMetricFrame.frame j p) μ) =
        root g i (inv A i p) * Rᵀ := by
    ext μ j
    have h2 : (frameCover (I := I) g ho hA).toMetricFrame.frame j p =
      ∑ k, R j k • chartFrame (I := I) g i k p := h j
    rw [Matrix.of_apply, h2, map_sum, Matrix.mul_apply]
    simp only [map_smul, coordinates_chartFrame g (hA i) hp]
    simp [column, mul_comm]
  rw [h1, Matrix.det_mul, Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.1 hR).2,
    mul_one, ← inv_det_root g (inv_spec hp).1, inv_inv]

/-- The value of a top form on the frame and on the coordinate vectors of a chart. -/
theorem sqrt_mul_apply_frame (Ω : TangentSpace I p [⋀^Fin 3]→L[ℝ] ℝ)
    (hp : p ∈ A.chart i '' A.domain i) : Real.sqrt (g.gram i (inv A i p)).det *
      Ω (fun j => (frameCover (I := I) g ho hA).toMetricFrame.frame j p) =
        Ω fun k => (mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) (inv A i p) (EuclideanSpace.single k 1) :
          EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨L, hL, hL'⟩ := exists_equiv_coordinates (I := I) (hA i) hp
  set e : Basis (Fin 3) ℝ (TangentSpace I p) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map L.symm.toLinearEquiv
  set v := fun j => (frameCover (I := I) g ho hA).toMetricFrame.frame j p
  have h1 : e.det v = (Real.sqrt (g.gram i (inv A i p)).det)⁻¹ := by
    rw [← det_coordinates_frame (I := I) g ho hA hp, Basis.det_apply, ← hL]
    rfl
  have h2 := congrArg (fun f : TangentSpace I p [⋀^Fin 3]→ₗ[ℝ] ℝ => f v)
    (Ω.toAlternatingMap.eq_smul_basis_det e)
  have h3 : Ω v = Ω e * e.det v := h2
  have h4 : (⇑e : Fin 3 → TangentSpace I p) = fun k =>
      (mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) (inv A i p) (EuclideanSpace.single k 1) :
        EuclideanSpace ℝ (Fin 3)) := funext fun k => by
    refine Eq.trans ?_ (hL' _)
    simp [e]
  have h5 := Real.sqrt_pos.2 (g.posDef_gram i _ (inv_spec hp).1).det_pos
  rw [h3, h1, mul_left_comm, mul_inv_cancel₀ h5.ne', mul_one, h4]

section

variable (h : ∀ i, ∀ x ∈ A.domain i, ρ i x = Real.sqrt (g.gram i x).det * φ (A.chart i x))
include h

/-- The values of a top form at a point on the frame and on the coordinate vectors of the charts. -/
private theorem apply_frame_iff (Ω : TangentSpace I p [⋀^Fin 3]→L[ℝ] ℝ) :
    (∀ i, ∀ x ∈ A.domain i, A.chart i x = p → Ω (fun k =>
        (mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (EuclideanSpace.single k 1) :
          EuclideanSpace ℝ (Fin 3))) = ρ i x) ↔
      Ω (fun j => (frameCover (I := I) g ho hA).toMetricFrame.frame j p) = φ p := by
  refine ⟨fun h1 => ?_, ?_⟩
  · have hp := mem_baseChart (I := I) g ho hA p
    have hx := inv_spec hp
    have h2 := sqrt_mul_apply_frame g ho hA Ω hp
    rw [h1 _ _ hx.1 hx.2, h _ _ hx.1, hx.2] at h2
    exact mul_left_cancel₀ (Real.sqrt_pos.2 (g.posDef_gram _ _ hx.1).det_pos).ne' h2
  · rintro h2 i x hx rfl
    have h3 := sqrt_mul_apply_frame (I := I) g ho hA Ω ⟨x, hx, rfl⟩
    rw [inv_chart (injOn_chart (hA i) fun x hx => isFree_of_mem_domain hx) hx] at h3
    rw [h i x hx, ← h2, ← h3]

/-- **The value of a top form** on the frames from its coefficients in the charts. -/
theorem apply_frame_of_hasCoefficient {Ω : (p : M) → TangentSpace I p [⋀^Fin 3]→L[ℝ] ℝ}
    (hΩ : HasCoefficient Ω ρ) (p : M) :
    Ω p (fun j => (frameCover (I := I) g ho hA).toMetricFrame.frame j p) = φ p :=
  (apply_frame_iff g ho hA h (Ω p)).1 fun i x hx e => by subst e; exact hΩ i x hx

include ho hA in
/-- **A top form** whose coefficients in the charts are a function times the density. -/
theorem exists_hasCoefficient :
    ∃ Ω : (p : M) → TangentSpace I p [⋀^Fin 3]→L[ℝ] ℝ, HasCoefficient Ω ρ := by
  have h1 (p : M) : ∃ Ω : TangentSpace I p [⋀^Fin 3]→L[ℝ] ℝ,
      Ω (fun j => (frameCover (I := I) g ho hA).toMetricFrame.frame j p) = φ p := by
    obtain ⟨b, hb⟩ := (frameCover (I := I) g ho hA).toMetricFrame.exists_basis_eq_frame p
    let e : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := b
    let D : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ :=
      { toMultilinearMap := e.det.toMultilinearMap
        cont := MultilinearMap.continuous_of_finiteDimensional_real e.det.toMultilinearMap
        map_eq_zero_of_eq' := e.det.map_eq_zero_of_eq }
    refine ⟨φ p • D, ?_⟩
    show φ p * b.det _ = φ p
    rw [← funext hb, b.det_self, mul_one]
  choose Ω hΩ using h1
  exact ⟨Ω, fun i x hx => (apply_frame_iff g ho hA h _).2 (hΩ _) i x hx rfl⟩

end

variable [T2Space M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]

/-- **The integral of a top form** from its coefficients in the charts. -/
theorem integral_of_hasCoefficient {o : Manifold.Orientation I M} (hpos : IsPositiveAtlas o A)
    {Ω : (p : M) → TangentSpace I p [⋀^Fin 3]→L[ℝ] ℝ} (hΩ : HasCoefficient Ω ρ)
    (h : ∀ i, ∀ x ∈ A.domain i, ρ i x = Real.sqrt (g.gram i x).det * φ (A.chart i x))
    (hφ : Continuous φ) : Manifold.integral I o Ω =
      ∫ p, φ p ∂(frameCover (I := I) g ho hA).toMetricFrame.volume := by
  have h1 := apply_frame_of_hasCoefficient (I := I) g ho hA h hΩ
  rw [(isOriented_frameCover hpos g ho hA).integral_eq (by simpa only [h1] using hφ)]
  simp only [h1]

end FurtherProofs.InstantonKnot.Official
