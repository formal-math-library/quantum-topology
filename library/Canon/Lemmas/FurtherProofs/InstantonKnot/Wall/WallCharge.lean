/-
The charge of connections over the product of a sphere and a torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Transgression
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SmallTorus

/-!
# The charge of connections near the wall

All connections on the bundle over the product of a sphere and a torus have one charge, that of the
connection of constant curvature.

## Main results

* `FurtherProofs.InstantonKnot.LineBundle.chargeDensity_zero`: connections of constant curvature.
* `FurtherProofs.InstantonKnot.integral_chargeDensity_wallLine`: the charge.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Metric Real
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section LineBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}

/-- The density of the charge of a line bundle of constant curvature. -/
theorem LineBundle.chargeDensity_zero {L : LineBundle T} {c₁ c₂ : ℝ}
    (h : L.toMetricBundle.HasConstantCurvature (LinearMap.mulLeft ℝ Complex.I) c₁ c₂) (x : M) :
    L.toQuaternionBundle.chargeDensity 0 x = c₁ * c₂ / 4 := by
  have h0 := L.toQuaternionBundle.isConnection_zero
  have hx := T.mem_source_index x
  have h1 (i j : Fin 4) : L.gaugeCurvature (T.index x) i j x =
      c₁ * planeForm 0 1 i j - c₂ * planeForm 2 3 i j := by
    have h2 := congrArg Complex.im ((LineBundle.gaugeCurvature_toMetricBundle hx i j 1).symm.trans
      (h.gaugeCurvature hx i j 1))
    simpa using h2
  have h2 (i j : Fin 4) : PropertyP.curvature (T.isLocalFrameOn_gaugeFrame (T.index x))
      (L.toQuaternionBundle.localForm (T.index x) 0) i j ⟨x, hx⟩ =
        ((c₁ * planeForm 0 1 i j - c₂ * planeForm 2 3 i j) / 2) • ((Complex.I : ℂ) : ℍ[ℝ]) := by
    rw [← h1]
    exact L.curvature_localForm_zero ⟨x, hx⟩ i j
  rw [← QuaternionBundle.chargeDensity_localForm h0 (k := T.index x) ⟨x, hx⟩,
    PropertyP.chargeDensity]
  simp only [h2, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_coeComplex,
    Fin.sum_univ_three]
  simp [planeForm]
  ring

end LineBundle

/-- **The charge** of all connections is that of constant curvature. -/
theorem integral_chargeDensity_wallLine {r : ℝ}
    {A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
    (hA : (wallLine r).toQuaternionBundle.IsConnection A) :
    ∫ x, (wallLine r).toQuaternionBundle.chargeDensity A x ∂(wallMetric r).volume = π ^ 2 := by
  have hi {B} (hB : (wallLine r).toQuaternionBundle.IsConnection B) :
      Integrable ((wallLine r).toQuaternionBundle.chargeDensity B) (wallMetric r).volume :=
    (QuaternionBundle.continuous_chargeDensity hB).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h0 := (wallLine r).toQuaternionBundle.isConnection_zero
  have h1 := (QuaternionBundle.integral_chargeDensity_sub_eq_zero h0 hA
    (HasCompactSupport.of_compactSpace _)).2
  rw [integral_sub (hi hA) (hi h0), sub_eq_zero] at h1
  rw [h1, integral_congr_ae (.of_forall (LineBundle.chargeDensity_zero
    (hasConstantCurvature_wallLine r))), integral_const, volume_wallMetric, smul_eq_mul]
  field_simp
  ring

end FurtherProofs.InstantonKnot
