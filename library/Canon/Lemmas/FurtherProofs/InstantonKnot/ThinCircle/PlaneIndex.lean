/-
The index of the linearised equation of anti-self-duality on the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.ClosedIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Paste
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.PlaneFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.OddPlane
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.LatitudeSum

/-!
# The index on the projective plane

The linearised equation of anti-self-duality for the odd bundle on the projective plane has the
index `-1`, for all metrics and all connections.

## Main results

* `FurtherProofs.InstantonKnot.index_latitudeBundle`: the standard connection.
* `FurtherProofs.InstantonKnot.LatitudeSum.index_imaginaryForms`: **the side of the plane** in a
  sum along a circle of latitude.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open Kirby (ProjectivePlane)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Changes of the metric keep the orientation. -/
private theorem isPositive_stretch {T : MetricFrame (𝓡 4) ProjectivePlane 4} (G : T.Stretch) :
    (T.stretch G).IsPositive T (.refl ProjectivePlane) :=
  ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun x _ => ⟨G.toFun x, G.det_pos x,
    fun i => by
      show mfderiv (𝓡 4) (𝓡 4) id x (∑ l, G.toFun x i l • T.frame l x) = _
      rw [mfderiv_id]
      rfl⟩⟩

variable [MeasurableSpace ProjectivePlane] [BorelSpace ProjectivePlane]

/-- **The odd bundle on the projective plane** has the index `-1`. -/
theorem index_latitudeBundle :
    (latitudeBundle.imaginaryForms.diracOperator imaginarySymbol 0).toLinearMap.index = -1 := by
  have : IsFiniteMeasure latitudeFrame.volume := CompactSpace.isFiniteMeasure
  have : ConnectedSpace ProjectivePlane :=
    { Circuit.preconnectedSpace_projectivePlane with toNonempty := ⟨ProjectivePlane.chartInv 0 0⟩ }
  have h := (memLp_const (μ := latitudeFrame.volume) (p := 2) unitPair).coeFn_toLp
  simpa using (PropertyP.isFredholm_of_stabilised (latitudeCover.isInvertible_line (by simp) h)).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}

/-- **The index on the side of the plane** is `-1`, for all metrics and all connections. -/
theorem LatitudeSum.index_imaginaryForms (D : LatitudeSum W)
    {T' : MetricFrame (𝓡 4) ProjectivePlane 4} {F' : QuaternionBundle T'}
    {U : ProjectivePlane → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hT : T'.IsPositive D.frame (.refl _))
    (hm : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : D.bundle.IsCovered F'.toMetricBundle (.refl _) U) :
    (F'.imaginaryForms.diracOperator imaginarySymbol 0).toLinearMap.index = -1 := by
  obtain ⟨-, G, -, -, h1⟩ := (D.isLatitude 0).exists_isIsometry
  obtain ⟨V, hV, h2, -⟩ := (D.isLatitude 0).exists_isCovered
  have h3 := (hT.trans (isPositive_stretch _).symm).trans
    (h1.isPositive.trans (isPositive_stretch G))
  have h4 := MetricBundle.IsCovered.trans (MetricBundle.IsCovered.symm hU contMDiff_id.contMDiffOn)
    (F₁ := latitudeBundle.toMetricBundle) (fun k l x hx hk hl => h2 k l x hx hk hl)
      contMDiff_id.contMDiffOn
  rw [← index_latitudeBundle]
  refine (QuaternionBundle.IsEquivalence.of_compactSpace
    (j := (D.motion (0 : ℝ).sigmoid).toHomeomorph.toOpenPartialHomeomorph) rfl rfl
      (by simpa using h3) (fun x p q => ?_) (by simpa using h4)).index_imaginaryForms_eq
  have h5 : (U x).symm (p * q) = (U x).symm p * (U x).symm q := (U x).injective (by simp [hm])
  simp [h5, hV]

end FurtherProofs.InstantonKnot
