/-
Frames of all links of the cube of the data of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.DataSurfaceFrames
import Canon.Lemmas.FurtherProofs.SingularCube.GivenFrames

/-!
# The links of the cube with the frames of the data

The links of the cube of the data of a cube of resolutions have metrics which depend on the pictures
only in the balls.  Those of the resolutions have the metrics and the frames of the data.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.IsDataMap.exists_linkFrames`
-/

open Set Metric Manifold SingularInstanton
open scoped Quaternion Manifold ContDiff Matrix MatrixOrder Topology

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}
  {Z : SaddleCube P.numCrossings} {Q : SaddleEquations}
  {E : CubeEquations Q (fun v => (Z.link v).link.carrier) Z.ball}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {v w : P.Crossing → Fin 2}

/-- The vertex of the cube `{0, 1}^N` below a vertex of `{0, 1, 2}^N`. -/
private def lower {n : ℕ} (v : Fin n → Fin 3) (i : Fin n) : Fin 2 := if v i = 0 then 0 else 1

private theorem lower_raise {n : ℕ} (v : Fin n → Fin 2) : lower (raise n v) = v := by
  refine funext fun i => ?_
  show (if Fin.castSucc (v i) = 0 then 0 else 1) = v i
  obtain h1 | h1 : v i = 0 ∨ v i = 1 := by omega
  all_goals rw [h1]; rfl

private theorem exists_eq_raise {n : ℕ} {v : Fin n → Fin 3} (hv : ∀ i, v i ≠ 2) :
    ∃ u, v = raise n u :=
  ⟨fun i => (v i).castLT (Fin.val_lt_last (hv i)), funext fun _ => rfl⟩

/-- The matrices of the frames of a resolution. -/
private def dataMatrix (X : ResolutionCubeData P o) (v : P.Crossing → Fin 2)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Matrix (Fin 3) (Fin 3) ℝ :=
  open Classical in if toQuaternion y ∈ (X.ball v).arcLink.complement then
    CFC.sqrt ((X.aux v).metric (toQuaternion y))⁻¹ else 1

private theorem dataMatrix_of_mem {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : toQuaternion y ∈ (X.ball v).arcLink.complement) :
    dataMatrix X v y = CFC.sqrt ((X.aux v).metric (toQuaternion y))⁻¹ :=
  if_pos hy

private theorem dataMatrix_eq {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : ∀ i, toQuaternion y ∈ pieceBall X i → v i = w i) :
    dataMatrix X v y = dataMatrix X w y := by
  by_cases hy : toQuaternion y ∈ (X.ball v).arcLink.complement
  · rw [dataMatrix_of_mem hy, dataMatrix_of_mem ((mem_complement_iff_of_eq h).1 hy),
      metric_eq_of_eq hy h]
  · rw [dataMatrix, dataMatrix, if_neg hy, if_neg (mt (mem_complement_iff_of_eq h).2 hy)]

/-- The links of the resolutions are not moved to the complement of those of the data. -/
theorem SaddleCube.IsDataMap.notMem_complement (h : Z.IsDataMap X E Ψ χ)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∈ (E.cone (raise _ v)).zeros) :
    toQuaternion (χ v y) ∉ (X.ball v).arcLink.complement := fun hc => by
  obtain ⟨ζ, hζ, g, hg⟩ := (X.aux v).isAdmissible.2.2.1.exists_coneMetric
  exact hc.2 (.inl ((hζ.2.1 _ (norm_toQuaternion_coe _)).1
    ((h.isConformalAt_link v (ζ := hζ.simpleFunction) hζ hg y).eq_zero_iff.2
      (((E.isEquation _).eq_zero_iff y).2 hy))))

/-- **Frames of all links of the cube** with the metrics of the resolutions, over a ground with the
metric of one resolution. -/
theorem SaddleCube.IsDataMap.exists_linkFrames (hZ : Z.IsCubeOfData X) (h : Z.IsDataMap X E Ψ χ)
    {G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hG : G.base = sphereFrame)
    (hGF : G.frame.IsGivenOver sphereFrame
      (fun y => CFC.sqrt ((X.aux w).metric (toQuaternion y))⁻¹) G.point
        {x | toQuaternion (G.point x) ∈ (X.ball w).arcLink.complement})
    (hGB : ∀ i, Disjoint (closure G.region) (Z.ball i '' closedBall 0 2))
    (hGE : ∀ v k, ∀ y ∈ G.link.source k ∩ closure G.region,
      IsConformalAt (𝓡 3) (E.equation v) (G.link.equation k) y) :
    ∃ S : ∀ v, MetricFrame (𝓡 3) (ConeManifold (E.cone v)) 3,
      (∀ v, (S v).IsPositiveOver G.base ∧
        (∀ x, G.point x ∈ G.region → G.frame.AgreesAt (S v) G.point x) ∧
        ∀ w y, (∀ i, y ∈ Z.ball i '' closedBall 0 1 → v i = w i) →
          (S v).AgreesAt (S w) (ConeManifold.change _ _) y) ∧
      ∀ v, IsDataFrame (S (raise _ v)) X v (χ v) := by
  have hGF' := hGF.isOrthonormalOver (G := fun y => (X.aux w).metric (toQuaternion y))
    fun _ hy => InstantonKnot.sqrt_inv_mul_mul_transpose
      (GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric (X.aux w).isAdmissible.2.2.1 hy)
  have hA (w : Fin P.numCrossings → Fin 3) :
      ∃ A : MetricFrame (𝓡 3) (ConeManifold (E.cone w)) 3,
        ∀ v, w = raise _ v → IsDataFrame A X v (χ v) := by
    by_cases hw : ∃ v, w = raise _ v
    · obtain ⟨v, rfl⟩ := hw
      obtain ⟨A, hA⟩ := h.exists_isDataFrame v
      exact ⟨A, fun v' hv => (raise _).injective hv ▸ hA⟩
    · obtain ⟨A, -⟩ := ConeManifold.exists_isPositiveOver (E.cone w) sphereFrame
      exact ⟨A, fun v hv => (hw ⟨v, hv⟩).elim⟩
  choose A hA using hA
  replace hA (v) := hA _ v rfl
  let W (v : P.Crossing → Fin 2) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    {y | toQuaternion (χ v y) ∈ (X.ball v).arcLink.complement}
  have h1 (v) : (A (raise _ v)).IsGivenOver sphereFrame (dataMatrix X v) (χ v) (W v) :=
    fun y hy hyW => ((hA v).isGivenOver y hy hyW).trans (dataMatrix_of_mem hyW).symm
  have h2 (v) : G.frame.IsGivenOver sphereFrame (dataMatrix X v) (χ v ∘ G.point)
      (G.point ⁻¹' (G.region ∩ W v)) := fun y hy hyW => by
    have h2 {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∈ G.region) (i : P.Crossing) :
        y ∉ Z.ball i '' closedBall 0 1 := fun hi => disjoint_left.1 (hGB i) (subset_closure hy)
      (image_mono (closedBall_subset_closedBall one_le_two) hi)
    obtain ⟨r, hr, h3⟩ := h.exists_apply_eq
    have h4 {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∈ G.region) : χ v y = y :=
      h3 v y fun i hi => h2 hy i (image_mono (closedBall_subset_closedBall hr.le) hi)
    have h5 : (χ v ∘ G.point) ∘ proj =ᶠ[𝓝 y] G.point ∘ proj := by
      filter_upwards [(G.isOpen_region.preimage
        (G.point.continuous.comp continuous_proj)).mem_nhds hyW.1] with z hz using h4 hz
    have h6 := (congrArg (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      toQuaternion q ∈ (X.ball v).arcLink.complement) (h4 hyW.1)).mp hyW.2
    have h7 (i) (hi : toQuaternion (G.point (proj y)) ∈ pieceBall X i) : v i = w i :=
      (h2 hyW.1 i (image_mono ball_subset_closedBall (hZ.mem_ball hi))).elim
    have h8 := (mem_complement_iff_of_eq h7).1 h6
    exact (InstantonKnot.MetricFrame.derivMatrix_congr h5).trans ((hGF y hy h8).trans
      ((dataMatrix_of_mem h8).symm.trans ((dataMatrix_eq h7).symm.trans
        (congrArg (dataMatrix X v) (h4 hyW.1).symm))))
  have h3 (v) : IsOpen (W v) := (isOpen_dense_complement X v).1.preimage (χ v).continuous
  have h4 (v) {y} (hy : y ∈ W v) : IsUnit (dataMatrix X v (χ v y)) := by
    rw [dataMatrix_of_mem hy]
    exact (InstantonKnot.posDef_sqrt (GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric
      (X.aux v).isAdmissible.2.2.1 hy).inv).isUnit
  obtain ⟨K, hKc, hKB, hK⟩ := h.exists_isClosed hZ
  obtain ⟨S, hS, hAS⟩ := exists_linkFrames_of_isGivenOver G Z.isSaddleCube E hGB hGE hKc hKB
    (A := A) (S₀ := sphereFrame) (R := fun v => dataMatrix X (lower v)) (χ := fun v => χ (lower v))
    (W := fun v => W (lower v)) (fun v hv => by
      obtain ⟨v, rfl⟩ := exists_eq_raise hv
      rw [lower_raise]
      exact ⟨hG ▸ (hA v).1, h.isIsometry_part hZ hG hGF' hGB hGE (hA v), h1 v, h2 v⟩)
    (fun v hv => by
      obtain ⟨v, rfl⟩ := exists_eq_raise hv
      rw [lower_raise]
      exact ⟨(χ v).contMDiff, h3 v, disjoint_left.2 fun y hy hy' => h.notMem_complement hy' hy,
        fun y => h4 v⟩)
    fun v w hv hw O hO hvw => by
      obtain ⟨v, rfl⟩ := exists_eq_raise hv
      obtain ⟨w, rfl⟩ := exists_eq_raise hw
      rw [lower_raise, lower_raise]
      have h5 (y) (hy : y ∈ O) := hK v w y fun i hi => Fin.castSucc_injective _ (hvw y hy i hi)
      refine ⟨h.isIsometry_change (hA v) (hA w) hO h5, fun y hy => ⟨(h5 y hy).1, ?_, ?_⟩⟩
      · exact (dataMatrix_eq (h5 y hy).2).trans (congrArg (dataMatrix X w) (h5 y hy).1)
      · exact (mem_complement_iff_of_eq (h5 y hy).2).trans (congrArg (fun q : sphere _ _ =>
          toQuaternion q ∈ (X.ball w).arcLink.complement) (h5 y hy).1).to_iff
  refine ⟨S, hS, fun v => ⟨hG ▸ (hS _).1, fun y hy hyW => ?_⟩⟩
  have h5 := (hAS (raise _ v) fun i => (Fin.castSucc_lt_last (v i)).ne).2 y hy
  rw [lower_raise] at h5
  exact (h5 hyW).trans (dataMatrix_of_mem hyW)

end FurtherProofs.SingularCube
