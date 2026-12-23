/-
Frames of the links of a cube with the metrics of the data of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.CarriedFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LocalIsometry
import Canon.Lemmas.FurtherProofs.SingularCube.DataMaps

/-!
# The metrics of the links of the data

The links of a cube of the data of a cube of resolutions have the metrics of the data.  The metrics
of two resolutions agree where they show the same pictures, and near the arc they are those of a
ground with one of these metrics.

## Main definition

* `FurtherProofs.SingularCube.IsDataFrame`: frames with the metric of a resolution.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.IsDataMap.exists_isDataFrame`: such frames.
* `FurtherProofs.SingularCube.SaddleCube.IsDataMap.isIsometry_change`,
  `FurtherProofs.SingularCube.SaddleCube.IsDataMap.isIsometry_part`: they agree.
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

/-- The complement of the link of a resolution and its arc is open and dense. -/
theorem isOpen_dense_complement (X : ResolutionCubeData P o) (v : P.Crossing → Fin 2) :
    IsOpen {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      toQuaternion y ∈ (X.ball v).arcLink.complement} ∧
    Dense {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      toQuaternion y ∈ (X.ball v).arcLink.complement} := by
  have h1 : {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      toQuaternion y ∈ (X.ball v).arcLink.complement} =
        ((fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toQuaternion y) ⁻¹'
          (X.ball v).arcLink.singularSet)ᶜ := by
    ext y
    simp [ArcLink.complement, norm_toQuaternion_coe]
  obtain ⟨ζ, T, F, R, -, hF⟩ := (X.aux v).isAdmissible.2.2.1.exists_isSphere
    (X.aux v).isAdmissible.2.2.2.2.2.1
  refine ⟨h1 ▸ ((X.ball v).arcLink.isClosed_singularSet.preimage
    (continuous_toQuaternion.comp continuous_subtype_val)).isOpen_compl, ?_⟩
  have h2 : Function.Surjective (proj : Cover (𝓡 3) (ConeSphere ζ) → ConeSphere ζ) :=
    fun x => ⟨_, proj_lift x⟩
  refine (((toConeSphere ζ).symm.surjective.comp h2).denseRange.dense_image
    ((toConeSphere ζ).symm.continuous.comp continuous_proj) hF.dense).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (congrArg (· ∈ (X.ball v).arcLink.complement)
    (congrArg Subtype.val ((toConeSphere ζ).apply_symm_apply (proj y)))).mpr hy

/-- The diffeomorphism `θ` takes the frames `T` to the orthonormal frames of the metric of the
resolution `v` which are nearest to the frame of the 3-sphere. -/
structure IsDataFrame {C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (T : MetricFrame (𝓡 3) (ConeManifold C) 3) (X : ResolutionCubeData P o)
    (v : P.Crossing → Fin 2) (θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop where
  isPositiveOver : T.IsPositiveOver sphereFrame
  isGivenOver : T.IsGivenOver sphereFrame
    (fun y => CFC.sqrt ((X.aux v).metric (toQuaternion y))⁻¹) θ
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        toQuaternion (θ y) ∈ (X.ball v).arcLink.complement}

/-- The frames are orthonormal. -/
theorem IsDataFrame.isOrthonormalOver
    {C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {T : MetricFrame (𝓡 3) (ConeManifold C) 3} {θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hT : IsDataFrame T X v θ) :
    T.IsOrthonormalOver sphereFrame (fun y => (X.aux v).metric (toQuaternion y)) θ
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        toQuaternion (θ y) ∈ (X.ball v).arcLink.complement} :=
  hT.isGivenOver.isOrthonormalOver fun _ hy => InstantonKnot.sqrt_inv_mul_mul_transpose
    (GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric (X.aux v).isAdmissible.2.2.1 hy)

/-- **Frames with the metric of a resolution** on the orbifold of its link in the cube. -/
theorem SaddleCube.IsDataMap.exists_isDataFrame (h : Z.IsDataMap X E Ψ χ)
    (v : P.Crossing → Fin 2) :
    ∃ T : MetricFrame (𝓡 3) (ConeManifold (E.cone (raise _ v))) 3, IsDataFrame T X v (χ v) := by
  obtain ⟨ζ, hζ, g, hg⟩ := (X.aux v).isAdmissible.2.2.1.exists_coneMetric
  obtain ⟨T, hT, hT'⟩ := exists_isGivenOver_of_coneMetric
    (X.aux v).isAdmissible.2.2.2.2.2.1 (ζ := hζ.simpleFunction) hζ g
    (hg ▸ (X.aux v).isAdmissible.2.2.1) (h.preserves v) (C := E.cone (raise _ v))
    fun _ y _ => h.isConformalAt_link v hζ hg y
  exact ⟨T, hT, hg ▸ hT'⟩

/-- **The metrics of two resolutions** agree where they show the same pictures. -/
theorem SaddleCube.IsDataMap.isIsometry_change (h : Z.IsDataMap X E Ψ χ)
    {T : MetricFrame (𝓡 3) (ConeManifold (E.cone (raise _ v))) 3}
    {T' : MetricFrame (𝓡 3) (ConeManifold (E.cone (raise _ w))) 3}
    (hT : IsDataFrame T X v (χ v)) (hT' : IsDataFrame T' X w (χ w))
    {O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hO : IsOpen O)
    (hχ : ∀ y ∈ O, χ v y = χ w y ∧ ∀ i, toQuaternion (χ v y) ∈ pieceBall X i → v i = w i) :
    T.IsIsometry T' ((ConeManifold.change (E.cone (raise _ v))
      (E.cone (raise _ w))).toOpenPartialHomeomorph.restrOpen O hO) := by
  obtain ⟨ζ, hζ, g, hg⟩ := (X.aux v).isAdmissible.2.2.1.exists_coneMetric
  obtain ⟨ξ, hξ, k, hk⟩ := (X.aux w).isAdmissible.2.2.1.exists_coneMetric
  have h1 : ∀ y ∈ O, y ∈ (E.cone (raise _ v)).agreeSet (E.cone (raise _ w)) := fun y hy => by
    refine ⟨(), (), trivial, trivial, ?_⟩
    refine ((h.isConformalAt_link v hζ hg y).symm.trans (((isConformalAt_of_eq hζ hg hξ hk
      (hχ y hy).2).comp (χ v).contMDiff).trans ?_)).symm
    refine IsConformalAt.congr (h.isConformalAt_link w hξ hk y) ?_ .rfl
    filter_upwards [hO.mem_nhds hy] with z hz
    exact congrArg (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ξ (toQuaternion q))
      (hχ z hz).1
  have h2 := MetricFrame.IsPositiveOver.isPositive_part (T := T') (T' := T)
    (q := ConeManifold.change (E.cone (raise _ v)) (E.cone (raise _ w))) hT'.1 hT.1 hO
      fun x hx => ConeManifold.isLocalDiffeomorphAt_change (h1 x hx)
  let A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    O ∩ χ v ⁻¹' {y | toQuaternion y ∈ (X.ball v).arcLink.complement}
  have h3 : T.IsOrthonormalOver sphereFrame (fun y => (X.aux w).metric (toQuaternion y)) (χ v) A :=
    fun y hy hA => (congrArg (fun B => T.cover.derivMatrix sphereFrame (χ v ∘ proj) y * B *
      (T.cover.derivMatrix sphereFrame (χ v ∘ proj) y)ᵀ)
        (metric_eq_of_eq hA.2 (hχ _ hA.1).2).symm).trans (hT.isOrthonormalOver y hy hA.2)
  refine hT'.isOrthonormalOver.isIsometry h3
    (fun y _ => ((χ w).contMDiff.comp ConeManifold.contMDiff_proj).mdifferentiable (by simp) y)
    (h2.of_eqOnSource ⟨rfl, fun _ _ => rfl⟩) (fun x hx => (hχ x hx.2).1.symm) ?_
  have h4 := ((isOpen_dense_complement X v).2.preimage (χ v).toHomeomorph.isOpenMap).preimage
    (isOpenQuotientMap_proj (𝓡 3) (ConeManifold (E.cone (raise _ v)))).isOpenMap
  have h5 : Continuous (proj : Cover (𝓡 3) (ConeManifold (E.cone (raise _ v))) → _) :=
    continuous_proj
  refine (h4.open_subset_closure_inter ((isOpen_univ.inter hO).preimage h5)).trans
    (closure_mono fun y hy => ⟨⟨hy.1.2, hy.2⟩, ?_⟩)
  exact (congrArg (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    toQuaternion q ∈ (X.ball w).arcLink.complement) (hχ _ hy.1.2).1).mp
      ((mem_complement_iff_of_eq (hχ _ hy.1.2).2).1 hy.2)

/-- **The metrics of the resolutions near the arc** are those of a ground with the metric of one of
them. -/
theorem SaddleCube.IsDataMap.isIsometry_part (hZ : Z.IsCubeOfData X) (h : Z.IsDataMap X E Ψ χ)
    {G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hG : G.base = sphereFrame)
    (hGF : G.frame.IsOrthonormalOver sphereFrame
      (fun y => (X.aux w).metric (toQuaternion y)) G.point
        {x | toQuaternion (G.point x) ∈ (X.ball w).arcLink.complement})
    (hGB : ∀ i, Disjoint (closure G.region) (Z.ball i '' closedBall 0 2))
    (hGE : ∀ v k, ∀ y ∈ G.link.source k ∩ closure G.region,
      IsConformalAt (𝓡 3) (E.equation v) (G.link.equation k) y)
    {T : MetricFrame (𝓡 3) (ConeManifold (E.cone (raise _ v))) 3} (hT : IsDataFrame T X v (χ v)) :
    G.frame.IsIsometry T (G.part _) := by
  have h1 {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∈ G.region) {r : ℝ} (hr : r ≤ 2)
      (i : P.Crossing) (hi : y ∈ Z.ball i '' closedBall 0 r) : False :=
    disjoint_left.1 (hGB i) (subset_closure hy) (image_mono (closedBall_subset_closedBall hr) hi)
  have h2 {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∈ G.region) : χ v y = y := by
    obtain ⟨r, hr, h2⟩ := h.exists_apply_eq
    exact h2 v y fun i => h1 hy (hr.le.trans one_le_two) i
  have h3 := MetricFrame.IsPositiveOver.isPositive_part (T := T) (T' := G.frame) (q := G.point)
    hT.1 (fun y hy => hG ▸ G.det_pos hy) G.isOpen_region fun x hx => by
      obtain ⟨k, hk⟩ := G.link.exists_mem_source (G.point x)
      exact (G.isLocalDiffeomorphAt x).comp (Z := ConeManifold (E.cone (raise _ v)))
        (ConeManifold.isLocalDiffeomorphAt_change
          ⟨k, (), hk, trivial, hGE _ k _ ⟨hk, subset_closure hx⟩⟩)
  have h4 {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∈ G.region) (i : P.Crossing)
      (hi : toQuaternion y ∈ pieceBall X i) : w i = v i :=
    (h1 hy one_le_two i (image_mono ball_subset_closedBall (hZ.mem_ball hi))).elim
  let A : Set G.Space := G.point ⁻¹' (G.region ∩
    {y | toQuaternion y ∈ (X.ball w).arcLink.complement})
  have h5 : G.frame.IsOrthonormalOver sphereFrame (fun y => (X.aux v).metric (toQuaternion y))
      G.point A := fun y hy hA => (congrArg (fun B => G.frame.cover.derivMatrix sphereFrame
        (G.point ∘ proj) y * B * (G.frame.cover.derivMatrix sphereFrame (G.point ∘ proj) y)ᵀ)
          (metric_eq_of_eq hA.2 (h4 hA.1)).symm).trans (hGF y hy hA.2)
  refine hT.isOrthonormalOver.isIsometry h5
    (fun y _ => ((χ v).contMDiff.comp ConeManifold.contMDiff_proj).mdifferentiable (by simp) y)
    h3 (fun x hx => h2 hx.2) ?_
  have h6 := ((isOpen_dense_complement X w).2.preimage G.point.isOpenMap).preimage
    (isOpenQuotientMap_proj (𝓡 3) G.Space).isOpenMap
  refine (h6.open_subset_closure_inter ((isOpen_univ.inter (G.isOpen_region.preimage
    G.point.continuous)).preimage continuous_proj)).trans
      (closure_mono fun y hy => ⟨⟨hy.1.2, hy.2⟩, ?_⟩)
  exact (congrArg (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    toQuaternion q ∈ (X.ball v).arcLink.complement) (h2 hy.1.2)).mpr
      ((mem_complement_iff_of_eq (h4 hy.1.2)).1 hy.2)

end FurtherProofs.SingularCube
