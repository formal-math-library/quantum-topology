/-
The orbifold of all changes of a cube with the metrics of the data of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.Positive
import Canon.Lemmas.FurtherProofs.SingularCube.DataSurfaceFrames

/-!
# Orbifolds of all changes with the metrics of data

The orbifold of all changes of the links of the data of a cube of resolutions may have the metrics
of the data.  Then its slices at the resolutions are isometric to the 3-spheres with these metrics,
and in the last changes it is isometric to the orbifold of the metric of all changes.

## Main definition

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics`

## Main results

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.isIsometry_slice`
* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.isIsometry`
-/

open Set Metric Manifold SingularInstanton
open scoped Quaternion Manifold ContDiff Matrix MatrixOrder

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

variable {P : Diagram.PD} {o : P.Orientation} {Z : SaddleCube P.numCrossings}

/-- **The orbifold of all changes of the links of the data** `X` of a cube of resolutions, with the
metrics of the data: the links of the resolutions have their metrics along the diffeomorphisms `χ`,
and in the last changes the orbifold has the metric of all changes along `Ψ`. -/
structure SaddleCube.Realization.HasMetrics (R : Z.Realization 5) (X : ResolutionCubeData P o)
    (Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
      𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop extends
    Z.IsDataMap X R.equations Ψ χ where
  isCubeOfData : Z.IsCubeOfData X
  /-- The frames of the slices are orthonormal for the metrics of the resolutions. -/
  isGivenOver_slice (v : P.Crossing → Fin 2) :
    (R.slice (raise _ v)).frame.IsGivenOver sphereFrame
      (fun y => CFC.sqrt ((X.aux v).metric (toQuaternion y))⁻¹) (χ v ∘ R.homeo (raise _ v))
      {x | toQuaternion (χ v (R.homeo (raise _ v) x)) ∈ (X.ball v).arcLink.complement}
  /-- In the last changes the metric is that of all changes. -/
  isOrthonormalOver : R.frame.IsOrthonormalOver sphereFrame.cylinder
    (fun p => dataMetric X (fun i => eventTime i (0 : Fin 5)) p.1 (toQuaternion p.2)) Ψ
    {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | p ∈ lateRegion 5 Z.ball ∧
      ((Ψ p).1, toQuaternion (Ψ p).2) ∉ dataSurface X fun i => eventTime i (0 : Fin 5)}

variable {R : Z.Realization 5} {X : ResolutionCubeData P o}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

namespace SaddleCube.Realization.HasMetrics

variable (h : R.HasMetrics X Ψ χ)
include h

/-- The slices of the resolutions have their metrics. -/
theorem isOrthonormalOver_slice (v : P.Crossing → Fin 2) :
    (R.slice (raise _ v)).frame.IsOrthonormalOver sphereFrame
      (fun y => (X.aux v).metric (toQuaternion y)) (χ v ∘ R.homeo (raise _ v))
      {x | toQuaternion (χ v (R.homeo (raise _ v) x)) ∈ (X.ball v).arcLink.complement} :=
  (h.isGivenOver_slice v).isOrthonormalOver fun _ hy => InstantonKnot.sqrt_inv_mul_mul_transpose
    (GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric (X.aux v).isAdmissible.2.2.1 hy)

/-- **The slices of the resolutions** are isometric to the 3-spheres with the metrics of the
data. -/
theorem isIsometry_slice (v : P.Crossing → Fin 2) {ζ : SimpleFunction} {g : ConeMetric ζ}
    (hζ : IsDefiningFunction (X.ball v).arcLink ζ.toFun) (hg : g.gram = (X.aux v).metric)
    {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T} {M : Form} {B : Gram}
    (hF : IsSphere (X.ball v).arcLink.complement (X.aux v).metric M B F fun x => x.1) :
    (R.slice (raise _ v)).frame.IsIsometry T (((R.homeo (raise _ v)).trans
      (χ v).toHomeomorph).trans (toConeSphere ζ)).toOpenPartialHomeomorph := by
  obtain ⟨S, B, hS, hRS⟩ := R.isSlice (raise _ v)
  have h1 := hF.isPositive_carried (h.preserves v) (C := R.equations.cone (raise _ v))
    (fun _ y _ => h.isConformalAt_link v hζ hg y) (R.base_ground ▸ hS.isPositiveOver)
  let q : (R.slice (raise _ v)).Space ≃ₜ ConeManifold (R.equations.cone (raise _ v)) :=
    R.homeo (raise _ v)
  have h2 : (R.slice (raise _ v)).frame.IsIdentification S q.toOpenPartialHomeomorph :=
    .of_forall fun x _ => (hRS x).1
  let c (x : (R.slice (raise _ v)).Space) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    χ v (R.homeo (raise _ v) x)
  refine hF.isOrthonormalOver.isIsometry (h.isOrthonormalOver_slice v)
    (fun y _ => (DoubleCover.isRootAt y).eventually_contMDiffAt_proj.self_of_nhds.mdifferentiableAt
      (by simp)) ((h2.isPositive.trans h1.symm).of_eqOnSource ?_)
    (fun x _ => (toConeSphere ζ).symm_apply_apply (c x)) fun y _ => ?_
  · exact ⟨(univ_inter univ).symm, fun _ _ => rfl⟩
  · have h3 := ((isOpen_dense_complement X v).2.preimage ((R.homeo (raise _ v)).trans
      (χ v).toHomeomorph).isOpenMap).preimage
        (isOpenQuotientMap_proj (𝓡 3) (R.slice (raise _ v)).Space).isOpenMap
    refine closure_mono (fun z hz => ?_) (h3 y)
    exact ⟨hz, hz⟩

/-- **The last changes** are isometric to the orbifold of the metric of all changes of the data. -/
theorem isIsometry
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hD : IsStructureOf D (dataSurface X fun i => eventTime i (0 : Fin 5))
      (dataMetric X fun i => eventTime i (0 : Fin 5)))
    {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
    {W : ℝ → Set ℍ[ℝ]} {M : PairPath} {B : Gram4}
    (hF : IsCobordism W (dataMetric X fun i => eventTime i (0 : Fin 5)) M B F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    {O : Set (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hO : IsOpen O)
    (hOZ : O ⊆ lateRegion 5 Z.ball) :
    R.frame.IsIsometry T (partMap Ψ hO :
      OpenPartialHomeomorph (ConeManifold (R.equations.surface Z.isSaddleCube 5))
        (ConeManifold D)) := by
  have hp : Function.Surjective
      (proj : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) → ConeManifold D) :=
    fun x => ⟨_, proj_lift x⟩
  have h1 : Dense {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | toQuaternion p.2 ∈ W p.1} :=
    (hp.denseRange.dense_image continuous_proj hF.dense).mono (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  have h2 : Dense {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (p.1, toQuaternion p.2) ∉ dataSurface X fun i => eventTime i (0 : Fin 5)} :=
    (hp.denseRange.dense_image continuous_proj dense_regular).mono
      (by rintro _ ⟨y, hy, rfl⟩; exact hD.mem_regular_iff.1 hy)
  refine hF.isOrthonormalOver.isIsometry h.isOrthonormalOver
    (fun y _ => (ConeManifold.contMDiff_proj y).mdifferentiableAt (by simp))
    (h.isPositive hD hF.isPositiveOver (R.base_ground ▸ R.isTotal.isPositiveOver) hO hOZ)
    (fun _ _ => rfl) ?_
  have h3 : IsOpen
      {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | toQuaternion p.2 ∈ W p.1} := by
    convert hF.isReading.isOpen.preimage contMDiff_cylinderPoint.continuous using 1
    ext p
    simp [cylinderPoint, norm_toQuaternion_coe]
  have h4 := ((h1.inter_of_isOpen_left h2 h3).preimage Ψ.toHomeomorph.isOpenMap).preimage
    (isOpenQuotientMap_proj 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (ConeManifold (R.equations.surface Z.isSaddleCube 5))).isOpenMap
  have h5 : Continuous (proj : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
    (ConeManifold (R.equations.surface Z.isSaddleCube 5)) → _) := continuous_proj
  refine fun y hy => closure_mono (fun z hz => ?_)
    (h4.open_subset_closure_inter ((isOpen_univ.inter hO).preimage h5) hy)
  exact ⟨⟨hOZ hz.1.2, hz.2.2⟩, hz.2.1⟩

end SaddleCube.Realization.HasMetrics

end FurtherProofs.SingularCube
