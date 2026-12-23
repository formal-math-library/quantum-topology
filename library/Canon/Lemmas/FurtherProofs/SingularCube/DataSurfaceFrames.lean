/-
Frames of the surface of all changes with the metric of the data of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.OrthonormalFrame
import Canon.Lemmas.FurtherProofs.SingularCube.DataFrames

/-!
# The metric of all changes

In the last changes the surface of all changes of a cube is that of the metric of all changes of the
data of a cube of resolutions, also as an oriented orbifold.  Between these changes the metric is
that of the resolutions.

## Main definition

* `FurtherProofs.SingularCube.IsSurfaceFrame`: frames with the metric of all changes.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.IsDataMap.isPositive`: the orientation.
* `FurtherProofs.SingularCube.SaddleCube.IsDataMap.isIsometry_cylinder`: the metric.
-/

open Set Metric Manifold SingularInstanton
open scoped Quaternion Manifold ContDiff Matrix Topology

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}
  {Z : SaddleCube P.numCrossings} {Q : SaddleEquations}
  {E : CubeEquations Q (fun v => (Z.link v).link.carrier) Z.ball}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}

/-- The frames `T` have the metric of all changes of the data. -/
structure IsSurfaceFrame (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
    (ConeManifold D) 4) (X : ResolutionCubeData P o) : Prop where
  isPositiveOver : T.IsPositiveOver sphereFrame.cylinder
  isOrthonormalOver : T.IsOrthonormalOver sphereFrame.cylinder
    (fun p => dataMetric X (fun i => eventTime i (0 : Fin 5)) p.1 (toQuaternion p.2)) (fun p => p)
      {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (p.1, toQuaternion p.2) ∉ dataSurface X fun i => eventTime i (0 : Fin 5)}

/-- A part of a diffeomorphism as a map of orbifolds. -/
abbrev partMap {C : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3))
      (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
      𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    {O : Set (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hO : IsOpen O) :
    OpenPartialHomeomorph (ConeManifold C) (ConeManifold D) :=
  Ψ.toHomeomorph.toOpenPartialHomeomorph.restrOpen O hO

/-- In the last changes the surface is that of the data, also as an oriented orbifold. -/
theorem SaddleCube.IsDataMap.isPositive (h : Z.IsDataMap X E Ψ χ)
    (hD : IsStructureOf D (dataSurface X fun i => eventTime i (0 : Fin 5))
      (dataMetric X fun i => eventTime i (0 : Fin 5)))
    (hT : T.IsPositiveOver sphereFrame.cylinder)
    {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (ConeManifold (E.surface Z.isSaddleCube 5)) 4} (hR : R.IsPositiveOver sphereFrame.cylinder)
    {O : Set (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hO : IsOpen O)
    (hOZ : O ⊆ lateRegion 5 Z.ball) : R.IsPositive T (partMap Ψ hO) := by
  refine MetricFrame.isPositive_of_over (S := sphereFrame.cylinder)
    (r := (Homeomorph.refl _ : ConeManifold D ≃ₜ ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (r' := Ψ) (fun _ _ => rfl)
    (fun y _ => (ConeManifold.contMDiff_proj y).mdifferentiableAt (by simp)) hT
      (fun y hy => ?_) fun x hx => ?_
  · have h1 := InstantonKnot.MetricFrame.derivMatrix_comp (T := sphereFrame.cylinder)
      (T' := sphereFrame.cylinder) (T'' := R.cover) (Ψ.contMDiff.mdifferentiable (by simp) _)
      ((ConeManifold.contMDiff_proj y).mdifferentiableAt (by simp))
    refine lt_of_lt_of_eq ?_ (congrArg Matrix.det h1).symm
    rw [Matrix.det_mul]
    exact mul_pos (hR y hy) (h.det_derivMatrix_pos _)
  · obtain ⟨k, hk⟩ := (E.surface Z.isSaddleCube 5).exists_mem_source x
    obtain ⟨l, hl⟩ := D.exists_mem_source (Ψ x)
    obtain ⟨j, e, he, hj⟩ := ConeManifold.isLocalDiffeomorphAt (Ψ.isLocalDiffeomorph x) hk hl
      (h.isConformalAt_surface hD x (hOZ hx.2) k l hk hl)
    obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 (Filter.inter_mem hj
      ((partMap (C := E.surface Z.isSaddleCube 5) (D := D) Ψ hO).open_source.mem_nhds hx))
    exact ⟨_, (he.restrOpen hWo hxW).of_eqOn (fun y hy => (hW hy.2).2) fun y hy => (hW hy.2).1.symm⟩

/-- Between the last changes the metric of all changes is that of the resolutions. -/
theorem SaddleCube.IsDataMap.isIsometry_cylinder (hZ : Z.IsCubeOfData X) (h : Z.IsDataMap X E Ψ χ)
    (hD : IsStructureOf D (dataSurface X fun i => eventTime i (0 : Fin 5))
      (dataMetric X fun i => eventTime i (0 : Fin 5))) (hT : IsSurfaceFrame T X)
    {v : P.Crossing → Fin 2} {S : MetricFrame (𝓡 3) (ConeManifold (E.cone (raise _ v))) 3}
    (hS : IsDataFrame S X v (χ v)) {O : Set (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hO : IsOpen O) (hOv : O ⊆ stillRegion Z.ball (embed (raise _ v))) :
    S.cylinder.IsIsometry T (((ConeManifold.cylinderChange (E.cone (raise _ v))
      (E.surface Z.isSaddleCube 5)).toOpenPartialHomeomorph.restrOpen O hO).trans
        (partMap Ψ hO)) := by
  obtain ⟨R, hR⟩ :=
    ConeManifold.exists_isPositiveOver (E.surface Z.isSaddleCube 5) sphereFrame.cylinder
  have h1 : O ⊆ lateRegion 5 Z.ball := fun p hp i hi j hj =>
    (hOv hp i hi j).1 (Fin.le_def.2 ((Nat.lt_succ_iff.1 (v i).2).trans hj))
  have h2 := h.isPositive hD hT.1 hR hO h1
  have h3 := hR.isPositive_part (T' := S.cylinder)
    (q := ConeManifold.cylinderChange (E.cone (raise _ v)) (E.surface Z.isSaddleCube 5))
    (fun y hy => hS.1.det_cylinder_pos hy) hO
    fun x hx => ConeManifold.isLocalDiffeomorphAt_cylinderChange (by
      have h4 := E.mem_stillSet Z.isSaddleCube (m := 5) (v := embed (raise _ v)) (p := x)
        fun i hi => subset_closure (hOv hx i (image_mono ball_subset_closedBall hi))
      rwa [pictures_embed] at h4)
  let A : Set (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    O ∩ {p | toQuaternion (χ v p.2) ∈ (X.ball v).arcLink.complement}
  have h4 {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p ∈ O) (i : P.Crossing)
      (hi : toQuaternion (χ v p.2) ∈ pieceBall X i) :
      (v i = 1 → p.1 ≤ eventTime i (0 : Fin 5)) ∧
        (v i = 0 → eventTime i (0 : Fin 5) + 1 ≤ p.1) := by
    have h5 := hOv hp i ((h.apply_mem_iff v p.2 i).1
      (image_mono ball_subset_closedBall (hZ.mem_ball hi))) 0
    exact ⟨fun h6 => (h5.2 (Fin.le_def.2 (Fin.le_def.1 h6.ge))).le,
      fun h6 => (h5.1 (Fin.le_def.2 (Fin.le_def.1 h6.le))).le⟩
  have h5 : S.cylinder.IsOrthonormalOver sphereFrame.cylinder
      (fun p => dataMetric X (fun i => eventTime i (0 : Fin 5)) p.1 (toQuaternion p.2))
        (Prod.map id (χ v)) A := fun y hy hA =>
    (congrArg (fun B => S.cylinder.cover.derivMatrix sphereFrame.cylinder
      (Prod.map id (χ v) ∘ proj) y * B * (S.cylinder.cover.derivMatrix sphereFrame.cylinder
        (Prod.map id (χ v) ∘ proj) y)ᵀ) (dataMetric_eq (h4 hA.1) hA.2)).trans
          (hS.isOrthonormalOver.cylinder (fun y _ => ((χ v).contMDiff.comp
            ConeManifold.contMDiff_proj).mdifferentiable (by simp) y) y hy ⟨trivial, hA.2⟩)
  have h6 : S.cylinder.IsPositive R ((ConeManifold.cylinderChange (E.cone (raise _ v))
      (E.surface Z.isSaddleCube 5)).toOpenPartialHomeomorph.restrOpen O hO) :=
    h3.of_eqOnSource ⟨rfl, fun _ _ => rfl⟩
  refine hT.2.isIsometry h5 (fun y _ => (ConeManifold.contMDiff_proj y).mdifferentiableAt (by simp))
    (h6.trans h2) (fun x hx => h.apply_of_mem_stillRegion v (hOv hx.1.2)) ?_
  have h7 := (((isOpen_dense_complement X v).2.preimage (χ v).toHomeomorph.isOpenMap).preimage
    (isOpenMap_snd (X := ℝ))).preimage (isOpenQuotientMap_proj (𝓘(ℝ, ℝ).prod (𝓡 3))
      (ℝ × ConeManifold (E.cone (raise _ v)))).isOpenMap
  have h8 : Continuous (proj : Cover (𝓘(ℝ, ℝ).prod (𝓡 3))
    (ℝ × ConeManifold (E.cone (raise _ v))) → _) := continuous_proj
  refine fun y hy => closure_mono (fun y hy => ?_)
    (h7.open_subset_closure_inter ((isOpen_univ.inter hO).preimage h8) hy.1)
  refine ⟨⟨hy.1.2, hy.2⟩, fun h9 => hy.2.2 (.inl ((mem_dataSurface_iff (h4 hy.1.2)).1 ?_))⟩
  have h10 := h.apply_of_mem_stillRegion v (hOv hy.1.2)
  exact (congrArg (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2) ∈
    dataSurface X fun i => eventTime i (0 : Fin 5)) h10).mp h9

end FurtherProofs.SingularCube
