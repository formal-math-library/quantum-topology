/-
Orbifolds of all changes with the metrics of the data of a cube of resolutions exist.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.ConeMetric
import Canon.Lemmas.FurtherProofs.SingularCobordism.OrthonormalFrame
import Canon.Lemmas.FurtherProofs.SingularCube.DataGround
import Canon.Lemmas.FurtherProofs.SingularCube.DataLinkFrames
import Canon.Lemmas.FurtherProofs.SingularCube.ExistsRealization
import Canon.Lemmas.FurtherProofs.SingularCube.GivenSurfaceMetric
import Canon.Lemmas.FurtherProofs.SingularCube.HasMetrics
import Canon.Lemmas.FurtherProofs.SingularCube.LinkSlices

/-!
# Existence of orbifolds of all changes with the metrics of data

The links of the data of a cube of resolutions form a cube of links with an orbifold of all changes
which has the metrics of the data.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.IsDataMap.exists_frames`: the metrics on the links and on
  the surface of the cube.
* `FurtherProofs.SingularCube.exists_hasMetrics`: the cube and its orbifold.
-/

open Set Metric Manifold SingularInstanton
open scoped Quaternion Manifold ContDiff Matrix MatrixOrder

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}

/-- **Metrics of the links and of the surface of the cube** which are those of the data, over a
ground with the metric of one resolution. -/
theorem SaddleCube.IsDataMap.exists_frames {Z : SaddleCube P.numCrossings} {Q : SaddleEquations}
    {E : CubeEquations Q (fun v => (Z.link v).link.carrier) Z.ball}
    {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
      𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hZ : Z.IsCubeOfData X) (h : Z.IsDataMap X E Ψ χ)
    {G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hG : G.base = sphereFrame)
    {w : P.Crossing → Fin 2} (hGF : G.frame.IsGivenOver sphereFrame
      (fun y => CFC.sqrt ((X.aux w).metric (toQuaternion y))⁻¹) G.point
        {x | toQuaternion (G.point x) ∈ (X.ball w).arcLink.complement})
    (hGB : ∀ i, Disjoint (closure G.region) (Z.ball i '' closedBall 0 2))
    (hGE : ∀ v k, ∀ y ∈ G.link.source k ∩ closure G.region,
      IsConformalAt (𝓡 3) (E.equation v) (G.link.equation k) y) :
    ∃ (S : ∀ v, MetricFrame (𝓡 3) (ConeManifold (E.cone v)) 3)
      (R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
        (ConeManifold (E.surface Z.isSaddleCube 5)) 4),
      R.IsPositiveOver G.base.cylinder ∧ G.frame.cylinder.IsIdentification R (G.still _) ∧
        (∀ v, (S v).IsPositiveOver G.base ∧ G.frame.IsIdentification (S v) (G.part _)) ∧
        (∀ v : Fin P.numCrossings → Fin 6, ∀ p ∈ stillRegion Z.ball v,
          (S (pictures v)).cylinder.AgreesAt R (ConeManifold.cylinderChange _ _) p) ∧
        (∀ v, IsDataFrame (S (raise _ v)) X v (χ v)) ∧ R.IsOrthonormalOver sphereFrame.cylinder
          (fun p => dataMetric X (fun i => eventTime i (0 : Fin 5)) p.1 (toQuaternion p.2)) Ψ
          {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | p ∈ lateRegion 5 Z.ball ∧
            ((Ψ p).1, toQuaternion (Ψ p).2) ∉ dataSurface X fun i => eventTime i (0 : Fin 5)} := by
  obtain ⟨S, hS, hS'⟩ := h.exists_linkFrames hZ hG hGF hGB hGE
  obtain ⟨D, hD⟩ :=
    (isOrbifoldMetricAlong_dataMetric X fun i => eventTime i (0 : Fin 5)).exists_isStructureOf
  obtain ⟨T, hT⟩ := hD.exists_isOrthonormalOver (isOrbifoldMetricAlong_dataMetric X _).1
  have hO : IsOpen (lateRegion 5 Z.ball) := isOpen_lateRegion Z.isSaddleCube
  obtain ⟨R, hR, hTR, hSR⟩ := exists_totalFrame_of_isIsometry Z.isSaddleCube E (S₀ := sphereFrame)
    (fun v => hG ▸ (hS v).1) (fun v w y => (hS v).2.2 w y) (A := T) (j := (partMap Ψ hO).symm)
    (fun hR => (h.isPositive hD hT.1 hR hO subset_rfl).symm) (univ_inter _) fun v hv O hO' hOv => by
      obtain ⟨u, rfl⟩ : ∃ u : P.Crossing → Fin 2, v = embed (raise _ u) :=
        ⟨fun i => ⟨v i, Nat.lt_succ_of_le (hv i)⟩, funext fun _ => rfl⟩
      have h1 : ∀ w, w = raise _ u → T.IsIsometry (S w).cylinder (((partMap Ψ hO).symm.trans
          (ConeManifold.cylinderChange (E.cone w)
            (E.surface Z.isSaddleCube 5)).symm.toOpenPartialHomeomorph).trans (.ofSet O hO')) := by
        rintro _ rfl
        have h2 := (h.isIsometry_cylinder hZ hD ⟨hT.1, hT.2⟩ (hS' u) hO' hOv).symm
        refine .of_forall fun x hx => ⟨_, ?_, ?_, h2⟩
        exacts [⟨⟨trivial, hx.2⟩, trivial, hx.2⟩, .of_forall fun _ => rfl]
      exact h1 _ (pictures_embed _)
  have h2 (p : ℝ × G.Space) (hp : G.point p.2 ∈ G.region) (v : Fin P.numCrossings → Fin 6) :
      G.frame.cylinder.AgreesAt R (G.still (E.surface Z.isSaddleCube 5)) p := by
    refine MetricFrame.AgreesAt.comp (T'' := G.frame.cylinder) (T' := (S (pictures v)).cylinder)
      (a := Prod.map id G.point) (hSR v (p.1, G.point p.2) fun i hi => ?_)
      (((hS _).2.1 p.2 hp).prodMap p.1)
    exact (disjoint_left.1 (hGB i) (subset_closure hp)
      (image_mono (closedBall_subset_closedBall (by norm_num)) hi)).elim
  refine ⟨S, R, hG ▸ hR, .of_forall fun p hp => h2 p hp.2.2 fun _ => 0, fun v => ⟨(hS v).1,
    .of_forall fun x hx => (hS v).2.1 x hx.2⟩, hSR, hS', fun y hy hyO => ?_⟩
  exact MetricFrame.IsOrthonormalOver.of_isIsometry (X := ConeManifold D) (T' := R) hT.2
    (fun y _ => (ConeManifold.contMDiff_proj y).mdifferentiableAt (by simp)) hTR.symm
      (r' := Ψ) (fun _ _ => rfl) y hy ⟨⟨trivial, hyO.1⟩, hyO.2⟩

/-- **Orbifolds of all changes with the metrics of the data** of a cube of resolutions. -/
theorem exists_hasMetrics (X : ResolutionCubeData P o) (Q : SaddleEquations) :
    ∃ Z : SaddleCube P.numCrossings, Z.IsCubeOfData X ∧ Z.ShowsResolutions P id id ∧
      ∀ {V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}, IsOpen V →
        (∀ v, (Z.link v).arc '' Icc 0 1 ⊆ V) →
        ∃ (R : Z.Realization 5) (Ψ : _) (χ : _), R.saddles = Q ∧ R.ground.core ⊆ V ∧
          (∃ f, ∀ v, R.ground.IsMarkedBy ((Z.link v).arc '' Icc 0 1) f) ∧ R.HasModels ∧
          R.HasMetrics X Ψ χ := by
  obtain ⟨ζ, hζ, g, hg⟩ := (X.aux 0).isAdmissible.2.2.1.exists_coneMetric
  obtain ⟨Z, hZ, hZP, E, hE⟩ := exists_isCubeOfData X Q (isEquation_definingFunction hζ)
  obtain ⟨Ψ, χ, h⟩ := hZ.exists_isDataMap E hζ (g₀ := g) hg hE
  refine ⟨Z, hZ, hZP, fun {V} hV hZV => ?_⟩
  obtain ⟨G, hG, hGV, hGC, hGB, ⟨τ, hτ⟩, hGE, hGF, hGM, hGf, hGO⟩ :=
    hZ.exists_ground hζ (g := g) hg hE hV hZV
  obtain ⟨S, R₀, hR₀, hGR, hS, hSR, hS', hR'⟩ := h.exists_frames hZ hG hGO hGB hGE
  obtain ⟨R, rfl, rfl, h1, ⟨R₁, h2, h3⟩, h4⟩ :=
    Z.exists_realization_of_frames E hG hGC hGB hτ hGE hGF hR₀ hGR hS hSR fun {v S F} hF => by
      obtain ⟨A, hA⟩ := Z.exists_isSingularModel v
      obtain ⟨ζ, T', F', j, U, hF', hs, ht, hj, hU, hFU⟩ :=
        (hGM isOpen_univ (subset_univ _) (hF.restrict isOpen_univ (subset_univ _)) hA rfl
          (Z.image_arc v 0)).isModelled hA
      exact FloerSlice.exists_isIdentification hF' hs ht hj hU hFU
  obtain rfl := eq_of_heq h1
  obtain rfl := eq_of_heq h3
  refine ⟨R, Ψ, χ, rfl, hGV, hGf,
    fun U hU hRU _ _ _ hF _ _ _ hA hC ha => hGM hU hRU hF hA hC (ha 0),
    { h with
      isCubeOfData := hZ
      isGivenOver_slice := fun v y hy hyO => ?_
      isOrthonormalOver := fun y hy hyO => ?_ }⟩
  · obtain ⟨S₁, F, q, h5, -, h6, h7⟩ := h4 (raise _ v)
    have h8 : R.homeo (raise _ v) = q := Homeomorph.ext h7
    exact (hS' v).isGivenOver.of_isIdentification (fun y _ => ((χ v).contMDiff.comp
      ConeManifold.contMDiff_proj).mdifferentiable (by simp) y) (h6.toIsIdentification.trans h5)
        (fun x _ => congrArg (χ v) (h7 x).symm) y hy ⟨⟨trivial, trivial⟩, h8 ▸ hyO⟩
  · exact hR'.of_isIsometry (fun y _ => ((Ψ.contMDiff.comp
      ConeManifold.contMDiff_proj).mdifferentiable (by simp) y)) h2.isIsometry
        (fun _ _ => rfl) y hy ⟨trivial, hyO⟩

end FurtherProofs.SingularCube
