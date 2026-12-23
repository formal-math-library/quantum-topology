/-
Grounds for the cube of the data of a cube of resolutions, with the metric of one resolution.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.RingGround
import Canon.Lemmas.FurtherProofs.SingularCube.DataMaps
import Canon.Lemmas.FurtherProofs.SingularCube.Ring
import Canon.Lemmas.FurtherProofs.SingularModel.RingCoordinate

/-!
# Grounds for the cube of the data

The cube of links of the data of a cube of resolutions has a ground with the metric of one of the
resolutions: over the complement of the link and its arc its frames are those of this metric.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.IsCubeOfData.exists_ground`
-/

open Set Metric Manifold SingularInstanton
open scoped Quaternion Manifold ContDiff MatrixOrder

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold

/-- Defining functions depend only on the points of the link. -/
private theorem isDefiningFunction_of_eq {n m : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {Γ' : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : Γ.link.carrier = Γ'.link.carrier) {ζ : ℍ[ℝ] → ℂ} (hζ : IsDefiningFunction Γ ζ) :
    IsDefiningFunction Γ' ζ := by
  have h1 (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      (∃ i t, Γ.link i t = y) ↔ ∃ i t, Γ'.link i t = y := by
    have h2 := Set.ext_iff.1 h y
    simpa only [Knot.Link.carrier, mem_iUnion, mem_range] using h2
  refine ⟨hζ.1, fun x hx => (hζ.2.1 x hx).trans ⟨?_, ?_⟩, fun i t => ?_⟩
  · rintro ⟨i, t, rfl⟩
    obtain ⟨j, s, h2⟩ := (h1 _).1 ⟨i, t, rfl⟩
    exact ⟨j, s, h2 ▸ rfl⟩
  · rintro ⟨i, t, rfl⟩
    obtain ⟨j, s, h2⟩ := (h1 _).2 ⟨i, t, rfl⟩
    exact ⟨j, s, h2 ▸ rfl⟩
  · obtain ⟨j, s, h2⟩ := (h1 _).2 ⟨i, t, rfl⟩
    exact h2 ▸ hζ.2.2 j s

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}
  {Z : SaddleCube P.numCrossings} {Q : SaddleEquations}

/-- **Grounds for the cube of the data** with the frames of one resolution. -/
theorem SaddleCube.IsCubeOfData.exists_ground (hZ : Z.IsCubeOfData X)
    {E : CubeEquations Q (fun v => (Z.link v).link.carrier) Z.ball} {ζ : SimpleFunction}
    (hζ : IsDefiningFunction (X.ball 0).arcLink ζ.toFun) {g : ConeMetric ζ}
    (hg : g.gram = (X.aux 0).metric) (hE : ∀ w, ∀ y ∉ ⋃ i, Z.ball i '' Metric.ball 0 1,
      IsConformalAt (𝓡 3) (E.equation w) (fun y => ζ.toFun (toQuaternion y)) y)
    {V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hV : IsOpen V)
    (hZV : ∀ v, (Z.link v).arc '' Icc 0 1 ⊆ V) :
    ∃ G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), G.base = sphereFrame ∧ G.core ⊆ V ∧
      (∀ v, (Z.link v).arc '' Icc 0 1 ⊆ interior G.core) ∧
      (∀ i, Disjoint (closure G.region) (Z.ball i '' closedBall 0 2)) ∧ (∃ τ, Z.IsRing G τ) ∧
      (∀ v k, ∀ y ∈ G.link.source k ∩ closure G.region,
        IsConformalAt (𝓡 3) (E.equation v) (G.link.equation k) y) ∧
      G.bundle.toMetricBundle.IsIdentification G.frame.formAlgebra.toMetricBundle
        (.ofSet (G.point ⁻¹' (G.region \ G.core))
          ((G.isOpen_region.sdiff G.isClosed_core).preimage G.point.continuous)) ∧
      (∀ {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U) (hGU : G.core ⊆ U)
        {C' : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
        {T : MetricFrame (𝓡 3) (ConeManifold C') 3} {F : QuaternionBundle T},
        (G.restrict hU hGU).IsLink F →
        ∀ {m : ℕ} {Γ' : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {A' : Form},
        IsSingularModel Γ' A' → C'.zeros = Γ'.link.carrier →
        Γ'.arc '' Icc 0 1 = (Z.link 0).arc '' Icc 0 1 → F.IsModelledBy Γ' A') ∧
      (∃ f, ∀ v, G.IsMarkedBy ((Z.link v).arc '' Icc 0 1) f) ∧
      G.frame.IsGivenOver sphereFrame
        (fun y => CFC.sqrt ((X.aux 0).metric (toQuaternion y))⁻¹) G.point
        {x | toQuaternion (G.point x) ∈ (X.ball 0).arcLink.complement} := by
  obtain ⟨h1, h2⟩ := hZ.eq_arcLink 0
  have hζ' : IsDefiningFunction (Z.link 0) ζ.toFun := isDefiningFunction_of_eq h1.symm hζ
  have hg' : IsOrbifoldMetric (Z.link 0) g.gram := by
    obtain ⟨ξ, hξ, h3⟩ := hg ▸ (X.aux 0).isAdmissible.2.2.1
    exact ⟨ξ, isDefiningFunction_of_eq h1.symm hξ, h3⟩
  obtain ⟨Ψ, τ, hτ, hτB⟩ := Z.exists_isRingTube
  have he := isEquation_definingFunction hζ'
  obtain ⟨Ψ', τ', hτ', hr, hζτ⟩ := hτ.exists_isConformalAt he
  have hB : IsOpen (⋃ i, Z.ball i '' closedBall 0 2)ᶜ := (isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall _ _).image
      (Z.isSaddleCube.isLocalDiffeomorph i).contMDiff.continuous).isClosed).isOpen_compl
  have hτO : (Z.link 0).arc '' Icc 0 1 ∪ τ' '' {x | ‖x.2‖ ≤ 1} ⊆
      (⋃ i, Z.ball i '' closedBall 0 2)ᶜ := by
    refine union_subset (fun y hy h => ?_) fun y hy h => ?_ <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    · exact disjoint_left.1 (Z.disjoint_arc 0 i) hy hi
    · exact disjoint_left.1 (hτB i) (hr ▸ image_subset_range _ _ hy) hi
  have hC (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      toQuaternion y ∈ (X.ball 0).arcLink.complement ↔ toQuaternion y ∈ (Z.link 0).complement :=
    and_congr_right fun _ => not_congr ((InstantonKnot.Model.toQuaternion_mem_singularSet.trans
      (or_congr (Set.ext_iff.1 h1.symm y) (Set.ext_iff.1 h2.symm y))).trans
        InstantonKnot.Model.toQuaternion_mem_singularSet.symm)
  obtain ⟨G, j, ⟨hG, hGC, h3, h4, h5, h6, h7, h8, ⟨f, hf⟩, h9, h10, h11⟩, h12⟩ :=
    exists_ground_ring_of_coneMetric hτ' hζ' g hg' (C := he.coneStructure) rfl
      (fun _ _ _ => .refl _ _) hζτ hV (hZV 0) hB hτO
  have hGB (i) : Disjoint (closure G.region) (Z.ball i '' closedBall 0 2) :=
    disjoint_left.2 fun y hy hi => h6 hy (mem_iUnion.2 ⟨i, hi⟩)
  refine ⟨G, hG, h4, fun v => Z.image_arc v 0 ▸ h3, hGB,
    ⟨τ', Z.isRing_of_isRingTube hτ' (hr ▸ hτB) h5 h9 h10 h11⟩, fun v k y hy => ?_, h7, h8,
    ⟨f, fun v => Z.image_arc v 0 ▸ hf⟩, fun y hy hO => hg ▸ h12 y hy ((hC _).1 hO)⟩
  have h13 : ∀ {C}, C = he.coneStructure → ∀ k, C.equation k =
      fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ζ.toFun (toQuaternion y) := by
    rintro _ rfl _
    rfl
  exact h13 hGC k ▸ hE v y fun hi => h6 hy.2 (iUnion_mono (fun i => image_mono
    (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two))) hi)

end FurtherProofs.SingularCube
