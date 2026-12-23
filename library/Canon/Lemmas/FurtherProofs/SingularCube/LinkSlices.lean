/-
Data of instanton homology for the links which are those of a cube near their arc.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.LinkGroups
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.LinkSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.SmallGround
import Canon.Lemmas.FurtherProofs.SingularCube.EdgeMaps

/-!
# Links near the arc of a cube

All links which are those of a cube near its arc have data of instanton homology, on a ground with a
smaller region than that of the cube.

## Main definition

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasModels R`: the bundles of such links are
  those of model connections.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.exists_linkSlices`
* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_isMap`: the maps of surfaces which
  stand still off the balls.
-/

open Metric Set SingularInstanton
open scoped Manifold

noncomputable section

namespace FurtherProofs.SingularCube.SaddleCube

open Orbifold

variable {N m : ℕ} {X : SaddleCube N}

/-- The bundles of links with the arc of the cube on parts of the ground are those of model
connections. -/
def Realization.HasModels (R : X.Realization m) : Prop :=
  ∀ ⦃U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)⦄ (hU : IsOpen U) (hRU : R.ground.core ⊆ U)
    ⦃C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)⦄
    ⦃T : MetricFrame (𝓡 3) (ConeManifold C) 3⦄ ⦃F : QuaternionBundle T⦄,
    (R.ground.restrict hU hRU).IsLink F →
    ∀ ⦃n : ℕ⦄ ⦃Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n⦄ ⦃A : Form⦄,
    IsSingularModel Γ A → C.zeros = Γ.link.carrier →
    (∀ v, Γ.arc '' Icc 0 1 = (X.link v).arc '' Icc 0 1) → F.IsModelledBy Γ A

/-- **Data of instanton homology** for all links which are those of the cube near its arc. -/
theorem exists_linkSlices {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {i : Fin n} {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)} (D : MeridianDisk K i t v)
    {v₀ : Fin N → Fin 3} (hD : D.arcLink.link.carrier = (X.link v₀).link.carrier)
    (hD' : D.arcLink.arc '' Icc 0 1 = (X.link v₀).arc '' Icc 0 1)
    (hDX : ∀ i, Disjoint (X.ball i '' closedBall 0 2) (D '' closedBall 0 1))
    {O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hO : IsOpen O)
    (hDO : D '' closedBall 0 1 ⊆ O) :
    ∃ V U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), ∃ hV : IsOpen V,
      IsOpen U ∧ D '' closedBall 0 1 ⊆ U ∧ (∀ v, (X.link v).arc '' Icc 0 1 ⊆ V) ∧ closure U ⊆ O ∧
      (∀ i, Disjoint (X.ball i '' closedBall 0 2) U) ∧
      (∀ v, IsLink U (X.link v₀).link.carrier (X.link v).link.carrier) ∧
      ∀ {m : ℕ} (R : X.Realization m) (hRV : R.ground.core ⊆ V), R.HasModels →
        ∃ O' ⊆ U, IsOpen O' ∧ closure (R.ground.restrict hV hRV).region ⊆ O' ∧
          (∀ y ∈ O', y ∈ (X.link v₀).link.carrier ↔ y ∈ (R.ground.restrict hV hRV).link.zeros) ∧
          ∃ σ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
            (R.ground.restrict hV hRV).LinkSlice FloerSlice,
            ∀ L, IsLink U (X.link v₀).link.carrier L → (σ L).link.zeros = L := by
  have hDc : IsClosed (D '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image D.contMDiff.continuous).isClosed
  have hB : IsClosed (⋃ i, X.ball i '' closedBall 0 2) := isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall 0 2).image
      (X.isSaddleCube.isLocalDiffeomorph i).contMDiff.continuous).isClosed
  obtain ⟨U, hU, hDU, hUO⟩ := normal_exists_closure_subset hDc (hO.sdiff hB)
    (subset_sdiff.2 ⟨hDO, disjoint_iUnion_right.2 fun i => (hDX i).symm⟩)
  obtain ⟨V, hV, hDV, hVU⟩ := normal_exists_closure_subset hDc hU hDU
  have hUB (i) : Disjoint (X.ball i '' closedBall 0 2) U := disjoint_left.2 fun y hy hy' =>
    (hUO (subset_closure hy')).2 (mem_iUnion.2 ⟨i, hy⟩)
  have hXU (v) (y) (hy : y ∈ U) :
      y ∈ (X.link v).link.carrier ↔ y ∈ (X.link v₀).link.carrier := by
    have h1 : y ∉ ⋃ i, X.ball i '' closedBall 0 1 := fun h => (hUO (subset_closure hy)).2
      (iUnion_mono (fun i => image_mono (closedBall_subset_closedBall one_le_two)) h)
    simpa only [mem_sdiff, h1, not_false_eq_true, and_true] using
      Set.ext_iff.1 (X.carrier_diff v v₀) y
  have hXV (v) : (X.link v).arc '' Icc 0 1 ⊆ V := by
    rw [X.image_arc v v₀, ← hD']
    rintro _ ⟨s, hs, rfl⟩
    exact hDV ⟨s, by simpa [abs_of_nonneg hs.1] using hs.2, (D.arcLink_arc s).symm⟩
  refine ⟨V, U, hV, hU, hDU, hXV, hUO.trans sdiff_subset, hUB,
    fun v => ⟨?_, fun {y} => hXU v y⟩, fun {m} R hRV hR => ?_⟩
  · obtain ⟨f, hf⟩ := X.isSaddleCube.exists_isEquation v
    exact fun y => ⟨f, .of_forall fun x => ⟨hf.contMDiff.contMDiffAt, (hf.eq_zero_iff x).symm⟩,
      hf.surjective y⟩
  let G := R.ground.restrict hV hRV
  let O' := U ∩ ⋂ v, R.ground.link.agreeSet (R.equations.cone v)
  have hO' : IsOpen O' :=
    hU.inter (isOpen_iInter_of_finite fun v => R.ground.link.isOpen_agreeSet _)
  have hGO' : closure G.region ⊆ O' := subset_inter ((closure_mono inter_subset_right).trans hVU)
    (subset_iInter fun v => (closure_mono inter_subset_left).trans (R.subset_agreeSet v))
  have hL₀ (y) (hy : y ∈ O') : y ∈ (X.link v₀).link.carrier ↔ y ∈ G.link.zeros :=
    (ConeStructure.mem_zeros_iff_of_mem_agreeSet (mem_iInter.1 hy.2 v₀)).symm
  refine ⟨O', inter_subset_left, hO', hGO', hL₀, ?_⟩
  have hσ (L) : ∃ M : G.LinkSlice FloerSlice, IsLink U (X.link v₀).link.carrier L →
      M.link.zeros = L := by
    by_cases h : IsLink U (X.link v₀).link.carrier L
    · obtain ⟨M, hM⟩ := Ground.exists_linkSlice D (G := G)
        (fun {_ _ _} hF {_ _ _} hA hC hΓ => (hR hV hRV hF hA hC fun v =>
          hΓ.trans (hD'.trans (X.image_arc _ _))).isModelled hA) hU hDU hO' hGO'
          h.isSubmanifoldAt (fun x hx => hD ▸ h.mem_iff hx)
            fun x hx => (h.mem_iff hx.1).trans (hL₀ x hx)
      exact ⟨M, fun _ => hM⟩
    · exact ⟨(R.linkSlice v₀).restrict hV hRV, fun h' => (h h').elim⟩
  exact ⟨fun L => (hσ L).choose, fun L => (hσ L).choose_spec⟩

/-- **Surfaces which stand still off the balls** have maps. -/
theorem Realization.exists_isMap (R : X.Realization m) {v w : Fin N → Fin 3}
    {U L₀ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {D : Set (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {a b : ℝ}
    (hS : IsSurface U L₀ D a b (X.link v).link.carrier (X.link w).link.carrier)
    (hD : ∀ t ∈ Icc a b, ∀ y ∉ ⋃ i, X.ball i '' closedBall 0 1,
      (t, y) ∈ D ↔ y ∈ (X.link w).link.carrier) :
    ∃ n, (R.linkSlice v).IsMap (R.linkSlice w) D a b n := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by simp)
  have hB : IsClosed (⋃ i, X.ball i '' closedBall 0 1) := isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall 0 1).image
      (X.isSaddleCube.isLocalDiffeomorph i).contMDiff.continuous).isClosed
  refine Ground.LinkSlice.exists_isMap
    (O := R.ground.link.agreeSet (R.equations.cone w) \ ⋃ i, X.ball i '' closedBall 0 1)
    ((R.ground.link.isOpen_agreeSet _).sdiff hB) (fun y hy => ⟨R.subset_agreeSet _ hy, fun h => ?_⟩)
    { hS with
      mem_iff := fun {p} hp hpO => (hD p.1 hp p.2 hpO.2).trans
        (ConeStructure.mem_zeros_iff_of_mem_agreeSet hpO.1).symm }
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact disjoint_left.1 (R.disjoint_region i) hy
    (image_mono (closedBall_subset_closedBall one_le_two) hi)

end FurtherProofs.SingularCube.SaddleCube
