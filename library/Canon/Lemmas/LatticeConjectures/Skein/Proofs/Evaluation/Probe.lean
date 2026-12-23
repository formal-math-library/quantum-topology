/-
The probe invariant of a thickened trivalent ribbon graph.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Evaluation.CutDiagram
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.UnionIsotopy
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.BoxDiagrams
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.CutValue
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.LowSet
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.RecolourGraph
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.RingGraph
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.SpaceRelation
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.PushGraph

/-!
# The probe invariant of a thickened trivalent ribbon graph

The drawing is compressed to the surface, recoloured into a modular category and united with a
probe, a copy of a state above the surface, and a ring round the middles of each pair of bands.
The values summed over the colours of the rings with their dimensions are an invariant of the
ribbon graphs in the core. It vanishes on the states whose edge colours differ from those of the
probe; on the other states it is a nonzero multiple of the product of the vertex coupons paired
with those of the probe.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.ringProbe`: the probe with its rings.
* `LatticeConjectures.Skein.ThickGraph.ringVal`: the value beside a probe after compression.

## Main results

* `LatticeConjectures.Skein.ThickGraph.exists_probeInvariant`: the probe invariant.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB RibbonDiagramB
open TensorCat
open scoped ContDiff Topology Manifold

noncomputable section

universe u w v x v' x'

namespace LatticeConjectures.Skein

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F}

/-- A functor that is strict on objects carries the objects of the coupons to those of the
carried colours. -/
theorem IsStrictOnObjects.obj_coupColour {C : Type x} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {M : Type x'} [Category.{v'} M] [MonoidalCategory M]
    [RightRigidCategory M] {Φ : C ⥤ M} (hΦ : IsStrictOnObjects Φ) (G : ThickGraph Γ)
    (up : E → Bool) (col : E → C) (v : V) :
    Φ.obj (G.coupColour up col v) = G.coupColour up (Φ.obj ∘ col) v := by
  rw [ThickGraph.coupColour, ThickGraph.coupColour, hΦ.obj_tensorList, List.map_map]
  refine congrArg tensorList (List.map_congr_left fun d _ => ?_)
  simp only [Function.comp_apply]
  split
  · rfl
  · exact hΦ.obj_dual _

/-- Weighted sums of scalars read from invariants are invariants. -/
theorem IsRegionInvariant.weightedSum {k : Type w} [Field k] {C : Type x} [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {X ι : Type*} [AddCommGroup X]
    [Module k X] [Fintype ι] {U : Set (ℝ × ℝ × ℝ)}
    {g : ι → InManifold C spaceManifoldOrientation → X}
    (hg : ∀ b, IsRegionInvariant k θ U (g b)) (a : ι → k) (L : X →ₗ[k] k) :
    IsRegionInvariant k θ U fun T => ∑ b, a b * L (g b T) := by
  refine ⟨fun T T' h => ?_, fun n c T β A B D h hT hβ => ?_⟩
  · exact Finset.sum_congr rfl fun b _ => by rw [(hg b).map_move T T' h]
  · simp only [smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hr := congrArg L ((hg b).map_relation n c T β A B D h hT hβ)
    rw [map_sum, map_zero] at hr
    simp only [map_smul, smul_eq_mul] at hr
    calc ∑ i, c i * (a b * L (g b (T i))) = a b * ∑ i, c i * L (g b (T i)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hr, mul_zero]

namespace ThickGraph

variable {D : Type u} [Finite D] [DecidableEq D] [Fintype D] {V E F : Type*} [Fintype V]
  [Fintype E] {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ) (hΓ : Γ.IsTrivalent)
  (up : E → Bool)

section Target

variable {M : Type x'} [Category.{v'} M] [MonoidalCategory M] [RightRigidCategory M]

/-- **The probe with its rings**: the layer above the state and a ring in the middle of each
edge. -/
def ringProbe (col : E → M) (ψ : ∀ v, G.coupColour up col v ⟶ 𝟙_ M)
    (b : Fin (Fintype.card E) → M) : InManifold M spaceManifoldOrientation :=
  unionGraph (G.probeGraph up hΓ col ψ) (G.ringGraph up hΓ b)

variable (M) in
/-- The rings meet neither the probe nor a neighbourhood of the surface. -/
theorem exists_ringProbe_clearance :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ (col : E → M) (ψ : ∀ v, G.coupColour up col v ⟶ 𝟙_ M)
      (b : Fin (Fintype.card E) → M),
      Disjoint (G.probeGraph up hΓ col ψ).support (G.ringGraph up hΓ b).support ∧
        Disjoint (G.lowSet ε) (G.ringProbe hΓ up col ψ b).support := by
  obtain ⟨δ, hδ, h⟩ := G.exists_ringGraph_clearance up hΓ (C := M)
  refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), min_le_right _ _, fun col ψ b => ?_⟩
  have hmid : ∀ q : ℝ × ℝ × ℝ, q.1 ∈ Icc (3 / 8 : ℝ) (5 / 8) →
      q.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) := fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hPR : Disjoint (G.probeGraph up hΓ col ψ).support (G.ringGraph up hΓ b).support :=
    disjoint_left.2 fun y hy hy' => by
      obtain ⟨e, q, rfl, hq, hq₁, -, hne⟩ := h b y hy'
      have h2 := (isLayerPoint_probeGraph hy).coords.2 e q hq (hmid q hq₁) rfl
      exact hne q.1 (Prod.ext rfl h2)
  refine ⟨hPR, ?_⟩
  rw [ringProbe, support_unionGraph hPR, disjoint_union_right]
  refine ⟨disjoint_lowSet_probeGraph ((min_le_right _ _).trans (by norm_num)),
    disjoint_left.2 fun y hy hy' => ?_⟩
  obtain ⟨e, q, rfl, hq, hq₁, hfar, -⟩ := h b y hy'
  obtain ⟨h1, h2⟩ := hy.2.2 e q hq (hmid q hq₁) rfl
  exact hfar ⟨h1.trans_le (min_le_left _ _), h2.trans_le (min_le_left _ _)⟩

end Target

variable {C : Type x} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type x'} [Category.{v'} M] [MonoidalCategory M] [RightRigidCategory M]
  {Φ : C ⥤ M}

omit [Fintype D] in
variable {G hΓ up} in
/-- A recoloured state is the state of the carried colours. -/
theorem mapSpaceFigure_stateShape (hΦ : IsStrictOnObjects Φ) {col : E → C}
    {φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v}
    {φM : ∀ v, 𝟙_ M ⟶ G.coupColour up (Φ.obj ∘ col) v}
    (h : ∀ v, Arrow.mk (φM v) = Φ.mapArrow.obj (Arrow.mk (φ v))) :
    mapSpaceFigure Φ (shapeFigure (G.stateShape hΓ up col φ)) =
      shapeFigure (G.stateShape hΓ up (Φ.obj ∘ col) φM) := by
  rw [← shapeFigure_mapShape hΦ]
  refine Prod.ext rfl (congrArg range (funext fun c => Prod.ext rfl ?_))
  exact (mapColouring_arrow hΦ _ c).trans ((congrArg Φ.mapArrow.obj
    (Arrow.arrow_mk_comp_eqToHom _ _)).trans
      ((h _).symm.trans (Arrow.arrow_mk_comp_eqToHom _ _).symm))

variable [BraidedCategory M] [Preadditive M] [MonoidalPreadditive M] {θM : 𝟭 M ≅ 𝟭 M}

omit [BraidedCategory M] [MonoidalPreadditive M] in
/-- The value of a closed drawing read as a scalar. -/
theorem exists_scalarRetraction (k : Type w) [Field k] [Linear k M] [IsFusion k M] :
    ∃ L : End (Boundary.empty : Boundary M).evalObj →ₗ[k] k,
      ∀ r : k, L (r • 𝟙 (Boundary.empty : Boundary M).evalObj) = r := by
  have hinj : Injective (algebraMap k (End (Boundary.empty : Boundary M).evalObj)) := by
    have h : Bijective (algebraMap k (End (𝟙_ M))) := IsFusion.unit_end
    rw [← Boundary.evalObj_empty] at h
    exact h.1
  obtain ⟨L, hL⟩ := (Algebra.linearMap k
    (End (Boundary.empty : Boundary M).evalObj)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 hinj)
  refine ⟨L, fun r => ?_⟩
  have h := LinearMap.congr_fun hL r
  rwa [LinearMap.comp_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
    LinearMap.id_apply] at h

/-- **The value beside a probe after compression.** -/
def ringVal (hΦ : IsStrictOnObjects Φ) (hθ : IsRibbon θM) (ε : ℝ)
    (K : InManifold M spaceManifoldOrientation) (T : InManifold C spaceManifoldOrientation) :
    (Boundary.empty : Boundary M).evalObj ⟶ (Boundary.empty : Boundary M).evalObj :=
  spaceVal hθ (unionGraph (pushGraph (G.compress ε 1) (mapGraph hΦ T)) K)

variable {k : Type w} [Field k] [Linear k M] [MonoidalLinear k M] [BraidedCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [Φ.Braided]
  [Φ.Additive] [Φ.Linear k] {θ : 𝟭 C ≅ 𝟭 C}

omit [Fintype D] [Fintype V] [Fintype E] in
variable {G} in
include hΓ in
/-- The value beside a probe after compression is an invariant on the core. -/
theorem isRegionInvariant_ringVal (hΦ : IsRecolouring Φ θ θM) (hθ : IsRibbon θM) {ε : ℝ}
    (h₀ : 0 < ε) (hε : ε ≤ 1 / 4) {K : InManifold M spaceManifoldOrientation}
    (hK : Disjoint (G.lowSet ε) K.support) :
    IsRegionInvariant k θ G.core (G.ringVal hΦ.toIsStrictOnObjects hθ ε K) :=
  ((((isRegionInvariant_spaceVal hθ univ).comp_unionGraph (subset_univ _) (subset_univ _)
    hK).comp_pushGraph ((G.isEmbeddingFamily_compress h₀ (hε.trans (by norm_num))).isRegionEmbedding
      (right_mem_Icc.2 zero_le_one)) (mapsTo_compress_lowSet hΓ h₀ hε)).comp_mapGraph hΦ hθ).mono
    G.core_subset_region

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] [Φ.Braided] [Φ.Additive]
  [Fintype D] in
variable {G hΓ up} in
/-- **The value on a state** is the value of the union of the state and the probe. -/
theorem ringVal_state (k) [Field k] [Linear k M] [MonoidalLinear k M]
    (hΦ : IsStrictOnObjects Φ) (hθ : IsRibbon θM) {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1 / 4)
    {K : InManifold M spaceManifoldOrientation} (hK : Disjoint (G.lowSet ε) K.support)
    {col : E → C} {φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v}
    {φM : ∀ v, 𝟙_ M ⟶ G.coupColour up (Φ.obj ∘ col) v}
    (h : ∀ v, Arrow.mk (φM v) = Φ.mapArrow.obj (Arrow.mk (φ v)))
    {T : InManifold C spaceManifoldOrientation}
    (hT : T.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure (G.stateShape hΓ up col φ))) :
    ∃ T' : InManifold M spaceManifoldOrientation,
      T'.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
        (shapeFigure (G.stateShape hΓ up (Φ.obj ∘ col) φM)) ⊔ K.figure ∧
      G.ringVal hΦ hθ ε K T = spaceVal hθ T' := by
  have hfig : (mapGraph hΦ T).figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
      (shapeFigure (G.stateShape hΓ up (Φ.obj ∘ col) φM)) := by
    rw [figure_mapGraph, hT, mapFigure_image, mapSpaceFigure_stateShape hΦ h]
  have hs := support_of_figure_eq hfig
  rw [image_id] at hs
  have hε₁ : ε ≤ 1 := hε.trans (by norm_num)
  have hiso : IsLooseIsotopic (G.lowSet ε) (mapGraph hΦ T)
      (pushGraph (G.compress ε 1) (mapGraph hΦ T)) :=
    (G.isEmbeddingFamily_compress h₀ hε₁).isLooseIsotopic_pushGraph
      (hs.trans_subset (G.shapePoints_stateShape_subset hΓ up _ _))
      fun t _ => by
        rw [hs]
        exact image_subset_iff.2 fun y hy => compress_stateShape_mem h₀ hε₁ t hy
  refine ⟨unionGraph (mapGraph hΦ T) K, ?_, ?_⟩
  · rw [figure_unionGraph, hfig]
    rw [hs]
    exact hK.mono_left fun y hy => mem_lowSet_of_isLayerPoint h₀ (isLayerPoint_stateShape hy)
  · exact (((isRegionInvariant_spaceVal (k := k) hθ univ).comp_unionGraph (subset_univ _)
      (subset_univ _) hK).map_isotopic hiso).symm

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] [Φ.Braided] [Φ.Additive] in
variable {G hΓ up} in
/-- **The value beside a probe on a state** is the value of the encircled pairs in the boxes of
the edges. -/
theorem ringVal_eq_boxGraph (k) [Field k] [Linear k M] [MonoidalLinear k M]
    (hΦ : IsStrictOnObjects Φ) (hθ : IsRibbon θM) {ε : ℝ} (h₀ : 0 < ε) (hε : ε ≤ 1 / 4)
    {col col₀ : E → C} {ψ : ∀ v, G.coupColour up (Φ.obj ∘ col₀) v ⟶ 𝟙_ M}
    {b : Fin (Fintype.card E) → M}
    (hPR : Disjoint (G.probeGraph up hΓ (Φ.obj ∘ col₀) ψ).support (G.ringGraph up hΓ b).support)
    (hK : Disjoint (G.lowSet ε) (G.ringProbe hΓ up (Φ.obj ∘ col₀) ψ b).support)
    {φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v} {φM : ∀ v, 𝟙_ M ⟶ G.coupColour up (Φ.obj ∘ col) v}
    (hφ : ∀ v, Arrow.mk (φM v) = Φ.mapArrow.obj (Arrow.mk (φ v)))
    {T : InManifold C spaceManifoldOrientation}
    (hT : T.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure (G.stateShape hΓ up col φ))) :
    G.ringVal hΦ hθ ε (G.ringProbe hΓ up (Φ.obj ∘ col₀) ψ b) T = spaceVal hθ
      (boxGraph (o := spaceManifoldOrientation) isSpaceChart_id
        (isCutBoxes_ringTube (G := G) (up := up) (ly := (id : Bool → Bool))
          (pos := fun p => bif p then 3 / 4 else 1 / 4) fun _ => rfl).boxes
        (fun _ => subset_univ _)
        (G.isOuter_pairShape up hΓ (Φ.obj ∘ col) (Φ.obj ∘ col₀) φM ψ) (subset_univ _)
        fun j => pairRing (Φ.obj (col ((Fintype.equivFin E).symm j)))
          (Φ.obj (col₀ ((Fintype.equivFin E).symm j))) (b j)) := by
  set e' := (Fintype.equivFin E).symm
  obtain ⟨T', hT', hval⟩ := ringVal_state k hΦ hθ h₀ hε hK hφ hT
  rw [hval]
  refine congrArg (spaceVal hθ) (InManifold.ext_figure ?_)
  rw [hT', figure_boxGraph, ringProbe, figure_unionGraph hPR, figure_probeGraph,
    figure_ringGraph, shapeFigure_pairShape, shapeFigure_stateShape, ← Figure.image_sup,
    ← Figure.image_sup]
  refine congrArg (Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id) ?_
  rw [← Equiv.iSup_comp e' (g := fun e => G.midFigure up e false ((Φ.obj ∘ col) e)),
    ← Equiv.iSup_comp e' (g := fun e => G.midFigure up e true ((Φ.obj ∘ col₀) e))]
  have hm : ∀ j, (pairRing (Φ.obj (col (e' j))) (Φ.obj (col₀ (e' j))) (b j)).figure.map
      (G.edgeBox up ringTube j) = G.midFigure up (e' j) false ((Φ.obj ∘ col) (e' j)) ⊔
        G.midFigure up (e' j) true ((Φ.obj ∘ col₀) (e' j)) ⊔
          (ringFigure (b j)).map (G.edgeBox up ringTube j) := fun j => by
    have := G.map_edgeBox_pairRing up (Φ.obj ∘ col) (Φ.obj ∘ col₀) (e' j) (b j)
    rwa [Equiv.apply_symm_apply] at this
  simp only [e'] at hm ⊢
  simp only [hm, iSup_sup_eq]
  ac_rfl

variable {G hΓ up} in
omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- **A state beside its probe with every pair of edges cut** has the product of the pairings of
their coupons as its value. -/
theorem spaceVal_boxGraph_cut (k) [Field k] [Linear k M] [MonoidalLinear k M]
    (hθ : IsRibbon θM) (col : E → M) (φ : ∀ v, 𝟙_ M ⟶ G.coupColour up col v)
    (ψ : ∀ v, G.coupColour up col v ⟶ 𝟙_ M) {c : V → k} (hc : ∀ v, φ v ≫ ψ v = c v • 𝟙 _) :
    spaceVal hθ (boxGraph (o := spaceManifoldOrientation) isSpaceChart_id
        (isCutBoxes_ringTube (G := G) (up := up) (ly := (id : Bool → Bool))
          (pos := fun p => bif p then 3 / 4 else 1 / 4) fun _ => rfl).boxes
        (fun _ => subset_univ _) (G.isOuter_pairShape up hΓ col col φ ψ) (subset_univ _)
        fun j => (RibbonDiagramB.coupon _ _
          ((@ExactPairing.evaluation M _ _ ((col ((Fintype.equivFin E).symm j))ᘁ : M)
              (col ((Fintype.equivFin E).symm j))
              (twistedPairing θM (col ((Fintype.equivFin E).symm j)))) ≫
            η_ (col ((Fintype.equivFin E).symm j))
              ((col ((Fintype.equivFin E).symm j))ᘁ : M)) :
          RibbonDiagramB M
            (pairRow (col ((Fintype.equivFin E).symm j)) (col ((Fintype.equivFin E).symm j)))
            (pairRow (col ((Fintype.equivFin E).symm j)) (col ((Fintype.equivFin E).symm j))))) =
      (∏ v, c v) • 𝟙 _ := by
  set e' := (Fintype.equivFin E).symm
  choose Λ hΛ hΛval using fun j => exists_cutDiagram hθ (col (e' j))
  obtain ⟨S', hS', hfig⟩ := exists_isLoose_boxes
    (isCutBoxes_ringTube (G := G) (up := up) (ly := (id : Bool → Bool))
      (pos := fun p => bif p then 3 / 4 else 1 / 4) fun _ => rfl).boxes
    (G.isOuter_pairShape up hΓ col col φ ψ) Λ
  have hT' : (looseGraph (o := spaceManifoldOrientation) isSpaceChart_id hS'
      (subset_univ _)).figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
        (shapeFigure (G.pairShape up hΓ col col φ ψ) ⊔
          ⨆ j, (Λ j).figure.map (G.edgeBox up ringTube j)) := by
    rw [figure_looseGraph, hfig]
  refine Eq.trans (spaceVal_eq_boxGraph (k := k) hθ _ _ Λ (fun _ => isCentred_boundary _)
    (fun _ => isCentred_boundary _) _ ?_ hT').symm ?_
  · exact fun j => hΛval j _
  rw [G.spaceVal_cut (k := k) hθ hΓ ringTube_range
      (contDiffOn_univ.1 isPositiveMap_ringTube.contDiffOn) (fun y t => ringTube_middle y) up
      col φ ψ hc]
  rw [hT', shapeFigure_pairShape]
  simp only [hΛ, ringCutFigure]
  rfl

variable [IsAlgClosed k] [Fintype (SimpleClass M)]

/-- **The probe invariant.** An invariant on the core that vanishes on the states whose colours
differ from those of the probe, and pairs the coupons of the others with those of the probe up
to one nonzero scalar. -/
theorem exists_probeInvariant (hΦ : IsRecolouring Φ θ θM) (hM : IsModular k θM)
    (hdim : premodularDim k θM ≠ 0) (col₀ : E → C) (hcol : ∀ e, Simple (Φ.obj (col₀ e)))
    (ψ : ∀ v, G.coupColour up (Φ.obj ∘ col₀) v ⟶ 𝟙_ M) :
    ∃ f : InManifold C spaceManifoldOrientation → k, IsRegionInvariant k θ G.core f ∧
      (∀ (col : E → C) (φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v)
          (T : InManifold C spaceManifoldOrientation),
        T.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure (G.stateShape hΓ up col φ)) →
          (∀ e, Simple (Φ.obj (col e))) →
            (∃ e, IsEmpty (Φ.obj (col e) ≅ Φ.obj (col₀ e))) → f T = 0) ∧
      ∃ z ≠ (0 : k), ∀ (φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col₀ v)
          (φM : ∀ v, 𝟙_ M ⟶ G.coupColour up (Φ.obj ∘ col₀) v),
        (∀ v, Arrow.mk (φM v) = Φ.mapArrow.obj (Arrow.mk (φ v))) →
          ∀ T : InManifold C spaceManifoldOrientation,
            T.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
              (shapeFigure (G.stateShape hΓ up col₀ φ)) →
            ∀ c : V → k, (∀ v, φM v ≫ ψ v = c v • 𝟙 _) → f T = z * ∏ v, c v := by
  classical
  have := hM.1.1
  have hθ : IsRibbon θM := hM.1.2
  obtain ⟨ε, h₀, hε, hclear⟩ := G.exists_ringProbe_clearance hΓ up M
  set e' := (Fintype.equivFin E).symm
  let d : SimpleClass M → k := fun s => ribbonScalarDim k θM s.out
  let K := fun b : Fin (Fintype.card E) → SimpleClass M =>
    G.ringProbe hΓ up (Φ.obj ∘ col₀) ψ fun j => (b j).out
  obtain ⟨L, hL1⟩ := exists_scalarRetraction k (M := M)
  let f : InManifold C spaceManifoldOrientation → k := fun T =>
    ∑ b : Fin (Fintype.card E) → SimpleClass M,
      (∏ j, d (b j)) * L (G.ringVal hΦ.toIsStrictOnObjects hθ ε (K b) T)
  -- the linear map of the boxes for a state beside the probe
  have key : ∀ (col : E → C) (φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v)
      (φM : ∀ v, 𝟙_ M ⟶ G.coupColour up (Φ.obj ∘ col) v),
      (∀ v, Arrow.mk (φM v) = Φ.mapArrow.obj (Arrow.mk (φ v))) →
      ∀ T : InManifold C spaceManifoldOrientation,
        T.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure (G.stateShape hΓ up col φ)) →
        ∃ Ψ : MultilinearMap k (fun j =>
            RibbonDiagramB.obj (pairRow (Φ.obj (col (e' j))) (Φ.obj (col₀ (e' j)))) ⟶
              RibbonDiagramB.obj (pairRow (Φ.obj (col (e' j))) (Φ.obj (col₀ (e' j))))) k,
          f T = Ψ (fun j => ∑ s, d s • RibbonDiagramB.eval θM
            (pairRing (Φ.obj (col (e' j))) (Φ.obj (col₀ (e' j))) s.out)) ∧
          ∀ D, Ψ (fun j => RibbonDiagramB.eval θM (D j)) = L (spaceVal hθ
            (boxGraph (o := spaceManifoldOrientation) isSpaceChart_id
              (isCutBoxes_ringTube (G := G) (up := up) (ly := (id : Bool → Bool))
                (pos := fun p => bif p then 3 / 4 else 1 / 4) fun _ => rfl).boxes
              (fun _ => subset_univ _)
              (G.isOuter_pairShape up hΓ (Φ.obj ∘ col) (Φ.obj ∘ col₀) φM ψ)
              (subset_univ _) D)) := by
    intro col φ φM hφ T hT
    obtain ⟨Ψ, hΨ⟩ := (isRegionInvariant_spaceVal (k := k) hθ univ).exists_multilinearMap
      (hψ := isSpaceChart_id)
      (hσ := (isCutBoxes_ringTube (G := G) (up := up) (ly := (id : Bool → Bool))
        (pos := fun p => bif p then 3 / 4 else 1 / 4) fun _ => rfl).boxes)
      (hσN := fun _ => subset_univ _)
      (hS := G.isOuter_pairShape up hΓ (Φ.obj ∘ col) (Φ.obj ∘ col₀) φM ψ)
      (hN := subset_univ _) hθ (subset_univ _) fun _ => subset_univ _
    refine ⟨L.compMultilinearMap Ψ, ?_, fun D => by
      rw [LinearMap.compMultilinearMap_apply, hΨ]⟩
    have hb : ∀ b, G.ringVal hΦ.toIsStrictOnObjects hθ ε (K b) T = Ψ fun j =>
        RibbonDiagramB.eval θM
          (pairRing (Φ.obj (col (e' j))) (Φ.obj (col₀ (e' j))) (b j).out) := fun b => by
      obtain ⟨hPR, hK⟩ := hclear (Φ.obj ∘ col₀) ψ fun j => (b j).out
      rw [← hΨ]
      exact ringVal_eq_boxGraph k hΦ.toIsStrictOnObjects hθ h₀ hε hPR hK hφ hT
    simp only [f, hb]
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul, LinearMap.compMultilinearMap_apply]
  refine ⟨f, IsRegionInvariant.weightedSum
      (g := fun b T => G.ringVal hΦ.toIsStrictOnObjects hθ ε (K b) T)
      (fun b => isRegionInvariant_ringVal (k := k) hΓ hΦ hθ h₀ hε (hclear _ ψ _).2)
      (fun b => ∏ j, d (b j)) L, fun col φ T hT hs hne => ?_,
    ∏ j, premodularDim k θM / ribbonScalarDim k θM (Φ.obj (col₀ (e' j))), ?_,
    fun φ φM hφ T hT c hc => ?_⟩
  · let φM : ∀ v, 𝟙_ M ⟶ G.coupColour up (Φ.obj ∘ col) v := fun v =>
      eqToHom hΦ.obj_unit.symm ≫ Φ.map (φ v) ≫
        eqToHom (hΦ.toIsStrictOnObjects.obj_coupColour G up col v)
    obtain ⟨Ψ, h1, -⟩ := key col φ φM (fun v => Assembly.arrow_mk_eqToHom _ _ _) T hT
    obtain ⟨e, he⟩ := hne
    obtain ⟨j, rfl⟩ := e'.surjective e
    rw [h1]
    refine Ψ.map_coord_zero j ?_
    simp only [eval_pairRing]
    have := hs (e' j)
    have := hcol (e' j)
    exact sum_eval_encircled_pair_eq_zero hM _ _ he
  · refine Finset.prod_ne_zero_iff.2 fun j _ => div_ne_zero hdim ?_
    have := hcol (e' j)
    obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := M)
    exact ribbonScalarDim_ne_zero k θM _
  · obtain ⟨Ψ, h1, h2⟩ := key col₀ φ φM hφ T hT
    let cut : ∀ j, RibbonDiagramB M (pairRow (Φ.obj (col₀ (e' j))) (Φ.obj (col₀ (e' j))))
        (pairRow (Φ.obj (col₀ (e' j))) (Φ.obj (col₀ (e' j)))) := fun j =>
      RibbonDiagramB.coupon _ _
        ((@ExactPairing.evaluation M _ _ ((Φ.obj (col₀ (e' j)))ᘁ : M) (Φ.obj (col₀ (e' j)))
            (twistedPairing θM (Φ.obj (col₀ (e' j))))) ≫
          η_ (Φ.obj (col₀ (e' j))) ((Φ.obj (col₀ (e' j)))ᘁ : M))
    have hev : ∀ j, ∑ s, d s • RibbonDiagramB.eval θM
        (pairRing (Φ.obj (col₀ (e' j))) (Φ.obj (col₀ (e' j))) s.out) =
          (premodularDim k θM / ribbonScalarDim k θM (Φ.obj (col₀ (e' j)))) •
            RibbonDiagramB.eval θM (cut j) := fun j => by
      have := hcol (e' j)
      simp only [eval_pairRing]
      exact sum_eval_encircled_pair hM _
    rw [h1]
    simp only [hev]
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    congr 1
    exact (h2 cut).trans ((congrArg L
      (spaceVal_boxGraph_cut k hθ (Φ.obj ∘ col₀) φM ψ hc)).trans (hL1 _))

end ThickGraph

end LatticeConjectures.Skein
