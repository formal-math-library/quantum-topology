/-
Every bend of a side of positive genus has the isomorphism of a stabilisation placed in its ball.
-/
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.SurfaceSplitting
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.PlacedClass
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.StabilisationInverse
import Canon.Lemmas.FurtherProofs.FloerNaturality.FloerSteps.Proofs.ClearStage
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.Proofs.GoodEdge
import Canon.Lemmas.FurtherProofs.FloerNaturality.SideVertex.Proofs.VertexOfSide
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerTheory.Naturality.ContinuationFamilies

/-!
# Isomorphisms of bends

A side of positive genus carries a stage which is clear of a given bend off the basepoint.  In the
ball of the bend this stage is stabilised, and with a long neck the stabilisation is an edge between
vertices whose chain map is an isomorphism up to homotopy.

## Main results

* `FurtherProofs.FloerNaturality.exists_isPlacedIso`: the isomorphism of an edge.
* `FurtherProofs.FloerNaturality.exists_hasLongNecks_of_isBendIn`: the disc of a bend.
* `FurtherProofs.FloerNaturality.exists_isPlacedIso_of_isBendIn`: that of a bend.
-/

open CategoryTheory Metric Set Filter Topology FloerAnalysis HeegaardFloer
open FurtherTheory.FloerNaturality FurtherProofs.SideVertex
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- **The isomorphism of a stabilisation** with a long neck, when a regular family over the strip
leads from the stretched path to that of the new vertex. -/
theorem exists_isPlacedIso {n n' : FloerVertex X f s} {K : StabilisationDatum n.diagram n.path}
    {ε : ℝ} {J' : n'.diagram.StructurePath} {B : Set X.carrier}
    (hadm : n.diagram.IsAdmissibleFor .minus s) (hgen : K.IsGeneralPosition s)
    (hlong : IsLongNeck K ε s J') (hp : IsPlacedIn B K ε n'.diagram J') {T : ℝ}
    {L : StripFamily 𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ) n'.diagram.SymProduct}
    (hL : IsStripFamily (range ∘ n'.diagram.lower) (range ∘ n'.diagram.upper) n'.diagram.marked
      n'.diagram.nearDiagonal n'.diagram.metric univ J' n'.path T L)
    (hreg : IsRegularStripFamily (range ∘ n'.diagram.lower) (range ∘ n'.diagram.upper) L) :
    ∃ m : vertexComplex n ≅ vertexComplex n', IsPlacedIso B n n' m := by
  obtain ⟨φ, hφ⟩ := exists_isStabilisationChainMap hlong hL hreg
  obtain ⟨ψ, hψ⟩ := exists_isHomotopyInverse_of_isStabilisationChainMap hlong hφ
  exact ⟨VariableComplex.isoMk (C := vertexComplex n) (C' := vertexComplex n') hψ,
    K, ε, J', φ, hψ.1, hadm, hgen, hlong, hp, hφ, rfl⟩

/-- A ball which meets the old surface in the disc of the sum and outside which the sides agree is
the ball of the placement. -/
theorem isPlacementBall_of_upperBody {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
    {J' : D'.StructurePath} {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)}
    {h : K.ConnectedSum ε ≃ₜ D'.Surface} (hp : K.IsPlacedBy ε D' J' h)
    {c : OpenPartialHomeomorph X.carrier E3} (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X.carrier)
    (hct : closedBall 0 1 ⊆ c.target)
    (hdisc : ∀ x, x ∈ K.chart.symm '' closedBall 0 1 ↔ D.inclusion x ∈ c.symm '' closedBall 0 1)
    (hside : ∀ x ∉ c.symm '' closedBall 0 1, x ∈ D'.upperBody ↔ x ∈ D.upperBody) :
    IsPlacementBall (D' := D') K ε h c := by
  have hH := D.isDiagram.complexStructure.isHeegaardSplitting
  have hH' := D'.isDiagram.complexStructure.isHeegaardSplitting
  have hcl : IsClosed (c.symm '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hct)).isClosed
  have hlow : ∀ x ∉ c.symm '' closedBall 0 1, x ∈ D'.lowerBody ↔ x ∈ D.lowerBody := fun x hx => by
    rw [← Grid.closure_compl_snd hH, ← Grid.closure_compl_snd hH', mem_closure_iff_frequently,
      mem_closure_iff_frequently]
    exact frequently_congr <| by
      filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy using not_congr (hside y hy)
  refine ⟨hc, hct, ?_, fun q hq => ?_, Set.ext fun x => and_congr_left (hlow x),
    Set.ext fun x => and_congr_left (hside x)⟩
  · ext y
    constructor
    · rintro ⟨hy, x, rfl⟩
      exact mem_image_of_mem _ ((hdisc x).2 hy)
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hdisc x).1 hx, mem_range_self x⟩
  · by_contra hn
    obtain ⟨x, hx⟩ : D'.inclusion (h q) ∈ range D.inclusion := by
      have hq' := D'.isDiagram.complexStructure.range_eq.le (mem_range_self (h q))
      rw [D.isDiagram.complexStructure.range_eq]
      exact ⟨(hlow _ hn).1 hq'.1, (hside _ hn).1 hq'.2⟩
    have hxK : x ∉ K.chart.symm '' closedBall 0 1 := fun hxK => hn (hx ▸ (hdisc x).1 hxK)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hold, -⟩ := hp
    exact hq ⟨x, hxK, h.injective (D'.isDiagram.complexStructure.isEmbedding.injective
      ((hold x hxK).trans hx))⟩

/-- A vertex has the side whose complement is its upper handlebody. -/
theorem side_eq_of_upperBody_eq {n : FloerVertex X f s} {U : BasedSide X}
    (h : n.diagram.upperBody = U.carrierᶜ) : n.side = U := by
  refine BasedSide.ext ?_
  show interior n.diagram.lowerBody = U.carrier
  rw [MOV.interior_fst_eq n.diagram.isDiagram.complexStructure.isHeegaardSplitting, h, compl_compl]

section Bends

variable [Fact (1 ≤ (3 : ℝ≥0∞))] (hgood : HasGoodNecks X) {U V : BasedSide X}
  {N : Canon.SplittingNode X.toClosed} (hU : Canon.IsFlowMovable 3 N.middle.lowSide U.carrier)
  (hN : 0 < N.genus) {ψ : OpenPartialHomeomorph X.carrier E3}
  (hψ : IsBendIn ψ U.carrier V.carrier) (hw : X.basepoint ∉ ψ.source)
include hgood hU hN hψ hw

/-- **Bends of sides of positive genus** are stabilisations with arbitrarily long necks at one disc,
in their balls. -/
theorem exists_hasLongNecks_of_isBendIn :
    ∃ (m : FloerVertex X f s) (z : OpenPartialHomeomorph m.diagram.Surface ℂ), m.side = U ∧
      HasLongNecks m z (fun m' => m'.side = V) ∧
      ∃ c : OpenPartialHomeomorph X.carrier E3,
        c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X.carrier ∧ closedBall 0 1 ⊆ c.target ∧
        c.symm '' closedBall 0 1 ⊆ ψ.symm '' closedBall 0 128 ∧
        (∀ x, x ∈ z.symm '' closedBall 0 1 ↔ m.diagram.inclusion x ∈ c.symm '' closedBall 0 1) ∧
        ∀ x ∉ c.symm '' closedBall 0 1, x ∈ V.carrier ↔ x ∈ U.carrier := by
  have hopen : ∀ W : BasedSide X, IsOpen W.carrier := fun W => by
    obtain ⟨g, -, Z, h, hh, e⟩ := W.exists_isSplittingSet
    rw [← e]
    exact isOpen_lt hh.cut.contMDiff.continuous continuous_const
  have hψ' : MOV.IsBendChart (M := X.toClosed) {X.basepoint} U.carrier V.carrier ψ :=
    ⟨hψ.mem_maximalAtlas, hψ.closedBall_subset, hψ.mem_iff, hψ.mem_iff_of_notMem,
      disjoint_singleton_right.2 hw⟩
  -- a stage clear of the bend
  obtain ⟨A₀, hA₀, hw₀⟩ := exists_stage hU (hopen U) hN U.mem_frontier
  obtain ⟨A₁, hadm₁, hA₁, hw₁⟩ := exists_stronglyAdmissible s (A := A₀) ⟨_, hA₀ ▸ hU⟩ hw₀
  rw [hA₀] at hA₁
  obtain ⟨A, hcar, hA, hwA, i, hi⟩ := exists_clearStage (A := A₁) ⟨_, hA₁ ▸ hU⟩ hw₁
    (hA₁ ▸ hψ' : MOV.IsBendChart (M := X.toClosed) {X.basepoint} A₁.side V.carrier ψ)
  rw [hA₁] at hA
  have hadm := hcar.isStronglyAdmissibleFor hadm₁
  -- the chart off the circles
  set L : Set A.diagram.Surface := ⋃ j, range (A.diagram.lower j) ∪ range (A.diagram.upper j)
  have hL : IsCompact L := isCompact_iUnion fun j =>
    (isCompact_range (A.diagram.lower_isSmoothEmbedding j).isEmbedding.continuous).union
      (isCompact_range (A.diagram.upper_isSmoothEmbedding j).isEmbedding.continuous)
  have hO : IsOpen (A.map '' L)ᶜ :=
    (hL.image A.placed.isEmbedding.continuous).isClosed.isOpen_compl
  have hχ := hψ'.restrOpen hO <| by
    rintro x hx ⟨y, hy, rfl⟩
    exact connectedComponentIn_subset _ _ (hi y hx) hy
  rw [← hA] at hχ hU
  have hoff : ∀ γ : Circle → A.diagram.Surface, range γ ⊆ L →
      Disjoint (ψ.restrOpen _ hO).source (range (A.map ∘ γ)) := fun γ hγ => by
    rw [range_comp]
    exact disjoint_left.2 fun x hx hx' => hx.2 (image_mono hγ hx')
  have hlow := fun j => hoff _ (subset_union_left.trans
    (subset_iUnion (fun j => range (A.diagram.lower j) ∪ range (A.diagram.upper j)) j))
  have hupp := fun j => hoff _ (subset_union_right.trans
    (subset_iUnion (fun j => range (A.diagram.lower j) ∪ range (A.diagram.upper j)) j))
  have hbase : Disjoint (ψ.restrOpen _ hO).source (A.map '' range A.diagram.w) :=
    hwA.symm ▸ hχ.2.2.2.2
  have hχ' : MOV.IsBendChart (M := X.toClosed) ∅ A.side V.carrier (ψ.restrOpen _ hO) :=
    ⟨hχ.1, hχ.2.1, hχ.2.2.1, hχ.2.2.2.1, disjoint_empty _⟩
  -- its stabilisation
  obtain ⟨Q, e, q, g, hq, hk, hQ, hst, hmap, hQw, hfix, hoval⟩ :=
    MOV.exists_stabilisation hU hχ' A.placed hlow hupp (z := ∅) (by rwa [union_empty])
  rw [image_empty] at hst
  let B : MOV.Stage X.toClosed := ⟨Q, hk.trans A.k_eq_one, V.carrier, hopen V, e, hQ⟩
  have hbase' : Disjoint (ψ.restrOpen _ hO).source (range (A.map ∘ A.diagram.w)) := by
    rwa [range_comp]
  have hreg : ∃ m, q ∈ connectedComponentIn Lᶜ (A.diagram.w m) := ⟨i, hi q ⟨0, by simp, hq.symm⟩⟩
  have hB : B.IsStronglyAdmissibleFor X.orientation s :=
    MOV.Stage.IsBendStep.isStronglyAdmissibleFor
      ⟨_, q, g, hχ', hq, hlow, hupp, hbase', hreg, hst, hmap, hQw, hfix, hoval⟩ hadm
  have hwB : B.IsAtPoint X.basepoint := by
    refine Eq.trans ?_ hwA
    show e '' range Q.w = _
    rw [hQw, image_image]
    exact image_congr fun x hx => (hfix x fun hs =>
      absurd hs (disjoint_right.1 hbase (mem_image_of_mem _ hx))).2
  -- the edge
  have hJ : ∀ D : AnalyticDiagram X.orientation, (GenericPaths D).Nonempty :=
    FloerTheory.GenericPaths.nonempty_genericPaths
  obtain ⟨n, hn, hnadm⟩ := A.exists_vertex_over hadm hwA f hJ
  obtain ⟨n', hn', -⟩ := B.exists_vertex_over hB hwB f hJ
  obtain ⟨m, z, hm, hz, hc⟩ := exists_hasLongNecks_of_isBendChart hgood hn hn' (hnadm .minus)
    hχ' hq hlow hupp hbase' hreg hmap hQw fun x hx => (hfix x hx).2
  exact ⟨m, z, side_eq_of_upperBody_eq (hA ▸ hm.upperBody_eq),
    hz.mono fun m' hm' => side_eq_of_upperBody_eq hm'.upperBody_eq, hA ▸ hc⟩

/-- **Bends of sides of positive genus** have isomorphisms of stabilisations placed in their
balls. -/
theorem exists_isPlacedIso_of_isBendIn :
    ∃ (n n' : FloerVertex X f s) (m : vertexComplex n ≅ vertexComplex n'),
      n.side = U ∧ n'.side = V ∧ IsPlacedIso (ψ.symm '' closedBall 0 128) n n' m := by
  obtain ⟨m, z, hm, ⟨hzm, hz, hdisj, hnear, hadm, hgen, -, hε⟩, c, hc, hct, hcψ, hdisc, hside⟩ :=
    exists_hasLongNecks_of_isBendIn (f := f) (s := s) hgood hU hN hψ hw
  obtain ⟨ε, m', hd', J', hm', ⟨hg, hε, h, hp⟩, hlong, hr⟩ := hε.exists
  have hr₁ := FloerTheory.GenericPaths.isRegular_of_mem hd' m'.mem_generic
  obtain ⟨T, H, hH, hHr⟩ := FloerTheory.ContinuationEdge.exists_isRegularStripFamily' m'.diagram hd'
    hr.1 hr.2 hr₁.1 hr₁.2
  have hu : ∀ n : FloerVertex X f s, n.diagram.upperBody = n.side.carrierᶜ := fun n =>
    (compl_eq_comm.1
      (MOV.interior_fst_eq n.diagram.isDiagram.complexStructure.isHeegaardSplitting).symm).symm
  have hball := isPlacementBall_of_upperBody hp hc hct hdisc fun x hx => by
    rw [hu, hu, hm, hm']
    exact not_congr (hside x hx)
  obtain ⟨a, ha⟩ := exists_isPlacedIso hadm hgen hlong ⟨hg, hε, h, hp, c, hball, hcψ⟩ hH hHr
  exact ⟨m, m', a, hm, hm', ha⟩

end Bends

end FurtherProofs.FloerNaturality

end
