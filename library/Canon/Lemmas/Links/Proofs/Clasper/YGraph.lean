/-
Y-graphs as surfaces and as embedded handlebodies.
-/
import Canon.Lemmas.Clasper.FramedDehn
import Canon.Lemmas.Clasper.FramedSurgeryResult
import Canon.Lemmas.Clasper.SurgeryFamilyIndependence
import Canon.Lemmas.Clasper.SurgeryHausdorff
import Canon.Lemmas.Links.Proofs.Clasper.StandardHandlebody
import Canon.Lemmas.Links.Proofs.Surgery.FramedSurgery

/-!
# Y-graphs as surfaces and as embedded handlebodies

A Y-graph in an oriented 3-manifold is described in two ways.  For
`Clasper.GraphClasper.IsYGraph` it is an embedded surface: a graph clasper made of a disc and three
annuli joined by three bands.  For `Canon.IsYGraph` it is an embedding of its regular neighbourhood,
the standard open handlebody of genus three.  The two notions agree: in the standard handlebody lies
one graph clasper, the standard Y-clasper, and the Y-graphs of the first kind are its images under
the Y-graphs of the second kind.  Surgery on the surface and on the handlebody has the same results.

## Main definitions

* `Published.Links.YGraph.Carries e Y G`: the map `e` carries the graph clasper `Y` to `G`.
* `Published.Links.YGraph.standardClasper`: the standard Y-clasper in the standard handlebody.

## Main results

* `Published.Links.YGraph.isYGraph_iff`: a graph clasper is a Y-graph if and only if some embedded
  handlebody carries the standard Y-clasper to it.
* `Published.Links.YGraph.exists_carries`: every embedded handlebody carries it to a Y-graph.
* `Published.Links.YGraph.isSurgeryResult_iff`: surgery has the same results.
-/

open Set Function Clasper
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published.Links.YGraph

section Carries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {γ : Set M} {γ' : Set M'}

/-- The map `e` carries the graph clasper `Y` to the graph clasper `G`: the leaves, disk-leaves,
nodes and edges of `G` are the images of those of `Y`, up to their numbering. -/
structure Carries (e : M → M') (Y : GraphClasper o γ) (G : GraphClasper o' γ') : Prop where
  leaf : ∃ s : Fin Y.numLeaves ≃ Fin G.numLeaves, ∀ i, G.leaf (s i) = e '' Y.leaf i
  diskLeaf : ∃ s : Fin Y.numDiskLeaves ≃ Fin G.numDiskLeaves,
    ∀ i, G.diskLeaf (s i) = e '' Y.diskLeaf i
  node : ∃ s : Fin Y.numNodes ≃ Fin G.numNodes, ∀ i, G.node (s i) = e '' Y.node i
  edge : ∃ s : Fin Y.numEdges ≃ Fin G.numEdges, ∀ i, G.edge (s i) = e '' Y.edge i

/-- A map which carries one graph clasper to another carries surface to surface. -/
theorem Carries.carrier {e : M → M'} {Y : GraphClasper o γ} {G : GraphClasper o' γ'}
    (h : Carries e Y G) : G.carrier = e '' Y.carrier := by
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  simp only [GraphClasper.carrier, image_union, image_iUnion, ← hs, ← ht, ← hu, ← hv,
    s.surjective.iUnion_comp, t.surjective.iUnion_comp, u.surjective.iUnion_comp,
    v.surjective.iUnion_comp]

/-- The image of a Y-graph is a Y-graph. -/
theorem Carries.isYGraph {e : M → M'} {Y : GraphClasper o γ} {G : GraphClasper o' γ'}
    (h : Carries e Y G) (he : ContinuousOn e Y.carrier) (hY : Y.IsYGraph) : G.IsYGraph := by
  have hc := h.carrier
  obtain ⟨⟨s, -⟩, ⟨t, -⟩, ⟨u, -⟩, -⟩ := h
  have hcard : ∀ {m n : ℕ}, (Fin m ≃ Fin n) → n = m := fun f => by
    simpa using (Fintype.card_congr f).symm
  exact ⟨(hcard u).trans hY.1, (hcard s).trans hY.2.1, (hcard t).trans hY.2.2.1,
    hc ▸ hY.2.2.2.image e he⟩

/-- Two graph claspers with the same pieces, up to numbering, have the same systems of solid tori
around their framed links. -/
theorem exists_isSurgeryTube_of_carries_id {G G' : GraphClasper o γ} (h : Carries id G G')
    {U : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (hκ : G.IsSurgeryTube U κ) :
    ∃ σ : Fin G'.numEdges × Bool ≃ Fin G.numEdges × Bool,
      G'.IsSurgeryTube U fun x => κ (σ x) := by
  obtain ⟨nl, nd, nn, ne, leaf, diskLeaf, node, edge, hat⟩ := G
  obtain ⟨nl', nd', nn', ne', leaf', diskLeaf', node', edge', hat'⟩ := G'
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := h
  dsimp only at a b c d ha hb hc hd κ hκ ⊢
  have hcard : ∀ {m n : ℕ}, (Fin m ≃ Fin n) → m = n := fun f => by
    simpa using Fintype.card_congr f
  obtain rfl := hcard a
  obtain rfl := hcard b
  obtain rfl := hcard c
  obtain rfl := hcard d
  obtain ⟨ends, twist, χ, hχ, rfl, hκf⟩ := hκ
  simp only [image_id] at ha hb hc hd
  let π : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 :=
    Equiv.sumCongr a.symm (Equiv.sumCongr b.symm (Equiv.prodCongr c.symm (Equiv.refl _)))
  have hπ : ∀ x, Sum.map a.symm (Sum.map b.symm (Prod.map c.symm id)) x = π x := fun x => rfl
  let ends' := π.trans (ends.trans (Equiv.prodCongr d (Equiv.refl _)))
  have h1 : ∀ x, (ends' x).1 = d (ends (π x)).1 := fun x => rfl
  have hr := hχ.relabel a.symm b.symm c.symm (ends' := ends') (twist' := twist ∘ d.symm)
    (edge' := edge') (fun x y => by rw [hπ, hπ, h1, h1, d.injective.eq_iff])
    (fun x => by rw [hπ, h1, comp_apply, Equiv.symm_apply_apply]) fun x => by rw [hπ, h1, hd]
  refine ⟨Equiv.prodCongr d.symm (Equiv.refl _), ends', twist ∘ d.symm,
    fun x => χ (Sum.map a.symm (Sum.map b.symm c.symm) x), ?_, ?_, fun x t w hw => ?_⟩
  · simpa only [← ha, ← hb, ← hc, Equiv.apply_symm_apply] using hr
  · rw [← (Equiv.sumCongr a.symm (Equiv.sumCongr b.symm c.symm)).surjective.iUnion_comp]
    exact iUnion_congr fun x => by rcases x with l | d | v <;> rfl
  · have e : Equiv.prodCongr d.symm (Equiv.refl _) (ends' x) = ends (π x) :=
      Prod.ext (d.symm_apply_apply _) rfl
    show κ (Equiv.prodCongr d.symm (Equiv.refl _) (ends' x)) (t, w) = _
    rw [e, hκf _ t w hw]
    rcases x with l | d | v <;> rfl

/-- A map which compares two atlases with the same incidences carries piece to piece. -/
theorem image_eq_of_comparison {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
    {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {leaf' : Fin nl → Set M'} {diskLeaf' : Fin nd → Set M'} {node' : Fin nn → Set M'}
    {edge' : Fin ne → Set M'} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
    {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    {χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M'}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o' γ' leaf' diskLeaf' node' edge' ends twist χ') {J : M → M'}
    (hJ : ∀ c, ∀ p ∈ chartDomain c, J (χ c p) = χ' c p) :
    (∀ l, leaf' l = J '' leaf l) ∧ (∀ d, diskLeaf' d = J '' diskLeaf d) ∧
      (∀ v, node' v = J '' node v) ∧ ∀ e, edge' e = J '' edge e := by
  have key : ∀ c, ∀ A ⊆ chartDomain c, χ' c '' A = J '' (χ c '' A) := fun c A hA => by
    rw [image_image]
    exact image_congr fun p hp => (hJ c p (hA hp)).symm
  obtain ⟨-, -, h1, h2, h3, h4, -⟩ := h
  obtain ⟨-, -, h1', h2', h3', h4', -⟩ := h'
  refine ⟨fun l => ?_, fun d => ?_, fun v => ?_, fun e => ?_⟩
  · rw [h1', h1]
    exact key (Sum.inl l) _ (stdPiece_subset_chartDomain (Sum.inl l))
  · rw [h2', h2]
    exact key (Sum.inr (Sum.inl d)) _ (stdPiece_subset_chartDomain (Sum.inr (Sum.inl d)))
  · rw [h3', h3]
    exact key (Sum.inr (Sum.inr v)) _ (stdPiece_subset_chartDomain (Sum.inr (Sum.inr v)))
  · obtain ⟨x, hx⟩ := ends.surjective (e, false)
    have e1 : (ends x).1 = e := by rw [hx]
    rw [← e1, h4', h4, key _ _ (slotRot_image_stdBand_subset_chartDomain x)]

end Carries

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The flat Y-clasper in `ℝ × ℂ`, for the empty set. -/
abbrev flat : GraphClasper stdOr (∅ : Set (ℝ × ℂ)) := flatY ∅ (fun _ _ _ => id) fun _ _ => id

/-- **Every Y-graph is an embedded copy of the flat Y-clasper, with its surface.**  For a system of
solid tori of a Y-graph in the neighbourhood `U` there is a map which embeds the region covered by
the charts of the flat Y-clasper onto `U`, preserving orientation, carries the flat Y-clasper to
the Y-graph, and carries its solid tori, numbered by `σ` and run backwards where `s` says so, to
the given ones. -/
theorem exists_surfaceModel [T2Space M] {γ : Set M} {G : GraphClasper o γ}
    (hY : G.IsYGraph) {U : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (hκ : G.IsSurgeryTube U κ) :
    ∃ (J : ℝ × ℂ → M) (σ : Bool × Fin 3 ≃ Fin G.numEdges × Bool) (s : Bool × Fin 3 → Bool),
      InjOn J flatYDomain ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ J flatYDomain ∧
        (∀ y ∈ flatYDomain, stdOr.PreservesAt o J y) ∧ J '' flatYDomain = U ∧ Carries J flat G ∧
        ∀ c t (w : ℂ), ‖w‖ ≤ 1 → κ (σ c) (t, w) = J (flatYTube c (Clasper.turn (s c) (t, w))) := by
  obtain ⟨hn, hl, hd, hc⟩ := hY
  obtain ⟨nl, nd, nn, ne, leaf, diskLeaf, node, edge, hat⟩ := G
  dsimp only at hn hl hd κ hκ ⊢
  subst hn hl hd
  have hne : ne = 3 := by
    obtain ⟨ends, -, -, -⟩ := hat
    have := Fintype.card_congr ends
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
    omega
  subst hne
  obtain ⟨ends, twist, χ, hχ, rfl, hκf⟩ := hκ
  have hconn := hχ.connected_incidenceGraph hc
  -- the slot at the far end of the edge at each leaf
  have hr : ∀ l : Fin 3, ∃ k : Fin 3,
      (ends (Sum.inr (Sum.inr (0, k)))).1 = (ends (Sum.inl l)).1 := by
    intro l
    let y := ends.symm ((ends (Sum.inl l)).1, !(ends (Sum.inl l)).2)
    have hy1 : (ends y).1 = (ends (Sum.inl l)).1 := by simp [y]
    have hyne : y ≠ Sum.inl l := fun e => by
      have := congrArg (fun z => (ends z).2) e
      simp [y] at this
    obtain ⟨v, k, hvk⟩ := exists_node_of_connected_incidenceGraph hconn rfl Nat.one_pos l hy1 hyne
    obtain rfl : v = 0 := Subsingleton.elim _ _
    exact ⟨k, hvk ▸ hy1⟩
  choose r hr using hr
  have hrinj : Function.Injective r := fun l l' e => by
    have h2 : (ends (Sum.inl l')).1 = (ends (Sum.inl l)).1 := by rw [← hr l', ← e, hr l]
    rcases eq_or_eq_of_ends_fst_eq
      (a := Sum.inl l) (b := Sum.inr (Sum.inr (0, r l))) (by simp) (hr l) h2 with h | h
    · simpa using h.symm
    · exact absurd h (by simp)
  let πl : Fin 3 ≃ Fin 3 := (Equiv.ofBijective r (Finite.injective_iff_bijective.1 hrinj)).symm
  have hπ : ∀ k, r (πl k) = k := fun k =>
    (Equiv.ofBijective r (Finite.injective_iff_bijective.1 hrinj)).apply_symm_apply k
  have hinj : Function.Injective fun k : Fin 3 => (ends (Sum.inr (Sum.inr (0, k)))).1 := by
    intro k k' e
    obtain ⟨l, rfl⟩ := (Finite.injective_iff_surjective.1 hrinj) k
    rcases eq_or_eq_of_ends_fst_eq (x := Sum.inr (Sum.inr ((0 : Fin 1), k')))
      (a := Sum.inl l) (b := Sum.inr (Sum.inr (0, r l))) (by simp) (hr l) (e.symm.trans (hr l))
      with h | h
    · exact absurd h (by simp)
    · simpa using h.symm
  -- the edge at a renumbered place
  have hg : ∀ x : Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3,
      (ends (Sum.map πl (Sum.map (Equiv.refl (Fin 0)) (Prod.map (Equiv.refl (Fin 1)) id)) x)).1 =
        (ends (Sum.inr (Sum.inr (0, (flatYEnds x).1)))).1 := by
    rintro (k | d | ⟨v, k⟩)
    · show (ends (Sum.inl (πl k))).1 = (ends (Sum.inr (Sum.inr (0, k)))).1
      rw [← hr, hπ]
    · exact d.elim0
    · obtain rfl : v = 0 := Subsingleton.elim _ _
      rfl
  have hrel := hχ.relabel πl (Equiv.refl _) (Equiv.refl _)
    (edge' := fun e => edge (ends (Sum.inr (Sum.inr (0, e)))).1) (ends' := flatYEnds)
    (twist' := fun e => twist (ends (Sum.inr (Sum.inr (0, e)))).1)
    (fun x y => by rw [hg, hg]; exact hinj.eq_iff.symm) (fun x => by rw [hg])
    (fun x => by rw [hg])
  -- the flat Y-clasper with the same twists
  let S : Fin 3 ⊕ Fin 0 ⊕ Fin 1 → Bool :=
    Sum.elim (fun k => twist (ends (Sum.inr (Sum.inr (0, k)))).1) fun _ => false
  have hA := (isAtlas_flatY (∅ : Set (ℝ × ℂ)) (fun _ _ _ => id) (fun _ _ => id)).turn S
  have hplace : (turnPlace S).trans flatYEnds = flatYEnds := by
    refine Equiv.ext fun x => ?_
    rcases x with l | d | ⟨v, k⟩
    · rfl
    · exact d.elim0
    · rfl
  have htw : turnTwist flatYEnds (fun _ => false) S =
      fun e => twist (ends (Sum.inr (Sum.inr (0, e)))).1 := by
    funext e
    show xor false (xor false (twist (ends (Sum.inr (Sum.inr (0, e)))).1)) = _
    simp
  rw [hplace, htw] at hA
  have : Nonempty M := ⟨χ (Sum.inr (Sum.inr 0)) 0⟩
  obtain ⟨J, hJ, hJinj, hJsm, hJor⟩ := hA.exists_comparison hrel
  have hdom : (⋃ c, (flatYChart c ∘ Clasper.turn (S c)) '' chartDomain c) = flatYDomain :=
    iUnion_congr fun c => by rw [image_comp, turn_image_chartDomain]
  rw [hdom] at hJinj hJsm hJor
  let πp : Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3 ≃ Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3 :=
    Equiv.sumCongr πl (Equiv.refl _)
  refine ⟨J, flatYPlace.trans (πp.trans ends), fun c => S (endConstituent (flatYPlace c)), hJinj,
    fun y hy => (hJsm y hy).contMDiffWithinAt, hJor, ?_, ?_, ?_⟩
  · rw [← hdom, image_iUnion,
      ← (Equiv.sumCongr πl (Equiv.refl (Fin 0 ⊕ Fin 1))).surjective.iUnion_comp
        (fun c => χ c '' chartDomain c)]
    refine iUnion_congr fun c => ?_
    rcases c with k | d | v
    · rw [image_image]
      exact image_congr fun p hp => hJ (Sum.inl k) p hp
    · exact d.elim0
    · rw [image_image]
      exact image_congr fun p hp => hJ (Sum.inr (Sum.inr v)) p hp
  · obtain ⟨h1, -, h3, h4⟩ := image_eq_of_comparison hA hrel hJ
    exact ⟨⟨πl, h1⟩, ⟨Equiv.refl _, fun d => d.elim0⟩, ⟨Equiv.refl _, h3⟩,
      ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), h4⟩⟩
  · intro c t w hw
    have hw' : ‖(Clasper.turn (S (endConstituent (flatYPlace c))) (t, w)).2‖ ≤ 1 := by
      rw [norm_turn_snd]
      exact hw
    show κ (ends (πp (flatYPlace c))) (t, w) = J (flatYTube c _)
    rw [hκf _ t w hw, flatYTube, placeTube, discMap, discCompress_of_norm_le_one hw']
    have hmem := slotRot_stdTube_mem_chartDomain_of_norm_le_two
      (flatYPlace c) t (hw.trans one_le_two)
    beta_reduce
    revert hmem
    generalize flatYPlace c = x
    rcases x with k | d | ⟨v, k⟩
    · intro hmem
      refine (hJ (Sum.inl k) _ hmem).symm.trans (congrArg J (congrArg (flatYChart _) ?_))
      show Clasper.turn (S (Sum.inl k)) (slotRot 0 (stdTube (t, w))) = _
      have h0 : ∀ p : ℝ × ℂ, slotRot 0 p = p := fun p => by simp [slotRot, slotDir]
      rw [h0, turn_stdTube]
      exact (h0 _).symm
    · exact d.elim0
    · exact fun hmem => (hJ (Sum.inr (Sum.inr v)) _ hmem).symm

/-! ### The standard Y-clasper in the standard handlebody -/

/-- An embedding of `ℝ × ℂ` in space which carries the region of the flat Y-clasper into the
standard handlebody and its solid tori to standard tubes. -/
def toSpace : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := exists_handlebodyModel.choose

theorem toSpace_spec :
    Injective toSpace ∧ ContDiff ℝ ∞ toSpace ∧
      (∀ y, stdOr.PreservesAt (Manifold.Orientation.euclidean 3) toSpace y) ∧
      MapsTo toSpace flatYDomain Canon.yGraphDomain :=
  exists_handlebodyModel.choose_spec.choose_spec.1

/-- An embedding of the standard handlebody in the region of the flat Y-clasper, which undoes
`toSpace` on the surface and on the solid tori. -/
def fromSpace : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ := exists_handlebodyModel.choose_spec.choose

theorem fromSpace_spec :
    InjOn fromSpace Canon.yGraphDomain ∧ ContDiffOn ℝ ∞ fromSpace Canon.yGraphDomain ∧
      (∀ p ∈ Canon.yGraphDomain,
        (Manifold.Orientation.euclidean 3).PreservesAt stdOr fromSpace p) ∧
      MapsTo fromSpace Canon.yGraphDomain flatYDomain :=
  exists_handlebodyModel.choose_spec.choose_spec.2.1

theorem fromSpace_toSpace {y : ℝ × ℂ} (hy : y ∈ flatYCore) : fromSpace (toSpace y) = y :=
  exists_handlebodyModel.choose_spec.choose_spec.2.2.1 y hy

/-- The standard tubes in the standard handlebody which come from the flat Y-clasper. -/
def standardTubes (c : Bool × Fin 3) : Circle × ℂ → EuclideanSpace ℝ (Fin 3) :=
  toSpace ∘ tubeCircleForm flatYTube c

theorem isStandardYGraphTubes_standardTubes : Canon.IsStandardYGraphTubes standardTubes :=
  exists_handlebodyModel.choose_spec.choose_spec.2.2.2

/-- The extended solid tori of the flat Y-clasper are a system of solid tori around its framed
link. -/
theorem isSurgeryTube_flat : flat.IsSurgeryTube flatYDomain fun x => flatYTube (x.2, x.1) :=
  isSurgeryTube_flatY _ fun x t w hw => by
    show placeTube flatYChart discCompress (flatYEnds.symm (flatYEnds x)) (t, w) = _
    rw [Equiv.symm_apply_apply]
    exact placeTube_of_norm_le_one _ isDiscCompression_discCompress x t hw

/-- The standard Y-clasper: the image of the flat Y-clasper in the standard handlebody. -/
def standardClasper :
    GraphClasper (Manifold.Orientation.euclidean 3) (∅ : Set (EuclideanSpace ℝ (Fin 3))) :=
  flat.mapOn _ ∅ toSpace univ ⟨_, _, isSurgeryTube_flat, subset_univ _⟩
    (fun x _ => toSpace_spec.2.1.contMDiff x) toSpace_spec.1.injOn (fun x _ => toSpace_spec.2.2.1 x)
    (fun x _ => by rw [ModelWithCorners.interior_eq_univ]; trivial) fun _ _ => Iff.rfl

/-- The framed link of the standard Y-clasper is the one of the standard tubes. -/
theorem isSurgeryTube_standardClasper :
    standardClasper.IsSurgeryTube (toSpace '' flatYDomain)
      fun x => Canon.solidTorusCover (standardTubes (x.2, x.1)) := by
  have h := isSurgeryTube_flat.mapOn (o' := Manifold.Orientation.euclidean 3) (γ' := ∅)
    (fun x _ => toSpace_spec.2.1.contMDiff x) toSpace_spec.1.injOn (fun x _ => toSpace_spec.2.2.1 x)
    (fun x _ => by rw [ModelWithCorners.interior_eq_univ]; trivial) (fun _ _ => Iff.rfl)
    (subset_univ _)
  have e : (fun x : Fin standardClasper.numEdges × Bool =>
      Canon.solidTorusCover (standardTubes (x.2, x.1))) = fun x => toSpace ∘ flatYTube (x.2, x.1) :=
    funext fun x => funext fun p =>
      congrArg toSpace (flatYTube_eq_of_exp_eq _ (Circle.exp_arg _) _)
  rw [e]
  exact h

/-- The standard Y-clasper is a Y-graph. -/
theorem isYGraph_standardClasper : standardClasper.IsYGraph :=
  ⟨rfl, rfl, rfl, by
    rw [standardClasper, GraphClasper.carrier_mapOn]
    exact isConnected_flatY_carrier.image _ toSpace_spec.2.1.continuous.continuousOn⟩

/-- The surface of the flat Y-clasper lies in the set which the squeeze fixes. -/
theorem carrier_flat_subset : flat.carrier ⊆ flatYCore := by
  show (flatY (∅ : Set (ℝ × ℂ)) _ _).carrier ⊆ flatYCore
  rw [flatY_carrier]
  exact union_subset (union_subset (iUnion_subset image_stdAnnulus_subset) stdDisc_subset)
    (iUnion_subset slotRot_image_stdBand_subset)

/-- The standard Y-clasper lies in the standard handlebody, with its solid tori. -/
theorem image_flatYDomain_subset : toSpace '' flatYDomain ⊆ Canon.yGraphDomain :=
  toSpace_spec.2.2.2.image_subset

/-! ### Y-graphs as embedded handlebodies and as surfaces -/

/-- What it means that `e` is a Y-graph in the sense of an embedded handlebody. -/
theorem spec_of_isYGraph {e : EuclideanSpace ℝ (Fin 3) → M} (he : Canon.IsYGraph o.toOther e) :
    InjOn e Canon.yGraphDomain ∧ (∀ p ∈ Canon.yGraphDomain, ContMDiffAt (𝓡 3) (𝓡 3) ∞ e p) ∧
      ∀ p ∈ Canon.yGraphDomain, (Manifold.Orientation.euclidean 3).PreservesAt o e p := by
  refine ⟨fun p hp q hq h => congrArg Subtype.val (he.isOpenEmbedding.injective
    (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) h), fun p hp => (he.isLocalDiffeomorphAt p hp).contMDiffAt,
    fun p hp => ((Manifold.Orientation.euclidean 3).preservesAt_iff_other o e p).2 ?_⟩
  show Canon.PreservesOrientation _ ((Manifold.Orientation.euclidean 3).toOther.orient p) _
  rw [Manifold.Orientation.toOther_euclidean]
  exact he.orientation p hp

/-- **An embedded handlebody gives a surface.**  A Y-graph `e` in the sense of `Canon.IsYGraph`
which misses the set `γ` carries the standard Y-clasper to a graph clasper for `γ`, which is a
Y-graph in the sense of `Clasper.GraphClasper.IsYGraph`. -/
theorem exists_carries {e : EuclideanSpace ℝ (Fin 3) → M} (he : Canon.IsYGraph o.toOther e)
    {γ : Set M} (hγ : Disjoint (e '' Canon.yGraphDomain) γ) :
    ∃ G : GraphClasper o γ, Carries e standardClasper G ∧ G.IsYGraph := by
  obtain ⟨h1, h2, h3⟩ := spec_of_isYGraph he
  let G := standardClasper.mapOn o γ e Canon.yGraphDomain
    ⟨_, _, isSurgeryTube_standardClasper, image_flatYDomain_subset⟩ h2 h1 h3
    (fun x _ => by rw [ModelWithCorners.interior_eq_univ]; trivial)
    fun x hx => iff_of_false (disjoint_left.1 hγ (mem_image_of_mem e hx)) (notMem_empty x)
  have hG : Carries e standardClasper G :=
    ⟨⟨Equiv.refl _, fun _ => rfl⟩, ⟨Equiv.refl _, fun _ => rfl⟩, ⟨Equiv.refl _, fun _ => rfl⟩,
      ⟨Equiv.refl _, fun _ => rfl⟩⟩
  refine ⟨G, hG, hG.isYGraph ?_ isYGraph_standardClasper⟩
  exact fun x hx => (h2 x (image_flatYDomain_subset
    (isSurgeryTube_standardClasper.carrier_subset_tube hx))).continuousAt.continuousWithinAt

/-- The neighbourhood of a graph clasper without disk-leaves misses the link. -/
theorem disjoint_of_isSurgeryTube {γ : Set M} {G : GraphClasper o γ} (hd : G.numDiskLeaves = 0)
    {U : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (hκ : G.IsSurgeryTube U κ) :
    Disjoint U γ := by
  obtain ⟨ends, twist, χ, ⟨-, -, -, -, -, -, -, h1, h2, -⟩, rfl, -⟩ := hκ
  refine disjoint_left.2 fun x hx => ?_
  obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hx
  rcases c with l | d | v
  · exact h1 l p hp
  · exact (Fin.cast hd d).elim0
  · exact h2 v p hp

/-- **A surface gives an embedded handlebody.**  Let the graph clasper `G` be a Y-graph in the sense
of `Clasper.GraphClasper.IsYGraph`, with a system `κ` of solid tori around its framed link in the
neighbourhood `U`.  Some Y-graph `e` in the sense of `Canon.IsYGraph`, with values in `U`, carries
the standard Y-clasper to `G` and the standard tubes to the solid tori `κ`, some of them run
backwards. -/
theorem exists_isYGraph_carries [T2Space M] {γ : Set M} {G : GraphClasper o γ} (hG : G.IsYGraph)
    {U : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (hκ : G.IsSurgeryTube U κ) :
    ∃ (e : EuclideanSpace ℝ (Fin 3) → M) (σ : Bool × Fin 3 ≃ Fin G.numEdges × Bool)
      (s : Bool × Fin 3 → Bool), Canon.IsYGraph o.toOther e ∧ e '' Canon.yGraphDomain ⊆ U ∧
        Carries e standardClasper G ∧ ∀ c t (w : ℂ), ‖w‖ ≤ 1 → κ (σ c) (t, w) =
          e (Canon.solidTorusCover (standardTubes c) (Clasper.turn (s c) (t, w))) := by
  obtain ⟨F, σ, s, hFi, hF, hFo, hFU, hFG, hFκ⟩ := exists_surfaceModel hG hκ
  obtain ⟨hJi, hJ, hJo, hJD⟩ := fromSpace_spec
  have hcar : ∀ A ⊆ flatYCore, F '' A = (F ∘ fromSpace) '' (toSpace '' A) := fun A hA => by
    rw [image_image]
    exact image_congr fun y hy => by rw [comp_apply, fromSpace_toSpace (hA hy)]
  refine ⟨F ∘ fromSpace, σ, s, isYGraph_of_preservesAt (hFi.comp hJi hJD)
    (hF.comp hJ.contMDiffOn hJD) fun p hp => ?_, ?_, ?_, fun c t w hw => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hFo _ (hJD hp)) (hJo p hp)
      ((hF.contMDiffAt (isOpen_flatYDomain.mem_nhds (hJD hp))).mdifferentiableAt (by simp))
      ((hJ.contMDiffOn.contMDiffAt (Canon.isOpen_yGraphDomain.mem_nhds hp)).mdifferentiableAt
        (by simp))
  · rw [image_comp, ← hFU]
    exact image_mono hJD.image_subset
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hFG
    exact ⟨⟨a, fun i => (ha i).trans (hcar _ (image_stdAnnulus_subset i))⟩,
      ⟨b, fun i => i.elim0⟩, ⟨c, fun i => (hc i).trans (hcar _ stdDisc_subset)⟩,
      ⟨d, fun i => (hd i).trans (hcar _ (slotRot_image_stdBand_subset i))⟩⟩
  · have h1 : ∀ p, Canon.solidTorusCover (standardTubes c) p = toSpace (flatYTube c p) := fun p =>
      congrArg toSpace (flatYTube_eq_of_exp_eq _ (Circle.exp_arg _) _)
    rw [hFκ c t w hw, comp_apply, h1,
      fromSpace_toSpace (flatYTubeRegion_subset (flatYTube_mem_flatYTubeRegion _ _))]

/-- **Y-graphs as surfaces and as embedded handlebodies agree.**  A graph clasper `G` for the set
`γ` in an oriented 3-manifold is a Y-graph in the sense of `Clasper.GraphClasper.IsYGraph` if and
only if it is the image of the standard Y-clasper under a Y-graph in the sense of
`Canon.IsYGraph`, an embedding of the standard handlebody, which misses `γ`.  Every embedding of
this kind has such an image (`exists_carries`). -/
theorem isYGraph_iff [T2Space M] {γ : Set M} (G : GraphClasper o γ) :
    G.IsYGraph ↔ ∃ e : EuclideanSpace ℝ (Fin 3) → M, Canon.IsYGraph o.toOther e ∧
      Disjoint (e '' Canon.yGraphDomain) γ ∧ Carries e standardClasper G := by
  refine ⟨fun hG => ?_, fun ⟨e, he, _, h⟩ => h.isYGraph ?_ isYGraph_standardClasper⟩
  · obtain ⟨U, κ, hκ, -⟩ := G.exists_isSurgeryTube_tube
    obtain ⟨e, -, -, he, heU, h, -⟩ := exists_isYGraph_carries hG hκ
    exact ⟨e, he, (disjoint_of_isSurgeryTube hG.2.2.1 hκ).mono_left heU, h⟩
  · exact fun x hx => ((spec_of_isYGraph he).2.1 x (image_flatYDomain_subset
      (isSurgeryTube_standardClasper.carrier_subset_tube hx))).continuousAt.continuousWithinAt

/-! ### Surgery -/

open FramedSurgery

/-- The framed link of the clasper which a Y-graph `e` carries is the image of the standard
tubes. -/
theorem exists_isSurgeryTube {e : EuclideanSpace ℝ (Fin 3) → M} (he : Canon.IsYGraph o.toOther e)
    {γ : Set M} (hγ : Disjoint (e '' Canon.yGraphDomain) γ) {G : GraphClasper o γ}
    (h : Carries e standardClasper G) :
    ∃ (U : Set M) (σ : Fin G.numEdges × Bool ≃ Bool × Fin 3), G.IsSurgeryTube U
      fun x => Canon.solidTorusCover (e ∘ standardTubes (σ x)) := by
  obtain ⟨h1, h2, h3⟩ := spec_of_isYGraph he
  have ht := isSurgeryTube_standardClasper.mapOn (o' := o) (γ' := γ) h2 h1 h3
    (fun x _ => by rw [ModelWithCorners.interior_eq_univ]; trivial)
    (fun x hx => iff_of_false (disjoint_left.1 hγ (mem_image_of_mem e hx)) (notMem_empty x))
    image_flatYDomain_subset
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := h
  obtain ⟨σ, hσ⟩ := exists_isSurgeryTube_of_carries_id (G' := G)
    ⟨⟨a, fun i => (ha i).trans (image_id _).symm⟩, ⟨b, fun i => (hb i).trans (image_id _).symm⟩,
      ⟨c, fun i => (hc i).trans (image_id _).symm⟩, ⟨d, fun i => (hd i).trans (image_id _).symm⟩⟩ ht
  exact ⟨_, σ.trans (Equiv.prodComm _ _), hσ⟩

/-- Standard tubes in the handlebody stay standard when they are cut down to the open solid tori in
them. -/
theorem isStandardYGraphTubes_openTube {θ : Bool × Fin 3 → Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hθ : Canon.IsStandardYGraphTubes θ) :
    Canon.IsStandardYGraphTubes fun c => openTube (Canon.solidTorusCover (θ c)) := by
  have hval : ∀ c p, openTube (Canon.solidTorusCover (θ c)) p =
      θ c (p.1, OpenPartialHomeomorph.univUnitBall p.2) := fun c p => by
    rw [openTube, Canon.solidTorusCover, Circle.exp_arg]
  have hsub : ∀ c, range (openTube (Canon.solidTorusCover (θ c))) ⊆ range (θ c) := by
    rintro c _ ⟨p, rfl⟩
    exact ⟨_, (hval c p).symm⟩
  have hlink : Canon.IsFramedLinkTubes (Manifold.Orientation.euclidean 3).toOther θ := by
    refine ⟨fun c => ?_, hθ.2, inferInstance⟩
    rw [Manifold.Orientation.toOther_euclidean, Canon.coreCircle, (hθ.1 c).1.1.range_core]
    exact (hθ.1 c).1.1
  have hopen := isFramedLinkTubes_openTube (isFramedTubes_solidTorusCover hlink)
  rw [Manifold.Orientation.toOther_euclidean] at hopen
  refine ⟨fun c => ⟨?_, (hsub c).trans (hθ.1 c).2⟩, fun c d hcd =>
    (hθ.2 hcd).mono (hsub c) (hsub d)⟩
  obtain ⟨hτ, hl⟩ := (hθ.1 c).1
  have h := hopen.tube c
  have hcore : Canon.coreCircle (openTube (Canon.solidTorusCover (θ c))) =
      Canon.yGraphComponent c := by
    simp only [Canon.coreCircle, hval, OpenPartialHomeomorph.univUnitBall_apply_zero,
      hτ.range_core]
  rw [hcore] at h
  -- the longitudes are homotopic along the positive radii
  refine ⟨h, hl.of_homotopic ⟨{
    toFun := fun q => ⟨θ c (q.2, ((1 - q.1 + q.1 * (√2)⁻¹ : ℝ) : ℂ)), hτ.notMem ?_⟩
    continuous_toFun := (hτ.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _
    map_zero_left := fun z => Subtype.ext (by simp [Canon.IsOrientedTube.longitude])
    map_one_left := fun z => Subtype.ext ?_ }⟩⟩
  · refine Complex.ofReal_ne_zero.2 (ne_of_gt ?_)
    rcases q.1.2.1.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 q.1.2.2) (by positivity)
  · simp [Canon.IsOrientedTube.longitude, hval, OpenPartialHomeomorph.univUnitBall_apply,
      one_add_one_eq_two]

/-- **Surgery on a Y-graph agrees.**  Let `e` be a Y-graph in the sense of `Canon.IsYGraph` in an
oriented 3-manifold `M` and `G` the graph clasper to which it carries the standard Y-clasper.  An
oriented 3-manifold is a result of surgery on `G` if and only if it is a result of surgery on a
surgery link of `e`, in the sense of `Canon.IsYGraphSurgeryLink`. -/
theorem isSurgeryResult_iff {M N : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
    {e : EuclideanSpace ℝ (Fin 3) → M} (he : Canon.IsYGraph o.toOther e) {γ : Set M}
    (hγ : Disjoint (e '' Canon.yGraphDomain) γ) {G : GraphClasper o γ}
    (h : Carries e standardClasper G) :
    G.IsSurgeryResult oN ↔ ∃ τ, Canon.IsYGraphSurgeryLink o.toOther (fun _ : Unit => e) τ ∧
      Canon.IsFramedSurgery o.toOther oN.toOther τ := by
  obtain ⟨U, σ, hU⟩ := exists_isSurgeryTube he hγ h
  have hθ := isStandardYGraphTubes_standardTubes
  have hfam : Canon.IsYGraphFamily o.toOther fun _ : Unit => e :=
    ⟨fun _ => he, fun _ _ h => absurd rfl h⟩
  let ρ : Fin G.numEdges × Bool ≃ Unit × Bool × Fin 3 := σ.trans (Equiv.punitProd _).symm
  constructor
  · intro hG
    -- the surgery along the solid tori of the clasper, cut down to open solid tori
    obtain ⟨κ, -, hκ, c, f, L, T, hT, hD⟩ := hG.exists_isTubeSurgery hU
    obtain ⟨F, ν, hF⟩ := exists_isFramedSurgery_of_isOrientedDehnSurgery hD
    have hS := (exists_isFramedSurgery_iff.1 ⟨F, _, hF.reindex (ρ.symm.trans f.symm)⟩).2
    have hτ : ∀ x, openTube (T ((ρ.symm.trans f.symm) x)) =
        e ∘ openTube (Canon.solidTorusCover (standardTubes x.2)) := fun x => funext fun p => by
      have h1 : σ (ρ.symm x) = x.2 := by simp [ρ]
      simp only [openTube, Equiv.trans_apply, hT, Equiv.apply_symm_apply, comp_apply]
      rw [hκ _ _ _ (mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source
        (mem_univ p.2))).le, h1]
      rfl
    simp only [hτ] at hS
    exact ⟨_, ⟨hfam, _, isStandardYGraphTubes_openTube hθ, fun _ _ => rfl⟩, hS⟩
  · rintro ⟨τ', ⟨-, θ', hθ', hτ'⟩, hS⟩
    obtain rfl : τ' = fun x : Unit × Bool × Fin 3 => e ∘ θ' x.2 := funext fun x => hτ' _ _
    have hS' := hfam.isFramedSurgery_standardTubes hθ' hθ hS
    obtain ⟨-, f, ν, hF⟩ := isFramedSurgery_iff.1 hS'
    have := hF.t2Space
    exact ⟨U, _, hU, (isTubeSurgery_of_isFramedSurgery hS').reindex ρ⟩

end Published.Links.YGraph
