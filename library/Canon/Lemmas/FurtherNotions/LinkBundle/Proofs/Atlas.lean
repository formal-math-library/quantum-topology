import Canon.Lemmas.FurtherNotions.LinkBundle.Proofs.Moves

/-!
# Bundles of closed manifolds with singularities

A bundle over the labels with closed manifolds with singularities as fibres is a family of fibres
with placements near every label, whose images are bundles of links and which are smooth along each
other.  An embedding of the bundle in `ℝ^∞`, over the labels or over any parameters, is a placement
smooth along these.

## Main definitions

* `FurtherNotions.LinkBundle.BundleAtlas E`: the bundles on the family `E`.
* `FurtherNotions.LinkBundle.BundleAtlas.IsEmbedding A π e`: the embeddings over a space of parameters.

## Main results

* `FurtherNotions.LinkBundle.BundleAtlas.IsEmbedding.isBundleAt`: an embedded bundle is one of links.
* `FurtherNotions.LinkBundle.BundleAtlas.IsEmbedding.isDatumShape`: over a datum it gives a datum.
-/

open CobordismSingularities CobordismSingularities.StrataSmoothing Filter HigherBord Set

open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.LinkBundle

open FibreFamily

variable {n k : ℕ} {X : StructuredShape n (k + 1)} {E : FibreFamily X}

/-- The vectors of a fibre that is a closed manifold of the shorter shape use the coordinates of the
strata and lie on the walls over the deeper strata. -/
theorem FibreFamily.fitsAt_of_isBundleAt {e : E.Placement (topBundle X).Base}
    {x : (topBundle X).Base} (h : IsBundleAt (place e) x) : FitsAt id e x := by
  obtain ⟨α, rfl⟩ := Extend.exists_frame (topBundle X) x
  have hl := h.isLinkFibre α rfl
  have ht := isSlabTime_slabTime_add (n := n) (Fin.last k) (δ := 0) (by simp) (by simp)
  rw [add_zero] at ht
  let s : ExtSimplex 0 := ExtSimplex.vertex 0
  refine ⟨?_, ?_⟩
  · rintro j v ⟨⟨⟨v, ⟨b, ⟨x, w⟩⟩⟩, y⟩, hz, rfl, rfl⟩ c hc
    refine hl.2.1 j 0 (((((e j α.proj v).1, (slabTime (Fin.last k), s)), ((e j α.proj v).2,
      linkDirection n k b (α.basis.repr w))), y)) ⟨ht.1 s, ht.2, b, α.basis.repr w, rfl, ?_⟩ c hc
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact mem_link_place.2 ⟨v, hz, rfl⟩
  · rintro i j ⟨⟨⟨x, v⟩, c⟩, v'⟩ hw rfl
    have h1 := coords_of_mem_wall (hl.2.2.1 i j 0) (w := (((((e i.succ α.proj v).1,
      (slabTime (Fin.last k), s)), ((e i.succ α.proj v).2, 0)), c), _)) ⟨ht.1 s,
        fun d hd => ⟨ht.2 d hd, rfl⟩, mem_linkWall_place.2 ⟨v, v', hw, rfl, rfl⟩⟩
    exact ⟨h1.2.1, h1.2.2.1⟩

/-- A bundle of closed manifolds with singularities over the labels, on a family of fibres: near
every label `x` a placement `chart x` whose images form a bundle of links, any two of these smooth
along each other. -/
structure BundleAtlas (E : FibreFamily X) where
  /-- The domains of the placements. -/
  dom : (topBundle X).Base → Set (topBundle X).Base
  /-- The domains are open. -/
  isOpen_dom : ∀ x, IsOpen (dom x)
  /-- Every label lies in its domain. -/
  mem_dom : ∀ x, x ∈ dom x
  /-- The placements. -/
  chart : (topBundle X).Base → E.Placement (topBundle X).Base
  /-- The images form bundles of links. -/
  isBundleAt : ∀ x, ∀ y ∈ dom x, IsBundleAt (place (chart x)) y
  /-- The placements are smooth along each other. -/
  isSmoothAlong : ∀ x x', ∀ y ∈ dom x ∩ dom x', IsSmoothAlong id (chart x) (chart x') y

namespace BundleAtlas

variable (A : BundleAtlas E) {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]

/-- Near the parameter `p` the placements `e`, over parameters with labels `π`, embed the bundle in
`ℝ^∞`: they are smooth along the placements of the bundle, and conversely, and they keep the
coordinates of the strata. -/
structure IsEmbeddingAt (π : P → (topBundle X).Base) (e : E.Placement P) (p : P) : Prop where
  /-- The coordinates of the strata are kept. -/
  fitsAt : FitsAt π e p
  /-- The embedding is smooth along the placements of the bundle. -/
  of_chart : IsSmoothAlong π (fun j q => A.chart (π p) j (π q)) e p
  /-- The placements of the bundle are smooth along the embedding. -/
  to_chart : IsSmoothAlong π e (fun j q => A.chart (π p) j (π q)) p

/-- The placements `e` over parameters with labels `π` embed the bundle in `ℝ^∞`. -/
def IsEmbedding (π : P → (topBundle X).Base) (e : E.Placement P) : Prop :=
  ∀ p, A.IsEmbeddingAt π e p

variable {A} {π : P → (topBundle X).Base} {e e' : E.Placement P}

/-- Embeddings pull back along continuous maps of parameters. -/
theorem IsEmbeddingAt.comp_param {g : Q → P} (hg : Continuous g) {q : Q}
    (h : A.IsEmbeddingAt π e (g q)) : A.IsEmbeddingAt (π ∘ g) (fun j q => e j (g q)) q :=
  ⟨⟨h.fitsAt.coord, h.fitsAt.wall⟩, h.of_chart.comp_param hg, h.to_chart.comp_param hg⟩

/-- Being an embedding near a parameter depends on the placements near it. -/
theorem IsEmbeddingAt.congr {p : P} (h : A.IsEmbeddingAt π e p)
    (he : ∀ᶠ q in 𝓝 p, ∀ j, ∀ v ∈ E.vectors j (π q), e' j q v = e j q v) :
    A.IsEmbeddingAt π e' p := by
  refine ⟨⟨fun j v hv => ?_, fun i j w hw hx => ?_⟩, h.of_chart.congr ?_, h.to_chart.congr ?_⟩
  · rw [he.self_of_nhds j v hv]
    exact h.fitsAt.coord j v hv
  · obtain ⟨⟨⟨x, v⟩, c⟩, v'⟩ := w
    obtain rfl : x = π p := hx
    obtain ⟨hv, hv'⟩ := mem_vectors_of_linkWall hw
    dsimp only
    rw [he.self_of_nhds _ v hv, he.self_of_nhds _ v' hv']
    exact h.fitsAt.wall i j _ hw rfl
  · exact he.mono fun q hq j v hv => ⟨rfl, hq j v hv⟩
  · exact he.mono fun q hq j v hv => ⟨hq j v hv, rfl⟩

namespace IsEmbedding

variable {e : E.Placement (topBundle X).Base}

/-- **An embedded bundle** is a bundle of links. -/
theorem isBundleAt (h : A.IsEmbedding id e) (x : (topBundle X).Base) : IsBundleAt (place e) x :=
  isBundleAt_of_isSmoothAlong (h x).of_chart (h x).to_chart
    (eventually_of_mem ((A.isOpen_dom x).mem_nhds (A.mem_dom x)) fun y hy => A.isBundleAt x y hy)
    (Eventually.of_forall fun y => (h y).fitsAt)

/-- **An embedded bundle over a datum** gives the datum that extends it by the bundle. -/
theorem isDatumShape (h : A.IsEmbedding id e) (hk : k + 1 ≤ n)
    (hX : (X.truncate k (Nat.le_succ k)).IsDatumShape) : (place e).IsDatumShape := by
  have ht : ((place e).truncate k (Nat.le_succ k)).IsDatumShape := by
    rw [truncate_withTop]
    exact hX
  obtain ⟨h1, h2⟩ := (forall_isBundleAt_iff (X := place e)).1 h.isBundleAt
  refine ⟨hk, fun i => ?_, fun i => ?_⟩
  · refine Fin.lastCases h1 (fun i α => ?_) i
    exact ht.2.1 i α
  · refine Fin.lastCases h2 (fun i => ?_) i
    exact ht.2.2 i

end IsEmbedding

end BundleAtlas

end FurtherNotions.LinkBundle
