import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Surface.EdgeGluingPuncture
import Canon.Other.Proofs.Skein.Stated.Tangle
import Canon.Skein.Stated.MarkedSurface

/-!
# The open surface of a surface with marked arcs

A surface whose boundary carries disjoint marked arcs gives a surface with open boundary: the
closure of the unmarked part of the boundary is taken away. The boundary edges of the open surface,
the connected components of its boundary, are the marked arcs.

## Main definitions and results

* `Published.Links.MarkedArcs.openSurface`: the open surface.
* `Published.Links.MarkedArcs.edge_mem_openSurface`: it contains the inner points of the marked
  arcs.
* `Published.Links.MarkedArcs.sameBoundaryEdge_iff`: two points of its boundary lie on the same
  boundary edge if and only if they lie on the same marked arc.
-/

open Set unitInterval TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published.Links.MarkedArcs

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  (S : ArcMarkedSurface (𝓡∂ 2) F)

/-- The open surface of a surface with marked arcs: the surface without the closure of the part of
its boundary that is not marked. -/
def openSurface : Opens F :=
  ⟨(closure ((𝓡∂ 2).boundary F \ ⋃ a, range (S.edge a)))ᶜ, isClosed_closure.isOpen_compl⟩

variable {S}

theorem mem_openSurface_of_isInteriorPoint [IsManifold (𝓡∂ 2) ∞ F] {x : F}
    (hx : (𝓡∂ 2).IsInteriorPoint x) : x ∈ openSurface S := fun h => by
  have hc : IsClosed ((𝓡∂ 2).boundary F) := (𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
    (hc.closure_subset_iff.2 sdiff_subset h)

/-- A boundary point of the open surface lies on a marked arc. -/
theorem exists_mem_edge {x : F} (hx : x ∈ openSurface S) (hb : (𝓡∂ 2).IsBoundaryPoint x) :
    ∃ a, x ∈ range (S.edge a) := by
  by_contra h
  exact hx (subset_closure ⟨hb, by simpa using h⟩)

/-- A point lies on at most one marked arc. -/
theorem edge_unique {x : F} {a b : S.Edge} (ha : x ∈ range (S.edge a))
    (hb : x ∈ range (S.edge b)) : a = b := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨t, h⟩ := hb
  exact congrArg Prod.fst (S.injective (a₁ := (a, s)) (a₂ := (b, t)) h.symm)

/-- The inner points of a marked arc have neighbourhoods in which the boundary is marked. -/
theorem edge_mem_openSurface (a : S.Edge) {t : I} (h0 : 0 < t) (h1 : t < 1) :
    S.edge a t ∈ openSurface S := by
  set x := S.edge a t
  set e := chartAt (EuclideanHalfSpace 2) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hbd : ∀ y ∈ e.source, (𝓡∂ 2).IsBoundaryPoint y ↔ (e y).1 0 = 0 := fun y hy =>
    Brouwer.isBoundaryPoint_halfSpace_iff e hy
  -- the second coordinate along the arc
  let c : ℝ → F := fun s => S.edge a (projIcc 0 1 zero_le_one s)
  have hc : Continuous c := (S.edge a).continuous.comp continuous_projIcc
  have hct : c t = x := by simp [c, x]
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, Icc ((t : ℝ) - δ) (t + δ) ⊆ Ioo 0 1 ∩ c ⁻¹' e.source := by
    have hn : Ioo (0 : ℝ) 1 ∩ c ⁻¹' e.source ∈ 𝓝 (t : ℝ) :=
      Filter.inter_mem (Ioo_mem_nhds h0 h1)
        ((e.open_source.preimage hc).mem_nhds (by simpa [hct] using hxe))
    obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hn
    exact ⟨δ, hδ, by rwa [← Real.closedBall_eq_Icc]⟩
  set J := Icc ((t : ℝ) - δ) (t + δ)
  have hJ : ∀ s ∈ J, c s ∈ e.source := fun s hs => (hδs hs).2
  have hz : ∀ s ∈ J, (e (c s)).1 0 = 0 := fun s hs => (hbd _ (hJ s hs)).1 (S.edge_mem a _)
  let g : ℝ → ℝ := fun s => (e (c s)).1 1
  have hg : ContinuousOn g J :=
    (((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val).comp_continuousOn e.continuousOn).comp hc.continuousOn hJ
  have hext : ∀ y ∈ e.source, ∀ s ∈ J, (𝓡∂ 2).IsBoundaryPoint y → (e y).1 1 = g s → y = c s :=
    fun y hy s hs hb h => e.injOn hy (hJ s hs) (Subtype.ext (by
      ext i
      fin_cases i
      exacts [((hbd y hy).1 hb).trans (hz s hs).symm, h]))
  have hgi : InjOn g J := fun s hs s' hs' h => by
    have h' := hext (c s) (hJ s hs) s' hs' (S.edge_mem a _) h
    have h'' := congrArg Prod.snd (S.injective (a₁ := (a, projIcc 0 1 zero_le_one s))
      (a₂ := (a, projIcc 0 1 zero_le_one s')) h')
    have h3 : ∀ s ∈ J, ((projIcc 0 1 zero_le_one s : I) : ℝ) = s := fun s hs => by
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self (hδs hs).1)]
    rw [← h3 s hs, ← h3 s' hs']
    exact congrArg Subtype.val h''
  have htJ : (t : ℝ) ∈ J := ⟨by linarith, by linarith⟩
  have hle : (t : ℝ) - δ ≤ t + δ := by linarith
  have hlJ : (t : ℝ) - δ ∈ J := left_mem_Icc.2 hle
  have hrJ : (t : ℝ) + δ ∈ J := right_mem_Icc.2 hle
  -- the values along the arc fill a neighbourhood
  obtain ⟨p, q, hp, hq, hpq⟩ : ∃ p q : ℝ, p < g t ∧ g t < q ∧ Icc p q ⊆ g '' J := by
    rcases hg.strictMonoOn_of_injOn_Icc' hle hgi with h | h
    · exact ⟨g (t - δ), g (t + δ), h hlJ htJ (by linarith), h htJ hrJ (by linarith),
        intermediate_value_Icc hle hg⟩
    · exact ⟨g (t + δ), g (t - δ), h htJ hrJ (by linarith), h hlJ htJ (by linarith),
        intermediate_value_Icc' hle hg⟩
  have hN : {y ∈ e.source | (e y).1 1 ∈ Ioo p q} ∈ 𝓝 x := by
    have hcon : ContinuousOn (fun y => (e y).1 1) e.source :=
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
        continuous_subtype_val).comp_continuousOn e.continuousOn
    refine (hcon.isOpen_inter_preimage e.open_source isOpen_Ioo).mem_nhds ⟨hxe, ?_⟩
    show (e x).1 1 ∈ Ioo p q
    rw [← hct]
    exact ⟨hp, hq⟩
  intro hcl
  obtain ⟨y, ⟨hy, hy1⟩, hyb, hyn⟩ := mem_closure_iff_nhds.1 hcl _ hN
  obtain ⟨s, hs, hsy⟩ := hpq (Ioo_subset_Icc_self hy1)
  exact hyn (mem_iUnion.2 ⟨a, _, (hext y hy s hs hyb hsy.symm).symm⟩)

/-- The part of the open surface on a marked arc is connected. -/
theorem isPreconnected_edge (a : S.Edge) :
    IsPreconnected ((↑) ⁻¹' range (S.edge a) : Set (openSurface S)) := by
  have e : (Subtype.val '' (Subtype.val ⁻¹' range (S.edge a) : Set (openSurface S)) : Set F) =
      S.edge a '' (S.edge a ⁻¹' openSurface S) := by
    rw [image_preimage_eq_range_inter, image_preimage_eq_inter_range, Subtype.range_coe]
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ((congrArg IsPreconnected e).mpr ?_)
  refine IsPreconnected.image ?_ _ (S.edge a).continuous.continuousOn
  exact isPreconnected_Ioo.subset_closure (s := Ioo (0 : I) 1)
    (fun t ht => edge_mem_openSurface a ht.1 ht.2) fun t _ => by
      rw [closure_Ioo (zero_ne_one (α := I))]
      exact ⟨t.2.1, t.2.2⟩

/-- **The boundary edges of the open surface are the marked arcs**: two boundary points lie in one
connected component of the boundary if and only if they lie on one marked arc. -/
theorem sameBoundaryEdge_iff {x y : openSurface S} (hx : (𝓡∂ 2).IsBoundaryPoint (x : F)) :
    Canon.Skein.SameBoundaryEdge x y ↔
      ∃ a, (x : F) ∈ range (S.edge a) ∧ (y : F) ∈ range (S.edge a) := by
  have hb : ∀ z : openSurface S, z ∈ (𝓡∂ 2).boundary (openSurface S) ↔
      (𝓡∂ 2).IsBoundaryPoint (z : F) :=
    Manifold.mem_boundary_opens_iff (openSurface S)
  have := S.t2Space
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_mem_edge x.2 hx
    refine ⟨a, ha, ?_⟩
    have hc : ∀ b, IsClosed ((↑) ⁻¹' range (S.edge b) : Set (openSurface S)) := fun b =>
      (isCompact_range (S.edge b).continuous).isClosed.preimage continuous_subtype_val
    have hsub := isPreconnected_closed_iff.1
      (isPreconnected_connectedComponentIn (x := x) (F := (𝓡∂ 2).boundary (openSurface S)))
    by_contra hy
    obtain ⟨z, -, hz, hz'⟩ := hsub _ (⋃ b ∈ {b | b ≠ a}, (↑) ⁻¹' range (S.edge b)) (hc a)
      ((toFinite _).isClosed_biUnion fun b _ => hc b) (fun z hz => by
        obtain ⟨b, hz'⟩ := exists_mem_edge z.2 ((hb z).1 (connectedComponentIn_subset _ _ hz))
        by_cases h : b = a
        · exact .inl (h ▸ hz')
        · exact .inr (mem_biUnion h hz')) ⟨x, mem_connectedComponentIn ((hb x).2 hx), ha⟩
      ⟨y, h, by
        obtain ⟨b, hy'⟩ := exists_mem_edge y.2 ((hb y).1 (connectedComponentIn_subset _ _ h))
        exact mem_biUnion (fun e => hy (e ▸ hy')) hy'⟩
    obtain ⟨b, hba, hzb⟩ := mem_iUnion₂.1 hz'
    exact hba (edge_unique hzb hz)
  · rintro ⟨a, ha, ha'⟩
    refine (isPreconnected_edge a).subset_connectedComponentIn ha (fun z hz => (hb z).2 ?_) ha'
    obtain ⟨t, ht⟩ := hz
    exact ht ▸ S.edge_mem a t

end Published.Links.MarkedArcs
