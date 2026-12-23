/-
The links of the vertices of a triangulated simple polyhedron and the official simple links.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.GraphImage
import Canon.Lemmas.Links2.Proofs.SpineComplex.LinkArcs
import Canon.Lemmas.Links2.SimpleLink.Drawing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Spine links and simple links

The proofs describe the links of a triangulated simple polyhedron as finite graphs: a family of
two-element sets is a `Canon.GluingSpines.IsSpineLink` when it is a subdivided circle, theta graph
or tetrahedral graph, as its number of branch vertices is `0`, `2` or `4`.  The official simple
links are the spaces homeomorphic to a circle, to a circle with a diameter or to the edges of a
tetrahedron.  The two agree: a finite graph is a spine link exactly when its space is a simple
link, and the three cases correspond.

The graph may have vertices of any type, and be placed in any normed space so that its edges are
edges of a simplicial complex; the map of the vertices is then injective, and different edges meet
in a common end at most.

## Main results

* `Published2.Links.SimpleLink.isSpineLink_iff`: the three cases.
* `Published2.Links.SimpleLink.exists_isSpineLink_iff`: the two notions agree.
-/

noncomputable section

open Set Topology Geometry
open Canon.GluingSpines Published2.SimpleLink Published2.Links.SpineComplex

namespace Published2.Links.SimpleLink

section Edges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {Γ : Finset (Finset E)} (hΓ : ∀ e ∈ Γ, e ∈ K.faces ∧ e.card = 2)
include hΓ

/-- Edges of a complex are a drawing of the graph with these edges. -/
theorem exists_edgeDrawing :
    ∃ (ends : Γ → E × E) (γ : Γ → ℝ → E), IsDrawing ends id γ ∧
      (∀ (e : Γ) x, x ∈ e.1 ↔ (ends e).1 = x ∨ (ends e).2 = x) ∧
        edgeSpace Γ = ⋃ e, γ e '' Icc (-1) 1 := by
  choose a b hab he using fun e : Γ => Finset.card_eq_two.1 (hΓ e.1 e.2).2
  have hseg : ∀ e : Γ, segment ℝ (a e) (b e) = convexHull ℝ (e.1 : Set E) := fun e => by
    rw [he e, Finset.coe_pair, convexHull_pair]
  obtain ⟨γ, hγ, hγA, -⟩ := exists_drawing_of_cells (ends := fun e : Γ => (a e, b e))
    (p := (id : E → E)) Function.injective_id hab (fun e => isPLCell_segment (hab e))
    fun e f hef x hx => by
      have h1 := (exists_vertex_of_mem (hΓ e.1 e.2).1 (hΓ f.1 f.2).1 (hΓ e.1 e.2).2 (hΓ f.1 f.2).2
        (fun h => hef (Subtype.ext h)) (hseg e ▸ hx.1) (hseg f ▸ hx.2)).1
      rw [he e] at h1
      simpa using h1
  refine ⟨_, γ, hγ, fun e x => ?_, ?_⟩
  · rw [he e, Finset.mem_insert, Finset.mem_singleton, eq_comm, @eq_comm _ x]
  simp only [hγA]
  show edgeSpace Γ = ⋃ e : Γ, segment ℝ (a e) (b e)
  simp only [hseg]
  exact biUnion_eq_iUnion _ _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] hΓ in
/-- The number of edges of a graph at a point is the number of arcs of its drawing there. -/
theorem card_arcsAt_edges {ends : Γ → E × E}
    (hx : ∀ (e : Γ) x, x ∈ e.1 ↔ (ends e).1 = x ∨ (ends e).2 = x) (x : E) :
    Nat.card (ArcsAt ends x) = (Γ.filter (x ∈ ·)).card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun := fun i => ⟨i.1.1, Finset.mem_filter.2 ⟨i.1.2, (hx i.1 x).2 i.2⟩⟩
      invFun := fun e =>
        ⟨⟨e.1, (Finset.mem_filter.1 e.2).1⟩, (hx _ x).1 (Finset.mem_filter.1 e.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] hΓ in
/-- The ends of an edge belong to it. -/
theorem end_mem [TopologicalSpace E] {ends : Γ → E × E} {δ : Γ → ℝ → E} (hδ : IsDrawing ends id δ)
    (hx : ∀ (e : Γ) x, x ∈ e.1 ↔ (ends e).1 = x ∨ (ends e).2 = x) (e : Γ) {u : ℝ}
    (hu : u = -1 ∨ u = 1) : δ e u ∈ e.1 := by
  rcases hu with rfl | rfl
  exacts [(hx e _).2 (Or.inl (hδ.start e).symm), (hx e _).2 (Or.inr (hδ.stop e).symm)]

/-- A graph of edges of a complex that covers a drawing of a graph in which every vertex has three
arcs and every pair of vertices is joined is a subdivision of this graph. -/
theorem isSpineLink_of_drawing {V I : Type*} [Finite V] [Finite I] [Nonempty I]
    {ends : I → V × V} {p : V → E} {γ : I → ℝ → E} (h : IsDrawing ends p γ)
    (hS : edgeSpace Γ = ⋃ i, γ i '' Icc (-1) 1) (hdeg : ∀ a, Nat.card (ArcsAt ends a) = 3)
    (hpair : ∀ a b, a ≠ b → ∃ i, ends i = (a, b) ∨ ends i = (b, a)) {n : ℕ}
    (hcount : n = 0 ∨ n = 2 ∨ n = 4) (hn : Nat.card V = n) : IsSpineLink Γ n := by
  obtain ⟨ends', δ, hδ, hx, hSδ⟩ := exists_edgeDrawing hΓ
  have hS' := hSδ.symm.trans hS
  have hends : ∀ a, Nonempty (ArcsAt ends a) := fun a =>
    (Nat.card_pos_iff.1 (by rw [hdeg a]; norm_num)).1
  have hends' : ∀ (e : Γ) x, x ∈ e.1 → Nonempty (ArcsAt ends' x) := fun e x hxe =>
    ⟨⟨e, (hx e x).1 hxe⟩⟩
  have hcard := card_arcsAt_edges hx
  have hxmem : ∀ (e : Γ) x, x ∈ e.1 → x ∈ δ e '' Icc (-1) 1 := fun e x hxe => by
    rcases (hx e x).1 hxe with rfl | rfl
    exacts [⟨-1, by simp, hδ.start e⟩, ⟨1, by simp, hδ.stop e⟩]
  -- a vertex of the drawing is a branch vertex of the graph
  have hvertex : ∀ (e : Γ), ∀ u ∈ Icc (-1 : ℝ) 1, ∀ a, δ e u = p a →
      (u = -1 ∨ u = 1) ∧ δ e u ∈ e.1 ∧ (Γ.filter (δ e u ∈ ·)).card = 3 := fun e u hu a hea => by
    have h1 : u = -1 ∨ u = 1 := by
      by_contra hne
      rw [not_or] at hne
      have := card_arcsAt_eq_two h hδ hS'.symm (hends a)
        (w := u) ⟨lt_of_le_of_ne hu.1 (Ne.symm hne.1), lt_of_le_of_ne hu.2 hne.2⟩ hea.symm
      rw [hdeg] at this
      omega
    have h2 := end_mem hδ hx e h1
    refine ⟨h1, h2, ?_⟩
    rw [← hcard, card_arcsAt_eq hδ h hS' (hends' e _ h2) (hends a) hea, hdeg]
  -- every edge lies in an arc of the drawing
  have hclosed : ∀ k, IsClosed (γ k '' Icc (-1) 1) := fun k =>
    (isCompact_Icc.image_of_continuousOn (h.continuousOn k)).isClosed
  have hf : ∀ e : Γ, ∃ k, δ e '' Icc (-1) 1 ⊆ γ k '' Icc (-1) 1 := fun e => by
    obtain ⟨k, hk⟩ := exists_subset_of_isPreconnected hclosed (C := δ e '' Ioo (-1) 1)
      (isPreconnected_Ioo.image _ ((hδ.continuousOn e).mono Ioo_subset_Icc_self))
      ⟨_, mem_image_of_mem _ (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num)⟩
      (fun z hz => hS'.subset (mem_iUnion.2 ⟨e, image_mono Ioo_subset_Icc_self hz⟩)) (by
        rintro k l _ ⟨u, hu, rfl⟩ ⟨v, hv, hkv⟩ ⟨w, hw, hlw⟩
        by_contra hkl
        obtain ⟨a, ha⟩ := (eq_vertex_or_mem_Ioo h k hv).resolve_right fun hv' =>
          (h.meet k l hkl v hv w hw (hkv.trans hlw.symm)).elim hv'.1.ne' hv'.2.ne
        exact (hvertex e u (Ioo_subset_Icc_self hu) a (hkv.symm.trans ha)).1.elim hu.1.ne' hu.2.ne)
    exact ⟨k, image_Icc_subset hδ (hclosed k) hk⟩
  choose f hfsub using hf
  have hU : ∀ (e : Γ) k, ∀ w ∈ Ioo (-1 : ℝ) 1, γ k w ∈ δ e '' Icc (-1) 1 → f e = k :=
    fun e k w hw hz => by
    obtain ⟨v, hv, hev⟩ := hfsub e hz
    by_contra hne
    rcases h.meet k (f e) (Ne.symm hne) w (Ioo_subset_Icc_self hw) v hv hev.symm with h1 | h1
    exacts [hw.1.ne' h1, hw.2.ne h1]
  have hcover : ∀ k, ∀ w ∈ Ioo (-1 : ℝ) 1, ∃ e : Γ, γ k w ∈ δ e '' Icc (-1) 1 ∧ f e = k :=
    fun k w hw => by
    obtain ⟨e, hke⟩ := mem_iUnion.1
      (hS'.superset (mem_iUnion.2 ⟨k, w, Ioo_subset_Icc_self hw, rfl⟩))
    exact ⟨e, hke, hU e k w hw hke⟩
  -- the branch vertices are the vertices of the drawing
  have hg : ∀ x : {x // x ∈ branchVertices Γ}, ∃ a, p a = x.1 := fun x => by
    obtain ⟨hxV, hx2⟩ := Finset.mem_filter.1 x.2
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.1 hxV
    obtain ⟨k, v, hv, hkv⟩ := mem_iUnion.1
      (hS'.subset (mem_iUnion.2 ⟨⟨e, he⟩, hxmem ⟨e, he⟩ _ hxe⟩))
    rcases eq_vertex_or_mem_Ioo h k hv with ⟨a, ha⟩ | hv'
    · exact ⟨a, ha.symm.trans hkv⟩
    · exact absurd ((hcard x.1).symm.trans
        (card_arcsAt_eq_two hδ h hS' (hends' ⟨e, he⟩ _ hxe) hv' hkv.symm)) hx2
  choose g hg using hg
  have hgb : Function.Bijective g := by
    refine ⟨fun x y hxy => Subtype.ext (by rw [← hg, ← hg, hxy]), fun a => ?_⟩
    obtain ⟨i, v, hv, hiv⟩ : ∃ i, ∃ v ∈ Icc (-1 : ℝ) 1, γ i v = p a := by
      obtain ⟨i, rfl | rfl⟩ := hends a
      exacts [⟨i, -1, by simp, h.start i⟩, ⟨i, 1, by simp, h.stop i⟩]
    obtain ⟨e, u, hu, heu⟩ := mem_iUnion.1 (hS'.superset (mem_iUnion.2 ⟨i, v, hv, rfl⟩))
    obtain ⟨-, h1, h2⟩ := hvertex e u hu a (heu.trans hiv)
    exact ⟨⟨δ e u, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨e, e.2, h1⟩, by rw [h2]; norm_num⟩⟩,
      h.injective ((hg _).trans (heu.trans hiv))⟩
  have hthree : ∀ x ∈ branchVertices Γ, (Γ.filter (x ∈ ·)).card = 3 := fun x hxb => by
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hxb).1
    obtain ⟨u, hu, rfl⟩ := hxmem ⟨e, he⟩ x hxe
    exact (hvertex ⟨e, he⟩ u hu _ (hg ⟨_, hxb⟩).symm).2.2
  -- edges lie in the same arc of the drawing when they are chained
  have hmid : ∀ e : Γ, δ e 0 ∈ γ (f e) '' Ioo (-1) 1 := fun e => by
    obtain ⟨v, hv, hev⟩ := hfsub e ⟨0, by simp, rfl⟩
    refine ⟨v, (eq_vertex_or_mem_Ioo h (f e) hv).resolve_left fun ⟨a, ha⟩ => ?_, hev⟩
    have := (hvertex e 0 (by simp) a (hev.symm.trans ha)).1
    norm_num at this
  have hadj : ∀ e e' : Γ, ArcAdj Γ e.1 e'.1 → f e = f e' := fun e e' ⟨_, _, x, hxe, hxe', h2⟩ => by
    obtain ⟨u, hu, rfl⟩ := hxmem e x hxe
    obtain ⟨v, hv, hev⟩ := hfsub e ⟨u, hu, rfl⟩
    have hv' := (eq_vertex_or_mem_Ioo h (f e) hv).resolve_left fun ⟨a, ha⟩ => by
      have := (hvertex e u hu a (hev.symm.trans ha)).2.2
      omega
    exact (hU e' _ v hv' (hev ▸ hxmem e' _ hxe')).symm
  have hker : ∀ e e', f e = f e' ↔ Relation.ReflTransGen (ArcAdj Γ) e.1 e'.1 := fun e e' => by
    constructor
    · intro hee'
      refine Relation.ReflTransGen.lift (Subtype.val : Γ → Finset E) (fun _ _ => id) _ _
        (reflTransGen_of_isPreconnected (R := fun d d' : Γ => ArcAdj Γ d.1 d'.1) (fun d =>
          (isCompact_Icc.image_of_continuousOn (hδ.continuousOn d)).isClosed)
        (isPreconnected_Ioo.image _ ((h.continuousOn (f e)).mono Ioo_subset_Icc_self)) ?_ ?_
        ⟨_, hmid e, 0, by simp, rfl⟩ ⟨_, hee' ▸ hmid e', 0, by simp, rfl⟩)
      · exact (image_mono Ioo_subset_Icc_self).trans fun z hz => hS'.superset (mem_iUnion.2 ⟨_, hz⟩)
      · rintro d d' hne _ ⟨w, hw, rfl⟩ ⟨u, hu, hdu⟩ ⟨u', hu', hdu'⟩
        have h1 := end_mem hδ hx d (hδ.meet d d' hne u hu u' hu' (hdu.trans hdu'.symm))
        have h2 := end_mem hδ hx d' (hδ.meet d' d hne.symm u' hu' u hu (hdu'.trans hdu.symm))
        rw [hdu] at h1
        rw [hdu'] at h2
        refine ⟨d.2, d'.2, _, h1, h2, ?_⟩
        rw [← hcard, card_arcsAt_eq_two hδ h hS' (hends' d _ h1) hw rfl]
    · suffices ∀ z, Relation.ReflTransGen (ArcAdj Γ) e.1 z → ∃ hz : z ∈ Γ, f e = f ⟨z, hz⟩ from
        fun he => (this _ he).2
      intro z hz
      induction hz with
      | refl => exact ⟨e.2, rfl⟩
      | tail _ hbc ih =>
        obtain ⟨hb, hb'⟩ := ih
        exact ⟨hbc.2.1, hb'.trans (hadj ⟨_, hb⟩ ⟨_, hbc.2.1⟩ hbc)⟩
  have hinc : ∀ (x : {x // x ∈ branchVertices Γ}) k,
      ((ends k).1 = g x ∨ (ends k).2 = g x) ↔ ∃ e : Γ, x.1 ∈ e.1 ∧ f e = k := fun x k => by
    constructor
    · intro hk
      have hxk : p (g x) ∈ γ k '' Icc (-1) 1 := by
        rcases hk with hk | hk <;> rw [← hk]
        exacts [⟨-1, by simp, h.start k⟩, ⟨1, by simp, h.stop k⟩]
      have hsub : γ k '' Icc (-1) 1 ⊆ ⋃ e ∈ {e : Γ | f e = k}, δ e '' Icc (-1) 1 := by
        refine image_Icc_subset h ((toFinite _).isClosed_biUnion fun d _ =>
          (isCompact_Icc.image_of_continuousOn (hδ.continuousOn d)).isClosed) ?_
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨e, he, hek⟩ := hcover k w hw
        exact mem_biUnion (show e ∈ {e : Γ | f e = k} from hek) he
      obtain ⟨e, hek, u, hu, heu⟩ := mem_iUnion₂.1 (hsub hxk)
      exact ⟨e, hg x ▸ heu ▸ (hvertex e u hu _ heu).2.1, hek⟩
    · rintro ⟨e, hxe, rfl⟩
      obtain ⟨v, hv, hev⟩ := hfsub e (hxmem e _ hxe)
      exact (vertex_eq h (hends _) hv (hev.trans (hg x).symm)).imp And.right And.right
  refine isSpineLink_of_correspondence (I' := fun a k => (ends k).1 = a ∨ (ends k).2 = a)
    (fun e he => (hΓ e he).2) hthree (Equiv.ofBijective g hgb) f (fun k => ?_) hker hinc
    (fun k k' => ?_) (fun _ k => ?_) (fun a b hab => ?_) hcount hn
  · obtain ⟨e, -, he⟩ := hcover k 0 (by norm_num)
    exact ⟨e, he⟩
  · rcases eq_or_ne (ends k).1 (ends k').1 with hkk | hkk
    · exact Or.inr ⟨_, _, k, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl hkk.symm⟩
    · obtain ⟨m, hm | hm⟩ := hpair _ _ hkk
      · exact Or.inr ⟨_, _, m, Or.inl rfl, Or.inl (by rw [hm]), Or.inr (by rw [hm]), Or.inl rfl⟩
      · exact Or.inr ⟨_, _, m, Or.inl rfl, Or.inr (by rw [hm]), Or.inl (by rw [hm]), Or.inl rfl⟩
  · refine ⟨(ends k).1, (ends k).2, ends_ne h k, fun l => ?_⟩
    rw [eq_comm, @eq_comm _ _ l]
  · obtain ⟨k, hk | hk⟩ := hpair a b hab
    · exact ⟨k, fun l => by rw [hk, eq_comm, @eq_comm _ _ l]⟩
    · exact ⟨k, fun l => by rw [hk, eq_comm, @eq_comm _ _ l, or_comm]⟩

/-- A connected graph of edges of a complex that covers a drawing of a graph in which every vertex
has two arcs is a subdivided circle. -/
theorem isSpineLink_zero_of_drawing {V I : Type*} [Finite I] {ends : I → V × V} {p : V → E}
    {γ : I → ℝ → E} (h : IsDrawing ends p γ) (hS : edgeSpace Γ = ⋃ i, γ i '' Icc (-1) 1)
    (hdeg : ∀ a, Nat.card (ArcsAt ends a) = 2) (hconn : IsConnected (edgeSpace Γ)) :
    IsSpineLink Γ 0 := by
  obtain ⟨ends', δ, hδ, hx, hSδ⟩ := exists_edgeDrawing hΓ
  have hS' := hSδ.symm.trans hS
  have hends : ∀ a, Nonempty (ArcsAt ends a) := fun a =>
    (Nat.card_pos_iff.1 (by rw [hdeg a]; norm_num)).1
  have htwo : ∀ x ∈ Γ.biUnion id, (Γ.filter (x ∈ ·)).card = 2 := fun x hxΓ => by
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.1 hxΓ
    have hxe' := (hx ⟨e, he⟩ x).1 hxe
    have hne : Nonempty (ArcsAt ends' x) := ⟨⟨_, hxe'⟩⟩
    have hxS : x ∈ ⋃ e, δ e '' Icc (-1) 1 := by
      rcases hxe' with rfl | rfl
      exacts [mem_iUnion.2 ⟨_, -1, by simp, hδ.start _⟩, mem_iUnion.2 ⟨_, 1, by simp, hδ.stop _⟩]
    obtain ⟨k, v, hv, hkv⟩ := mem_iUnion.1 (hS'.subset hxS)
    rw [← card_arcsAt_edges hx]
    rcases eq_vertex_or_mem_Ioo h k hv with ⟨a, ha⟩ | hv'
    · rw [card_arcsAt_eq hδ h hS' hne (hends a) (hkv.symm.trans ha), hdeg]
    · exact card_arcsAt_eq_two hδ h hS' hne hv' hkv.symm
  have hbranch : branchVertices Γ = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x hx => not_not.2 (htwo x hx)
  refine ⟨fun e he => (hΓ e he).2, ?_, fun e he f hf => ?_, Or.inl rfl, by rw [hbranch]; rfl,
    by simp [hbranch], fun h0 => absurd rfl h0, by simp [hbranch]⟩
  · obtain ⟨z, hz⟩ := hconn.nonempty
    obtain ⟨e, he, -⟩ := mem_iUnion₂.1 hz
    exact ⟨e, he⟩
  · have hmem : ∀ e : Γ, (edgeSpace Γ ∩ δ e '' Icc (-1) 1).Nonempty := fun e =>
      ⟨δ e 0, hSδ ▸ mem_iUnion.2 ⟨e, 0, by simp, rfl⟩, 0, by simp, rfl⟩
    refine Relation.ReflTransGen.lift
      (r := fun d d' : Γ => d.1 ∈ Γ ∧ d'.1 ∈ Γ ∧ (d.1 ∩ d'.1).Nonempty)
      Subtype.val (fun _ _ => id) ⟨e, he⟩ ⟨f, hf⟩ (reflTransGen_of_isPreconnected (fun d =>
        (isCompact_Icc.image_of_continuousOn (hδ.continuousOn d)).isClosed) hconn.isPreconnected
        hSδ.subset ?_ (hmem _) (hmem _))
    rintro d d' hne _ - ⟨u, hu, rfl⟩ ⟨u', hu', hdu'⟩
    refine ⟨d.2, d'.2, δ d u, Finset.mem_inter.2
      ⟨end_mem hδ hx d (hδ.meet d d' hne u hu u' hu' hdu'.symm), ?_⟩⟩
    exact hdu' ▸ end_mem hδ hx d' (hδ.meet d' d hne.symm u' hu' u hu hdu')

/-- A graph of edges of a complex is a subdivided circle exactly when it is homeomorphic to the
circle. -/
theorem isSpineLink_zero_iff_edgeSpace :
    IsSpineLink Γ 0 ↔ Nonempty (edgeSpace Γ ≃ₜ Circle) := by
  obtain ⟨e₀⟩ := nonempty_homeomorph_circle
  constructor
  · intro h
    obtain ⟨p, γ, hγ, hS, -⟩ := exists_drawing_circle (fun e he => (hΓ e he).1) h rfl
    obtain ⟨e⟩ := nonempty_homeomorph hγ isDrawing_circle
    exact ⟨(Homeomorph.setCongr hS).trans (e.trans e₀.symm)⟩
  · rintro ⟨e⟩
    have hdeg : ∀ a, Nat.card (ArcsAt (fun _ : Fin 2 => ((0, 1) : Fin 2 × Fin 2)) a) = 2 := by
      intro a
      rw [Nat.card_eq_fintype_card]
      decide +revert
    obtain ⟨p, γ, hγ, hS⟩ := exists_drawing_of_homeomorph isDrawing_circle (fun a =>
      (Nat.card_pos_iff.1 (by rw [hdeg a]; norm_num)).1) (e₀.symm.trans e.symm)
    have := e.symm.surjective.connectedSpace e.symm.continuous
    exact isSpineLink_zero_of_drawing hΓ hγ hS hdeg (isConnected_iff_connectedSpace.2 this)

/-- A graph of edges of a complex is a subdivided theta graph exactly when it is homeomorphic to the
circle with a diameter. -/
theorem isSpineLink_two_iff_edgeSpace :
    IsSpineLink Γ 2 ↔ Nonempty (edgeSpace Γ ≃ₜ circleWithDiameter) := by
  constructor
  · intro h
    obtain ⟨p, γ, hγ, hS, -⟩ := exists_drawing_theta (fun e he => (hΓ e he).1) h rfl
    obtain ⟨e⟩ := nonempty_homeomorph hγ isDrawing_halfCircle
    exact ⟨(Homeomorph.setCongr hS).trans
      (e.trans (Homeomorph.setCongr circleWithDiameter_eq.symm))⟩
  · rintro ⟨e⟩
    have hdeg : ∀ a, Nat.card (ArcsAt (fun _ : Fin 3 => ((0, 1) : Fin 2 × Fin 2)) a) = 3 := by
      intro a
      rw [Nat.card_eq_fintype_card]
      decide +revert
    obtain ⟨p, γ, hγ, hS⟩ := exists_drawing_of_homeomorph isDrawing_halfCircle (fun a =>
      (Nat.card_pos_iff.1 (by rw [hdeg a]; norm_num)).1)
      ((Homeomorph.setCongr circleWithDiameter_eq.symm).trans e.symm)
    exact isSpineLink_of_drawing hΓ hγ hS hdeg (by decide) (by simp) (by simp)

/-- A graph of edges of a complex is a subdivided tetrahedral graph exactly when it is homeomorphic
to the edges of a tetrahedron. -/
theorem isSpineLink_four_iff_edgeSpace :
    IsSpineLink Γ 4 ↔ Nonempty (edgeSpace Γ ≃ₜ tetrahedralGraph) := by
  constructor
  · intro h
    obtain ⟨p, γ, hγ, hS, -⟩ := exists_drawing_tetrahedral (fun e he => (hΓ e he).1) h rfl
    obtain ⟨e⟩ := nonempty_homeomorph hγ isDrawing_tetrahedron
    exact ⟨(Homeomorph.setCongr hS).trans (e.trans (Homeomorph.setCongr tetrahedralGraph_eq.symm))⟩
  · rintro ⟨e⟩
    have hdeg : ∀ a, Nat.card (ArcsAt (fun i : {i : Fin 4 × Fin 4 // i.1 < i.2} => i.1) a) = 3 := by
      intro a
      rw [Nat.card_eq_fintype_card]
      decide +revert
    obtain ⟨p, γ, hγ, hS⟩ := exists_drawing_of_homeomorph isDrawing_tetrahedron (fun a =>
      (Nat.card_pos_iff.1 (by rw [hdeg a]; norm_num)).1)
      ((Homeomorph.setCongr tetrahedralGraph_eq.symm).trans e.symm)
    have : Nonempty {i : Fin 4 × Fin 4 // i.1 < i.2} := ⟨⟨(0, 1), by decide⟩⟩
    exact isSpineLink_of_drawing hΓ hγ hS hdeg (by decide) (by simp) (by simp)

end Edges

section Image

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {Γ : Finset (Finset α)} {n : ℕ} {f : α → β}
  {S : Set α}

/-- A map that is injective on the vertices carries spine links to spine links. -/
theorem isSpineLink_image (h : IsSpineLink Γ n) (hS : ∀ e ∈ Γ, ↑e ⊆ S) (hf : S.InjOn f) :
    IsSpineLink (Γ.image (Finset.image f)) n where
  card_eq := Finset.forall_mem_image.2 fun e he => by
    rw [Finset.card_image_of_injOn (hf.mono (hS e he)), h.card_eq e he]
  nonempty := h.nonempty.image _
  connected := Finset.forall_mem_image.2 fun e he => Finset.forall_mem_image.2 fun e' he' =>
    (h.connected e he e' he').lift (Finset.image f) fun a b ⟨ha, hb, x, hx⟩ =>
      ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb, f x, Finset.mem_inter.2
        ⟨Finset.mem_image_of_mem f (Finset.mem_inter.1 hx).1,
          Finset.mem_image_of_mem f (Finset.mem_inter.1 hx).2⟩⟩
  count := h.count
  card_branch := by
    rw [branchVertices_image hS hf, Finset.card_image_of_injOn (hf.mono fun x hx => ?_),
      h.card_branch]
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hx).1
    exact hS e he hxe
  branch_three := by
    rw [branchVertices_image hS hf]
    refine Finset.forall_mem_image.2 fun x hx => ?_
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hx).1
    rw [card_filter_image hS hf (hS e he hxe), h.branch_three x hx]
  ends hn := Finset.forall_mem_image.2 fun e he => by
    obtain ⟨a, b, hab, hends⟩ := h.ends hn e he
    have hmem : ∀ x ∈ arcEnds Γ e, x ∈ S := fun x hx => by
      obtain ⟨d, hd, hxd⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hx.1).1
      exact hS d hd hxd
    rw [hends] at hmem
    exact ⟨f a, f b, fun hfab => hab (hf (hmem a (by simp)) (hmem b (by simp)) hfab),
      by rw [arcEnds_image hS hf he, hends, image_pair]⟩
  joined := by
    rw [branchVertices_image hS hf]
    refine Finset.forall_mem_image.2 fun a ha => Finset.forall_mem_image.2 fun b hb hab => ?_
    obtain ⟨e, he, hends⟩ := h.joined a ha b hb fun h' => hab (congrArg f h')
    exact ⟨_, Finset.mem_image_of_mem _ he, by rw [arcEnds_image hS hf he, hends, image_pair]⟩

/-- Being a spine link depends only on the graph, and not on the names of its vertices. -/
theorem isSpineLink_image_iff (hS : ∀ e ∈ Γ, ↑e ⊆ S) (hf : S.InjOn f) :
    IsSpineLink (Γ.image (Finset.image f)) n ↔ IsSpineLink Γ n := by
  refine ⟨fun h => ?_, fun h => isSpineLink_image h hS hf⟩
  obtain ⟨_, he'⟩ := h.nonempty
  have h2 := h.card_eq _ he'
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
  obtain ⟨x, -⟩ := Finset.image_nonempty.1 (Finset.card_pos.1 (h2 ▸ two_pos))
  have : Nonempty α := ⟨x⟩
  have hback := isSpineLink_image h (S := f '' S) (f := Function.invFunOn f S)
    (Finset.forall_mem_image.2 fun e he => by
      rw [Finset.coe_image]
      exact image_mono (hS e he)) (Function.invFunOn_injOn_image f S)
  rwa [Finset.image_image, Finset.image_congr (g := id), Finset.image_id] at hback
  intro e he
  show (e.image f).image (Function.invFunOn f S) = e
  rw [Finset.image_image, Finset.image_congr (g := id), Finset.image_id]
  exact fun x hx => hf.leftInvOn_invFunOn (hS e he hx)

end Image

/-! ### The agreement -/

section Agreement

variable {α E : Type*} [DecidableEq α] [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {Γ : Finset (Finset α)} {f : α → E}
  (hf : (⋃ e ∈ Γ, (e : Set α)).InjOn f) (hΓ : ∀ e ∈ Γ, e.card = 2 ∧ e.image f ∈ K.faces)

omit [DecidableEq α] in
/-- The space covered by the edges of a placed graph. -/
theorem edgeSpace_image :
    edgeSpace (Γ.image (Finset.image f)) = ⋃ e ∈ Γ, convexHull ℝ (f '' e) := by
  simp [edgeSpace]

include hf hΓ

/-- **The three kinds of spine links**: every finite graph placed in a normed space by edges of a
complex is a spine link with `0`, `2` or `4` branch vertices exactly when its space is homeomorphic
to the circle, to the circle with a diameter or to the edges of a tetrahedron, in this order. -/
theorem isSpineLink_iff :
    (IsSpineLink Γ 0 ↔ Nonempty ((⋃ e ∈ Γ, convexHull ℝ (f '' e) : Set E) ≃ₜ Circle)) ∧
    (IsSpineLink Γ 2 ↔
      Nonempty ((⋃ e ∈ Γ, convexHull ℝ (f '' e) : Set E) ≃ₜ circleWithDiameter)) ∧
    (IsSpineLink Γ 4 ↔
      Nonempty ((⋃ e ∈ Γ, convexHull ℝ (f '' e) : Set E) ≃ₜ tetrahedralGraph)) := by
  have hS : ∀ e ∈ Γ, (e : Set α) ⊆ ⋃ e ∈ Γ, (e : Set α) := fun e he =>
    subset_biUnion_of_mem (u := fun e : Finset α => (e : Set α)) he
  have hΓ' : ∀ e ∈ Γ.image (Finset.image f), e ∈ K.faces ∧ e.card = 2 :=
    Finset.forall_mem_image.2 fun e he =>
      ⟨(hΓ e he).2, by rw [Finset.card_image_of_injOn (hf.mono (hS e he)), (hΓ e he).1]⟩
  rw [← edgeSpace_image, ← isSpineLink_zero_iff_edgeSpace hΓ', ← isSpineLink_two_iff_edgeSpace hΓ',
    ← isSpineLink_four_iff_edgeSpace hΓ', isSpineLink_image_iff hS hf, isSpineLink_image_iff hS hf,
    isSpineLink_image_iff hS hf]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- **Spine links are simple links**: every finite graph placed in a normed space by edges of a
complex is a spine link in the sense of the proofs exactly when its space is the link of a point of
a simple polyhedron in the official sense. -/
theorem exists_isSpineLink_iff :
    (∃ n, IsSpineLink Γ n) ↔ IsSimpleLink (⋃ e ∈ Γ, convexHull ℝ (f '' e) : Set E) := by
  obtain ⟨h0, h2, h4⟩ := isSpineLink_iff hf hΓ
  rw [IsSimpleLink, ← h0, ← h2, ← h4]
  refine ⟨fun ⟨n, h⟩ => ?_, fun h => ?_⟩
  · rcases h.count with rfl | rfl | rfl
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  · rcases h with h | h | h
    exacts [⟨0, h⟩, ⟨2, h⟩, ⟨4, h⟩]

end Agreement

end Published2.Links.SimpleLink

end
