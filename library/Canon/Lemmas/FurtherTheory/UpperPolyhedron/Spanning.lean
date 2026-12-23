/-
Families of product discs that span.
-/
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.IntervalBundle
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Families of product discs that span

Where two shaded faces of an ideal polyhedron meet at `n + 1` ideal vertices, `n` product discs
through these faces are needed to span the interval bundle, and they suffice.  One disc for every
white bigon and the least number of complex discs span together, and complex discs are needed
exactly when there are any.

## Main definitions

* `FurtherTheory.IdealPolyhedron.commonVertices`: the ideal vertices at which two shaded faces meet.

## Main results

* `FurtherTheory.IdealPolyhedron.isLeast_ncard`: how many discs two shaded faces need.
* `FurtherTheory.IdealPolyhedron.exists_spans_union`: simple discs span with a least number of
  complex ones.
* `FurtherTheory.IdealPolyhedron.ncard_eq_numComplexDiscs`: without redundant complex discs, their
  number is the least one.
* `FurtherTheory.IdealPolyhedron.numComplexDiscs_eq_zero_iff`: polyhedra that need no complex disc.
-/

open Set CombinatorialMapB FurtherTheory.MapSurface Jordan

namespace FurtherTheory.IdealPolyhedron

/-- The ideal vertices at which two shaded faces meet. -/
def commonVertices {Dart IdealVertex IdealEdge WhiteFace ShadedFace : Type*} [Finite Dart]
    (P : CombinatorialMapB Dart IdealVertex IdealEdge (WhiteFace ⊕ ShadedFace))
    (F F' : ShadedFace) : Set IdealVertex :=
  {v | ∀ G ∈ s(F, F'), ∃ d, P.vert d = v ∧ P.face d = .inr G}

variable {IdealEdge ShadedFace IdealVertex WhiteFace : Type*} [Finite IdealEdge]
  {Q : CombinatorialMapB IdealEdge ShadedFace IdealVertex WhiteFace}

/-- At an ideal vertex where two shaded faces meet lies an edge of `Q` between them. -/
theorem exists_edge_of_mem_commonVertices {F F' : ShadedFace} (hF : F ≠ F') {v : IdealVertex}
    (hv : v ∈ commonVertices (medialMap Q) F F') :
    ∃ e, Q.edge e = v ∧ Q.vert e = F ∧ Q.vert (Q.flip e) = F' :=
  exists_edge_of_corners hF (hv F (Sym2.mem_mk_left _ _)) (hv F' (Sym2.mem_mk_right _ _))

/-- Discs join ideal vertices at which the same shaded faces meet. -/
theorem mem_commonVertices_of_adj {F F' : ShadedFace} (hF : F ≠ F') {u v : IdealVertex}
    (h : (discGraph Q).Adj u v) (hu : u ∈ commonVertices (medialMap Q) F F') :
    v ∈ commonVertices (medialMap Q) F F' := by
  obtain ⟨d, rfl, rfl, rfl⟩ := exists_edge_of_mem_commonVertices hF hu
  obtain ⟨-, a, b, ha, rfl, h₁, h₂, -⟩ := h
  have hv : ∀ x, Q.edge x = Q.edge b → ∃ y, (medialMap Q).vert y = Q.edge b ∧
      (medialMap Q).face y = .inr (Q.vert x) := fun x hx => exists_corner_iff.2 ⟨x, hx, rfl⟩
  intro G hG
  rcases (Q.edge_eq_iff _ _).1 ha with rfl | rfl <;> rcases Sym2.mem_iff.1 hG with rfl | rfl
  · exact h₁ ▸ hv b rfl
  · exact h₂ ▸ hv _ (edge_flip b)
  · exact h₂ ▸ hv _ (edge_flip b)
  · rw [Q.flip_flip]
    exact h₁ ▸ hv b rfl

/-- The discs that span join the common ideal vertices of two shaded faces. -/
theorem connected_induce {F F' : ShadedFace} (hF : F ≠ F') {S : SimpleGraph IdealVertex}
    (hS : S ≤ discGraph Q) (h : ∀ v v', (discGraph Q).Adj v v' → S.Reachable v v')
    (hne : (commonVertices (medialMap Q) F F').Nonempty) :
    (S.induce (commonVertices (medialMap Q) F F')).Connected := by
  set V := commonVertices (medialMap Q) F F'
  have hstay (v : V) (v' : IdealVertex) (hv : S.Reachable v v') :
      ∃ h' : v' ∈ V, (S.induce V).Reachable v ⟨v', h'⟩ := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hv
    induction hv with
    | refl => exact ⟨v.2, .rfl⟩
    | @tail w w' _ hw ih =>
      obtain ⟨hwV, ih⟩ := ih
      have hw' : w' ∈ V := mem_commonVertices_of_adj hF (hS hw) hwV
      exact ⟨hw', ih.trans (SimpleGraph.Adj.reachable (G := S.induce V) (u := ⟨w, hwV⟩)
        (v := ⟨w', hw'⟩) hw)⟩
  refine { preconnected := fun v v' => ?_, nonempty := hne.to_subtype }
  obtain ⟨e, he, he₁, he₂⟩ := exists_edge_of_mem_commonVertices hF v.2
  obtain ⟨e', he', he₁', he₂'⟩ := exists_edge_of_mem_commonVertices hF v'.2
  by_cases hvv : v.1 = v'.1
  · exact Subtype.ext hvv ▸ .rfl
  · exact (hstay v v' (h _ _ ⟨hvv, e, e', he, he', he₁.trans he₁'.symm, he₂.trans he₂'.symm,
      by rwa [he₁, he₂]⟩)).2

variable (hne : ∀ d, Q.vert d ≠ Q.vert (Q.flip d))
include hne

section Disc

variable {e : Drawing (medialMap Q)} {D : ProductDisc e} {u v : IdealVertex}

/-- A disc runs through the two shaded faces that meet at its ideal vertices. -/
theorem inter_openFace_nonempty_iff (h : Joins D.curve s(u, v)) {F : ShadedFace} :
    (D.curve ∩ openFace (medialMap Q) (.inr F)).Nonempty ↔
      ∃ d, (medialMap Q).vert d = u ∧ (medialMap Q).face d = .inr F := by
  obtain ⟨-, d, -, rfl, -, -, -, α, β, hc, hα, hβ, hαF, hβF⟩ := D.isProductCurve.exists_arcs hne h
  rw [exists_corner_iff]
  constructor
  · rintro ⟨x, hx, hxF⟩
    have hx' : x ∉ ({vertex (medialMap Q) (Q.edge d), vertex (medialMap Q) v} : Set _) := by
      rintro (rfl | rfl) <;> exact vertex_notMem_openFace _ _ _ hxF
    have key {F' : ShadedFace} (h : x ∈ openFace (medialMap Q) (.inr F')) : F' = F := by
      by_contra hF
      exact (disjoint_openFace _ (Sum.inr_injective.ne hF)).le_bot ⟨h, hxF⟩
    rcases hc ▸ hx with hx | hx
    · exact ⟨d, rfl, key (hαF ⟨hx, hx'⟩)⟩
    · exact ⟨Q.flip d, edge_flip d, key (hβF ⟨hx, hx'⟩)⟩
  · rintro ⟨x, hx, rfl⟩
    have key {γ S : Set (Surface (medialMap Q))}
        (hγ : IsArc γ (vertex (medialMap Q) (Q.edge d)) (vertex (medialMap Q) v))
        (hγc : γ ⊆ D.curve)
        (h : γ \ {vertex (medialMap Q) (Q.edge d), vertex (medialMap Q) v} ⊆ S) :
        (D.curve ∩ S).Nonempty :=
      (closure_nonempty_iff.1 ⟨_, hγ.left_mem_closure_diff⟩).mono fun x hx => ⟨hγc hx.1, h hx⟩
    rcases (Q.edge_eq_iff _ _).1 hx with rfl | rfl
    · exact key hα (subset_union_left.trans hc.ge) hαF
    · rw [Q.flip_flip] at hβF
      exact key hβ (subset_union_right.trans hc.ge) hβF

/-- The discs through two shaded faces join ideal vertices at which these faces meet. -/
theorem forall_inter_openFace_nonempty_iff {s : Sym2 IdealVertex} (h : Joins D.curve s)
    {F F' : ShadedFace} :
    (∀ G ∈ s(F, F'), (D.curve ∩ openFace (medialMap Q) (.inr G)).Nonempty) ↔
      ∃ u ∈ s, u ∈ commonVertices (medialMap Q) F F' := by
  have key {u v : IdealVertex} (h : Joins D.curve s(u, v)) :
      (∀ G ∈ s(F, F'), (D.curve ∩ openFace (medialMap Q) (.inr G)).Nonempty) ↔
        u ∈ commonVertices (medialMap Q) F F' :=
    forall₂_congr fun _ _ => inter_openFace_nonempty_iff hne h
  induction s with | _ u v
  refine ⟨fun h' => ⟨u, Sym2.mem_mk_left _ _, (key h).1 h'⟩, ?_⟩
  rintro ⟨w, hw, hwV⟩
  rcases Sym2.mem_iff.1 hw with rfl | rfl
  exacts [(key h).2 hwV, (key (Sym2.eq_swap ▸ h)).2 hwV]

end Disc

variable (hQ : IsGenusZero Q.rot Q.flip)
include hQ

/-- **Two shaded faces that meet at `n + 1` ideal vertices need exactly `n` discs.** -/
theorem isLeast_ncard (e : Drawing (medialMap Q)) {F F' : ShadedFace} (hF : F ≠ F') {n : ℕ}
    (hn : (commonVertices (medialMap Q) F F').ncard = n + 1) :
    IsLeast {k | ∃ E : Set (ProductDisc e), E.Finite ∧ E.Pairwise AreDisjoint ∧ Spans E ∧
      {D ∈ E | ∀ G ∈ s(F, F'), (D.curve ∩ openFace (medialMap Q) (.inr G)).Nonempty}.ncard = k}
      n := by
  have : Finite IdealVertex := .of_surjective _ Q.edge_surjective
  set V := commonVertices (medialMap Q) F F'
  have hV : V.Nonempty := nonempty_of_ncard_ne_zero (by omega)
  have hcard : Nat.card V = n + 1 := hn
  obtain ⟨g, hg⟩ := exists_forall_joins e
  -- the edges between the common vertices
  have hedge {S : SimpleGraph IdealVertex} (hS : S ≤ discGraph Q) :
      Nat.card (S.induce V).edgeSet = {s ∈ S.edgeSet | ∃ u ∈ s, u ∈ V}.ncard := by
    rw [Nat.card_coe_set_eq, ← ncard_image_of_injective _ (Sym2.map.injective
      Subtype.val_injective)]
    refine congrArg ncard (Set.ext fun s => ?_)
    induction s with | _ u v
    constructor
    · rintro ⟨x, hx, h⟩
      induction x with | _ a b
      rw [← h]
      exact ⟨hx, a, Sym2.mem_mk_left _ _, a.2⟩
    · rintro ⟨h, w, hw, hwV⟩
      have huv : u ∈ V ∧ v ∈ V := by
        rcases Sym2.mem_iff.1 hw with rfl | rfl
        · exact ⟨hwV, mem_commonVertices_of_adj hF (hS h) hwV⟩
        · exact ⟨mem_commonVertices_of_adj hF (hS h).symm hwV, hwV⟩
      exact ⟨s(⟨u, huv.1⟩, ⟨v, huv.2⟩), h, rfl⟩
  constructor
  · obtain ⟨S, hS, hspan, -, hcross⟩ := exists_spanning_of_isGenusZero hQ
    obtain ⟨T, hT, hac, hreach⟩ := S.exists_isAcyclic_reachable_eq_le
    obtain ⟨D, hD, hDD⟩ := exists_pairwise_areDisjoint hne e (hT.trans hS)
      fun e i j k hi hij hjk hk h h' => hcross e i j k hi hij hjk hk (hT h) (hT h')
    have hspan' (v v') (h : (discGraph Q).Adj v v') : T.Reachable v v' := hreach ▸ hspan v v' h
    have hdisj : (range D).Pairwise AreDisjoint := by
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hst
      exact hDD fun h => hst (congrArg D h)
    refine ⟨range D, finite_range D, hdisj, (spans_iff hne (finite_range D) hdisj).2 fun u v h =>
      (hspan' u v h).mono fun u v h =>
        edgeGraph_adj.2 ⟨⟨_, mem_range_self ⟨s(u, v), h⟩, hD _⟩, h.ne⟩, ?_⟩
    · have h := (SimpleGraph.isTree_iff_connected_and_card.1
        ⟨connected_induce hF (hT.trans hS) hspan' hV, hac.induce _⟩).2
      rw [hedge (hT.trans hS), hcard, Nat.add_right_cancel_iff] at h
      have hgD (s) : g (D s) = s := (hg _).unique (hD s)
      rw [← h, ← InjOn.ncard_image (f := g)]
      · refine congrArg ncard (Set.ext fun s => ⟨?_, fun ⟨hs, h⟩ => ?_⟩)
        · rintro ⟨_, ⟨⟨s, rfl⟩, h⟩, rfl⟩
          exact ⟨(hgD s).symm ▸ s.2, (forall_inter_openFace_nonempty_iff hne (hg _)).1 h⟩
        · exact ⟨_, ⟨⟨⟨s, hs⟩, rfl⟩, (forall_inter_openFace_nonempty_iff hne (hD _)).2 h⟩, hgD _⟩
      · rintro _ ⟨⟨s, rfl⟩, -⟩ _ ⟨⟨t, rfl⟩, -⟩ h
        rw [hgD, hgD] at h
        exact congrArg D (Subtype.ext h)
  · rintro _ ⟨E, hE, hdisj, hspan, rfl⟩
    have hle : edgeGraph E ≤ discGraph Q := fun u v h =>
      let ⟨⟨_, _, h⟩, _⟩ := edgeGraph_adj.1 h
      adj_of_joins hne h
    have h := (connected_induce hF hle ((spans_iff hne hE hdisj).1 hspan)
      hV).card_vert_le_card_edgeSet_add_one
    rw [hedge hle, hcard, Nat.add_le_add_iff_right] at h
    refine h.trans ((ncard_le_ncard ?_ ((hE.sep _).image g)).trans (ncard_image_le (hE.sep _)))
    rintro s ⟨hs, hs'⟩
    obtain ⟨D, hDE, h⟩ := (SimpleGraph.edgeSet_fromEdgeSet _ ▸ hs).1
    obtain rfl := (hg D).unique h
    exact ⟨D, ⟨hDE, (forall_inter_openFace_nonempty_iff hne h).2 hs'⟩, rfl⟩

/-- **One disc for every white bigon and the least number of complex discs** are disjoint and span,
and none of these complex discs compresses to the other discs. -/
theorem exists_spans_union (e : Drawing (medialMap Q)) :
    ∃ Es Ec : Set (ProductDisc e), (Es ∪ Ec).Finite ∧ (∀ D ∈ Es, IsSimple D) ∧
      (∀ D : ProductDisc e, IsSimple D → ∃ D' ∈ Es,
        Manifold3.IsIsotopicInto (draw e '' shadedPart (medialMap Q)) D.1 D'.1) ∧
      (∀ D ∈ Ec, IsComplex D) ∧ (Es ∪ Ec).Pairwise AreDisjoint ∧ Spans (Es ∪ Ec) ∧
        (∀ D ∈ Ec, ¬CompressesInto ((Es ∪ Ec) \ {D}) D) ∧ Ec.ncard = numComplexDiscs e := by
  have : Finite IdealVertex := .of_surjective _ Q.edge_surjective
  have hN : neighbourDiscs Q ≤ discGraph Q := fun _ _ h => h.1
  obtain ⟨T, hT, hspan, hcard⟩ :=
    exists_spanning_edges (simpleDiscGraph_le_neighbourDiscs (Q := Q))
  have hle : simpleDiscGraph Q ⊔ T ≤ neighbourDiscs Q :=
    sup_le simpleDiscGraph_le_neighbourDiscs fun v v' h => (hT v v' h).1
  have hTC : T ≤ complexDiscGraph Q := fun v v' h => ⟨hN (hT v v' h).1, (hT v v' h).2⟩
  obtain ⟨D, hD, hDD⟩ := exists_pairwise_areDisjoint hne e (hle.trans hN)
    fun e i j k hi hij hjk hk h h' => not_adj_of_crossing hQ hi hij hjk hk (hle h) (hN (hle h'))
  let f (S : SimpleGraph IdealVertex) : Set (ProductDisc e) := D '' {s | s.1 ∈ S.edgeSet}
  have hunion : f (simpleDiscGraph Q) ∪ f T = range D := by
    rw [← image_union, ← image_univ]
    congr 1
    ext s
    exact iff_of_true ((SimpleGraph.edgeSet_sup (simpleDiscGraph Q) T).le s.2) trivial
  have hdisj : (f (simpleDiscGraph Q) ∪ f T).Pairwise AreDisjoint := by
    rw [hunion]
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hst
    exact hDD fun h => hst (congrArg D h)
  have hfin : (f (simpleDiscGraph Q) ∪ f T).Finite := hunion ▸ finite_range D
  have hspans : Spans (f (simpleDiscGraph Q) ∪ f T) := by
    rw [spans_iff hne hfin hdisj, hunion]
    exact fun u v h => (reachable_of_forall_adj hspan (reachable_neighbourDiscs h)).mono
      fun u v h => edgeGraph_adj.2 ⟨⟨_, mem_range_self ⟨s(u, v), h⟩, hD _⟩, h.ne⟩
  have hinj : Function.Injective D := fun s t h => Subtype.ext ((hD s).unique (h ▸ hD t))
  have hcard' : (f T).ncard = numComplexDiscs e := by
    rw [ncard_image_of_injective _ hinj, numComplexDiscs_eq hne hQ, numComplexEdges_eq,
      ← card_connectedComponent_eq (G := neighbourDiscs Q) fun v v' => ⟨fun h => h.mono hN,
      reachable_of_forall_adj fun _ _ => reachable_neighbourDiscs⟩, ← hcard,
      ← ncard_image_of_injective _ Subtype.val_injective]
    refine congrArg ncard (Subset.antisymm ?_ fun s hs =>
      ⟨⟨s, SimpleGraph.edgeSet_mono le_sup_right hs⟩, hs, rfl⟩)
    rintro _ ⟨s, hs, rfl⟩
    exact hs
  have hcomplex : ∀ D' ∈ f T, IsComplex D' := by
    rintro _ ⟨⟨s, hs'⟩, hs, rfl⟩
    induction s with | _ u v
    exact (isComplex_iff hne (hD _)).2 (hTC hs)
  have hsimple : ∀ D' ∈ f (simpleDiscGraph Q), IsSimple D' := by
    rintro _ ⟨⟨s, hs'⟩, hs, rfl⟩
    induction s with | _ u v
    exact (isSimple_iff hne (hD _)).2 hs
  refine ⟨f (simpleDiscGraph Q), f T, hfin, hsimple, fun D' h => ?_, hcomplex,
    hdisj, hspans, fun D' hD' h => ?_, hcard'⟩
  · obtain ⟨u, v, -, h'⟩ := D'.isProductCurve.exists_ne_joins
    have h := (isSimple_iff hne h').1 h
    have hs : s(u, v) ∈ (simpleDiscGraph Q ⊔ T).edgeSet :=
      SimpleGraph.edgeSet_mono le_sup_left h
    exact ⟨D ⟨_, hs⟩, ⟨_, h, rfl⟩, isIsotopicInto_of_joins hne D'.2.1 (D _).2.1 D'.isProductCurve
      (D _).isProductCurve h' (hD ⟨_, hs⟩)⟩
  · -- the other discs would span, with fewer complex discs
    set R := (f (simpleDiscGraph Q) ∪ f T) \ {D'}
    have hR : Spans R := by
      rw [spans_iff_forall_compressesInto hne hfin hdisj] at hspans
      exact (spans_iff_forall_compressesInto hne hfin.sdiff (hdisj.mono sdiff_subset)).2
        fun D'' S hS hi hc => hspans D'' S (fun D₀ hD₀ => by
          by_cases h' : D₀ = D'
          exacts [h' ▸ h S hS hi hc, hS ⟨hD₀, h'⟩]) hi hc
    have hmin : numComplexDiscs e ≤ {D ∈ R | IsComplex D}.ncard :=
      Nat.sInf_le ⟨R, hfin.sdiff, hdisj.mono sdiff_subset, hR, rfl⟩
    have hle : {D ∈ R | IsComplex D} ⊆ f T \ {D'} := by
      rintro D₀ ⟨⟨h₀ | h₀, hne⟩, hc⟩
      exacts [(hc.1 (hsimple _ h₀)).elim, ⟨h₀, hne⟩]
    have hfin' : (f T).Finite := toFinite _
    have := ncard_sdiff_singleton_lt_of_mem hD' hfin'
    have := ncard_le_ncard hle hfin'.sdiff
    omega

/-- **Simple discs span only with as many complex discs as are needed**, when none of the complex
discs compresses to the other discs. -/
theorem ncard_eq_numComplexDiscs {e : Drawing (medialMap Q)} {Es Ec : Set (ProductDisc e)}
    (hfin : (Es ∪ Ec).Finite) (hs : ∀ D ∈ Es, IsSimple D)
    (hs' : ∀ D : ProductDisc e, IsSimple D → ∃ D' ∈ Es,
      Manifold3.IsIsotopicInto (draw e '' shadedPart (medialMap Q)) D.1 D'.1)
    (hc : ∀ D ∈ Ec, IsComplex D) (hE : (Es ∪ Ec).Pairwise AreDisjoint) (hspan : Spans (Es ∪ Ec))
    (hmin : ∀ D ∈ Ec, ¬CompressesInto ((Es ∪ Ec) \ {D}) D) : Ec.ncard = numComplexDiscs e := by
  have : Finite IdealVertex := .of_surjective _ Q.edge_surjective
  have hEs : edgeGraph Es = simpleDiscGraph Q := by
    ext u v
    rw [edgeGraph_adj]
    constructor
    · rintro ⟨⟨D, hD, h⟩, -⟩
      exact (isSimple_iff hne h).1 (hs D hD)
    · intro h
      obtain ⟨D, hD⟩ := exists_joins_of_adj hne e h.1
      obtain ⟨D', hD', hi⟩ := hs' D ((isSimple_iff hne hD).2 h)
      obtain ⟨a, b, -, hab⟩ := D'.isProductCurve.exists_ne_joins
      have := (joins_of_isIsotopicInto D.isProductCurve D'.isProductCurve hi hab).unique hD
      exact ⟨⟨D', hD', this ▸ hab⟩, h.1.ne⟩
  have key : ∀ E : Set (ProductDisc e), E.Finite → E ⊆ Ec →
      Nat.card (edgeGraph (Es ∪ E)).ConnectedComponent + E.ncard =
        Nat.card (edgeGraph Es).ConnectedComponent := by
    intro E hE'
    induction E, hE' using Set.Finite.induction_on with
    | empty => simp
    | @insert D E hD hE' ih =>
      intro hsub
      obtain ⟨u, v, huv, h⟩ := D.isProductCurve.exists_ne_joins
      have hDc := hsub (mem_insert _ _)
      have hadd : edgeGraph (Es ∪ insert D E) = edgeGraph (Es ∪ E) ⊔ SimpleGraph.edge u v := by
        rw [edgeGraph, edgeGraph, SimpleGraph.edge, ← SimpleGraph.fromEdgeSet_union]
        congr 1
        ext s
        rw [union_insert]
        exact (exists_mem_insert (P := fun D : ProductDisc e => Joins D.curve s)).trans
          (or_comm.trans (or_congr_right ⟨fun h' => h'.unique h, fun h' => h'.symm ▸ h⟩))
      have hr : ¬(edgeGraph (Es ∪ E)).Reachable u v := fun hr =>
        hmin D hDc ((compressesInto_iff hne h).2 (hr.mono fun a b hab => by
          obtain ⟨⟨D', hD', hj⟩, hab⟩ := edgeGraph_adj.1 hab
          refine edgeGraph_adj.2
            ⟨⟨D', ⟨hD'.imp_right fun h => hsub (mem_insert_of_mem _ h), ?_⟩, hj⟩, hab⟩
          rintro rfl
          exact hD'.elim (fun h => (hc D' hDc).1 (hs D' h)) hD))
      rw [ncard_insert_of_notMem hD hE', hadd, ← ih ((subset_insert _ _).trans hsub)]
      have := card_connectedComponent_sup_edge hr
      omega
  have h := key Ec (hfin.subset subset_union_right) Subset.rfl
  rw [hEs, card_connectedComponent_eq (G := edgeGraph (Es ∪ Ec)) (H := discGraph Q)] at h
  · rw [numComplexDiscs_eq hne hQ, numComplexEdges_eq]
    omega
  · exact fun u v => ⟨fun h => h.mono fun a b hab =>
      let ⟨⟨_, _, h⟩, _⟩ := edgeGraph_adj.1 hab
      adj_of_joins hne h, reachable_of_forall_adj ((spans_iff hne hfin hE).1 hspan)⟩

/-- **No complex disc is needed exactly when there is none.** -/
theorem numComplexDiscs_eq_zero_iff (e : Drawing (medialMap Q)) :
    numComplexDiscs e = 0 ↔ ∀ D : ProductDisc e, ¬IsComplex D := by
  have : Finite IdealVertex := .of_surjective _ Q.edge_surjective
  rw [numComplexDiscs_eq hne hQ]
  constructor
  · intro h D hD
    obtain ⟨S, hS, hspan, hcard, -⟩ := exists_spanning_of_isGenusZero hQ
    rw [← hcard, ncard_eq_zero (toFinite _), SimpleGraph.edgeSet_eq_empty] at h
    obtain ⟨u, v, -, hD'⟩ := D.isProductCurve.exists_ne_joins
    obtain ⟨huv, hD⟩ := (isComplex_iff hne hD').1 hD
    refine hD (reachable_of_forall_adj (fun w w' hw => ?_) (hspan u v huv))
    by_contra hn
    exact (h ▸ (⟨hw, hS hw, hn⟩ : (S ⊓ complexDiscGraph Q).Adj w w') :
      (⊥ : SimpleGraph _).Adj w w')
  · intro h
    refine numComplexEdges_eq_zero Q fun u v huv => by_contra fun hn => ?_
    obtain ⟨D, hD⟩ := exists_joins_of_adj hne e huv
    exact h D ((isComplex_iff hne hD).2 ⟨huv, hn⟩)

end FurtherTheory.IdealPolyhedron
