/-
Families of product discs that span the interval bundle.
-/
import Canon.Lemmas.FurtherNotions.SpanningDiscs.Sides
import Canon.Lemmas.FurtherNotions.Unicoherence

/-!
# Families of discs that span

A finite family of disjoint product discs spans the interval bundle of an ideal polyhedron exactly
when its edges join the two ideal vertices of every product disc.

The discs between two shaded faces `F` and `G` are taken together.  Two points of the boundary
outside `F` and `G` lie in one piece of the polyhedron when no disc of the family has them on
different sides.  So the pieces are found from the functions that tell the sides of the discs apart.

## Main results

* `FurtherTheory.IdealPolyhedron.spans_iff`: families of discs that span, by their ideal vertices.
* `FurtherTheory.IdealPolyhedron.spans_iff_forall_compressesInto`: the same, by compression.
-/

open FurtherTheory FurtherTheory.IdealPolyhedron FurtherTheory.MapSurface FurtherTheory.TameDisc
  Jordan Set

namespace FurtherNotions.SpanningDiscs

variable {IdealEdge ShadedFace IdealVertex WhiteFace : Type*} [Finite IdealEdge]
  {Q : CombinatorialMapB IdealEdge ShadedFace IdealVertex WhiteFace} {e : Drawing (medialMap Q)}
  {F G : ShadedFace} {u v : IdealVertex}

/-- An arc of a curve between two ideal vertices runs in a shaded face. -/
theorem runsIn_of_isArc {D : ProductDisc e} {α : Set (Surface (medialMap Q))}
    {p q : Surface (medialMap Q)} (hα : IsArc α p q) (hαD : α ⊆ D.curve)
    (hF : α \ {p, q} ⊆ openFace (medialMap Q) (.inr F)) : RunsIn D F :=
  (closure_nonempty_iff.1 ⟨p, hα.left_mem_closure_diff⟩).mono fun _ hx => ⟨hαD hx.1, hF hx⟩

variable (hne : ∀ d, Q.vert d ≠ Q.vert (Q.flip d))
include hne

/-- A disc with an ideal vertex at which the faces `F` and `G` meet runs in these two faces alone,
and they meet at its other ideal vertex. -/
theorem runsIn_of_joins {D : ProductDisc e} (h : Joins D.curve s(u, v))
    (hu : u ∈ parallelEdges Q F G) : v ∈ parallelEdges Q F G ∧ (RunsIn D F ∧ RunsIn D G) ∧
      Disjoint D.curve (outside Q F G) := by
  obtain ⟨x, rfl, rfl, rfl⟩ := hu
  obtain ⟨-, d, d', hd, rfl, h₁, h₂, α, β, hc, hα, hβ, hαF, hβF⟩ :=
    D.isProductCurve.exists_arcs hne h
  have hα' := runsIn_of_isArc hα (hc ▸ subset_union_left) hαF
  have hβ' := runsIn_of_isArc hβ (hc ▸ subset_union_right) hβF
  have hoff : D.curve ⊆ (outside Q (Q.vert d) (Q.vert (Q.flip d)))ᶜ := by
    intro b hb
    rw [outside, compl_compl]
    by_cases hb' : b ∈ ({vertex (medialMap Q) (Q.edge x), vertex (medialMap Q) (Q.edge d')} : Set _)
    · exact Or.inl (hb'.elim (fun h => ⟨_, h.symm⟩) fun h => ⟨_, h.symm⟩)
    · exact Or.inr ((hc ▸ hb).imp (fun hb => hαF ⟨hb, hb'⟩) fun hb => hβF ⟨hb, hb'⟩)
  rw [disjoint_left]
  rcases (Q.edge_eq_iff _ _).1 hd.symm with rfl | rfl
  · exact ⟨⟨d', rfl, h₁.symm, h₂.symm⟩, ⟨hα', hβ'⟩, hoff⟩
  · rw [Q.flip_flip] at h₂ hβ' hoff
    refine ⟨⟨Q.flip d', edge_flip d', h₂.symm, by rw [Q.flip_flip, h₁]⟩, ⟨hβ', hα'⟩, fun b hb => ?_⟩
    rw [outside, union_comm (openFace _ _)]
    exact hoff hb

/-- The discs that run in two shaded faces join ideal vertices at which these faces meet. -/
theorem mem_parallelEdges {D : ProductDisc e} (hFG : F ≠ G) (h : Joins D.curve s(u, v))
    (hF : RunsIn D F) (hG : RunsIn D G) : u ∈ parallelEdges Q F G := by
  obtain ⟨-, d, -, rfl, -⟩ := D.isProductCurve.exists_arcs hne h
  have hD := (runsIn_of_joins hne h ⟨d, rfl, rfl, rfl⟩).2.2
  have key {F : ShadedFace} (hF : RunsIn D F) : F = Q.vert d ∨ F = Q.vert (Q.flip d) := by
    obtain ⟨b, hb, hbF⟩ := hF
    have hoff {F' : ShadedFace} (h : b ∈ openFace (medialMap Q) (.inr F')) : F = F' := by
      by_contra h'
      exact disjoint_left.1 (disjoint_openFace _ (Sum.inr_injective.ne h')) hbF h
    rcases notMem_compl_iff.1 (disjoint_left.1 hD hb) with ⟨w, rfl⟩ | h
    · exact (vertex_notMem_openFace _ _ _ hbF).elim
    · exact h.imp hoff hoff
  rcases key hF with rfl | rfl <;> rcases key hG with rfl | rfl
  exacts [(hFG rfl).elim, ⟨d, rfl, rfl, rfl⟩, ⟨Q.flip d, edge_flip d, rfl, by rw [Q.flip_flip]⟩,
    (hFG rfl).elim]

variable {E : Set (ProductDisc e)}

omit hne in
/-- The free sides of a piece lie outside the two shaded faces. -/
theorem freeSides_subset (E : Set (ProductDisc e)) (F G : ShadedFace) (x : Ball) :
    freeSides E F G x ⊆ outside Q F G := by
  rintro b ⟨hb, hb'⟩ (⟨v, rfl⟩ | h)
  · obtain ⟨d, rfl⟩ := (medialMap Q).vert_surjective v
    exact connectedComponentIn_subset _ _ hb (Or.inl ⟨d, by rw [vertex_vert]⟩)
  · exact hb' h

/-- The boundary outside the two shaded faces is not cut. -/
theorem draw_mem_cut (hFG : F ≠ G) {b : Surface (medialMap Q)} (hb : b ∈ outside Q F G) :
    draw e b ∈ cut E F G := by
  rintro (⟨d, hd⟩ | h)
  · obtain rfl := (ofSphere_injective.comp e.injective) hd
    exact hb (Or.inl ⟨_, vertex_vert (medialMap Q) d⟩)
  · obtain ⟨D, ⟨-, hF, hG⟩, hD⟩ := mem_iUnion₂.1 h
    obtain ⟨u, v, -, h⟩ := D.isProductCurve.exists_ne_joins
    exact disjoint_left.1 (runsIn_of_joins hne h (mem_parallelEdges hne hFG h hF hG)).2.2 hD hb

/-- A connected part of the boundary outside the two shaded faces belongs to one piece. -/
theorem subset_freeSides (hFG : F ≠ G) {x : Ball} {T : Set (Surface (medialMap Q))}
    (hT : IsPreconnected T) (hTo : T ⊆ outside Q F G) (h : (T ∩ freeSides E F G x).Nonempty) :
    T ⊆ freeSides E F G x := by
  obtain ⟨b, hbT, hb⟩ := h
  intro b' hb'
  refine ⟨?_, fun h => hTo hb' (Or.inr h)⟩
  rw [mem_preimage, connectedComponentIn_eq hb.1]
  exact (isPreconnected_image_draw hT).subset_connectedComponentIn (mem_image_of_mem _ hbT)
    (forall_mem_image.2 fun b hb => draw_mem_cut hne hFG (hTo hb)) (mem_image_of_mem _ hb')

/-- **Discs that join the ideal vertices of every product disc span.** -/
theorem spans_of_reachable
    (hE : ∀ u v, (discGraph Q).Adj u v → (edgeGraph E).Reachable u v) : Spans E := by
  classical
  intro F G hFG x hx
  rw [or_iff_not_imp_left]
  refine fun h0 => ⟨nonempty_iff_ne_empty.2 h0,
    isPreconnected_of_forall_pair fun b hb b' hb' => ?_⟩
  obtain ⟨W, T, hT, hTc, hbT, hWT⟩ := exists_openFace_subset (freeSides_subset E F G x hb)
  obtain ⟨W', T', hT', hTc', hbT', hWT'⟩ := exists_openFace_subset (freeSides_subset E F G x hb')
  have hTx := subset_freeSides hne hFG hTc hT ⟨b, hbT, hb⟩
  have hTx' := subset_freeSides hne hFG hTc' hT' ⟨b', hbT', hb'⟩
  -- the white faces that are joined outside the two faces
  let r (W W' : WhiteFace) : Prop := ∃ T ⊆ outside Q F G, IsPreconnected T ∧
    openFace (medialMap Q) (.inl W) ⊆ T ∧ openFace (medialMap Q) (.inl W') ⊆ T
  have hr {a b c : WhiteFace} : r a b → r b c → r a c := by
    rintro ⟨T, hT, hTc, ha, hb⟩ ⟨T', hT', hTc', hb', hc⟩
    obtain ⟨p, hp⟩ := (isConnected_openFace (medialMap Q) (.inl b)).nonempty
    exact ⟨T ∪ T', union_subset hT hT', hTc.union p (hb hp) (hb' hp) hTc',
      ha.trans subset_union_left, hc.trans subset_union_right⟩
  have hsymm {a b : WhiteFace} : r a b → r b a := fun ⟨T, hT, hTc, ha, hb⟩ => ⟨T, hT, hTc, hb, ha⟩
  have hflip (d : IdealEdge) (hd : Q.edge d ∉ parallelEdges Q F G) :
      r (Q.face d) (Q.face (Q.flip d)) := by
    by_cases h : Q.vert d ≠ F ∧ Q.vert d ≠ G
    · exact exists_union_subset h.1 h.2
    · have h' : Q.vert (Q.flip d) ≠ F ∧ Q.vert (Q.flip d) ≠ G := by
        rcases not_and_or.1 h with h | h
        · obtain rfl := not_not.1 h
          exact ⟨(hne d).symm, fun h => hd ⟨d, rfl, rfl, h⟩⟩
        · obtain rfl := not_not.1 h
          exact ⟨fun h => hd ⟨Q.flip d, edge_flip d, h, by rw [Q.flip_flip]⟩, (hne d).symm⟩
      have := exists_union_subset h'.1 h'.2
      rw [Q.flip_flip] at this
      exact hsymm this
  have hrW : r W W := ⟨T, hT, hTc, hWT, hWT⟩
  have hW : r W W' := by
    have := preconnectedSpace_of_homeomorph e
    have : Finite IdealVertex := .of_surjective _ Q.edge_surjective
    have h := apply_eq_of_reachable hne (G := edgeGraph E) (x := F) (y := G) (a := W) (b := W')
      (f := fun a => if r W a then 1 else 0) ?_ ?_ ?_
    · simpa [hrW] using h
    · rintro _ ⟨d, rfl, rfl, rfl⟩ _ ⟨d', rfl, h₁, h₂⟩
      by_cases h : Q.edge d = Q.edge d'
      · rw [h]
      · exact hE _ _ ⟨h, d, d', rfl, rfl, h₁.symm, h₂.symm, hne d⟩
    · intro u hu v huv
      obtain ⟨⟨D, hD, hj⟩, -⟩ := edgeGraph_adj.1 huv
      have h := runsIn_of_joins hne hj hu
      refine ⟨h.1, side D, ?_, jumpsAt_side hne hj⟩
      refine side_eq_of_subset (isPreconnected_connectedComponentIn (F := cut E F G) (x := x))
        ((connectedComponentIn_subset _ _).trans (compl_subset_compl.2 ?_))
          (image_subset_iff.2 (fun b hb => (hTx hb).1) (whitePoint_mem_image hWT))
          (image_subset_iff.2 (fun b hb => (hTx' hb).1) (whitePoint_mem_image hWT'))
      exact (subset_biUnion_of_mem (s := {D ∈ E | RunsIn D F ∧ RunsIn D G})
        (u := fun D : ProductDisc e => D.1) ⟨hD, h.2.1⟩).trans subset_union_right
    · intro v hv
      obtain ⟨d, rfl⟩ := Q.edge_surjective v
      rw [jump_edge, CharTwo.add_eq_zero]
      exact if_congr ⟨fun h => hr h (hflip d hv), fun h => hr h (hsymm (hflip d hv))⟩ rfl rfl
  obtain ⟨T₀, hT₀, hTc₀, h₁, h₂⟩ := hW
  obtain ⟨p, hp⟩ := (isConnected_openFace (medialMap Q) (.inl W)).nonempty
  obtain ⟨q, hq⟩ := (isConnected_openFace (medialMap Q) (.inl W')).nonempty
  have hTx₀ := subset_freeSides hne hFG hTc₀ hT₀ ⟨p, h₁ hp, hTx (hWT hp)⟩
  exact ⟨T ∪ T₀ ∪ T', union_subset (union_subset hTx hTx₀) hTx', Or.inl (Or.inl hbT), Or.inr hbT',
    (hTc.union p (hWT hp) (h₁ hp) hTc₀).union q (Or.inr (h₂ hq)) (hWT' hq) hTc'⟩

omit hne in
/-- **Points that no disc separates lie in one piece.** -/
theorem mem_connectedComponentIn_cut (hE : E.Finite) (hd : E.Pairwise AreDisjoint) {x y : Ball}
    (hx : x ∉ vertexPoints e) (hy : y ∉ vertexPoints e) (h : ∀ D ∈ E, RunsIn D F ∧ RunsIn D G →
      y ∈ connectedComponentIn (vertexPoints e ∪ D.1)ᶜ x) :
    y ∈ connectedComponentIn (cut E F G) x := by
  have key (A B : Set Ball) : y ∈ connectedComponentIn (A ∪ B)ᶜ x ↔ y.1 ∈ connectedComponentIn
      ((Metric.closedBall 0 1 \ Subtype.val '' A) \ Subtype.val '' B) x.1 := by
    rw [sdiff_sdiff, ← image_union, ← mem_connectedComponentIn_preimage_iff,
      preimage_image_eq _ Subtype.val_injective]
  have hX {z : Ball} (hz : z ∉ vertexPoints e) :
      z.1 ∈ Metric.closedBall 0 1 \ Subtype.val '' vertexPoints e :=
    ⟨z.2, fun h => hz (Subtype.val_injective.mem_set_image.1 h)⟩
  rw [cut, key, image_iUnion₂]
  refine mem_connectedComponentIn_diff_biUnion (convex_diff (convex_closedBall 0 1)
    (fun v hv => mem_closedBall_zero_iff.1 hv) (forall_mem_image.2 (forall_mem_range.2 fun d =>
      norm_ofSphere _))) (hE.subset (sep_subset E _)) (fun D hD => ?_) (fun D hD D' hD' hDD' => ?_)
        (hX hx) (hX hy) fun D hD => (key _ _).1 (h D hD.1 hD.2)
  · obtain ⟨φ, hφ, h0, -⟩ := exists_level D.2.1
    rw [← (Set.ext h0 : {z | φ z = 0} = D.1)]
    exact (Metric.isClosed_closedBall.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_eq hφ continuous_const)).preimage continuous_subtype_val
  · refine disjoint_left.2 ?_
    rintro _ ⟨⟨-, hz⟩, z, hzD, rfl⟩ hz'
    rw [Subtype.val_injective.mem_set_image] at hz'
    exact hz (mem_image_of_mem _ (hd hD.1 hD'.1 hDD' ⟨hzD, hz'⟩))

/-- **Disjoint discs that span join the ideal vertices of every product disc.** -/
theorem reachable_of_spans (hE : E.Finite) (hd : E.Pairwise AreDisjoint) (h : Spans E)
    (huv : (discGraph Q).Adj u v) : (edgeGraph E).Reachable u v := by
  have : Finite IdealVertex := .of_surjective _ Q.edge_surjective
  obtain ⟨D₀, hD₀⟩ := exists_joins_of_adj hne e huv
  obtain ⟨-, d, -, rfl, -, -, -, hFG⟩ := huv
  have hD := (runsIn_of_joins hne hD₀ ⟨d, rfl, rfl, rfl⟩).2.2
  refine (iff_of_laminar (p := (edgeGraph E).Reachable (Q.edge d)) (s := side)
    (T := (hE.subset (sep_subset E fun D => RunsIn D (Q.vert d) ∧
      RunsIn D (Q.vert (Q.flip d)))).toFinset) ?_ ?_ ?_ (jumpsAt_side hne hD₀)).1 .rfl
  · simp only [Finite.mem_toFinset]
    exact fun D hD D' hD' hDD' => exists_forall_ne (hd hD.1 hD'.1 hDD')
  · simp only [Finite.mem_toFinset]
    intro D hD
    obtain ⟨u, v, huv, h⟩ := D.isProductCurve.exists_ne_joins
    have hadj : (edgeGraph E).Adj u v := edgeGraph_adj.2 ⟨⟨D, hD.1, h⟩, huv⟩
    exact ⟨u, v, jumpsAt_side hne h, fun hr => hr.trans hadj.reachable,
      fun hr => hr.trans hadj.symm.reachable⟩
  · simp only [Finite.mem_toFinset]
    intro W W' hWW'
    have hW (W : WhiteFace) := (isConnected_openFace (medialMap Q) (.inl W)).nonempty.some_mem
    have hvp (W : WhiteFace) : whitePoint e W ∉ vertexPoints e := fun h =>
      draw_notMem D₀ (hW W) (Or.inl h)
    have hx := mem_connectedComponentIn_cut hE hd (hvp W) (hvp W') fun D hD hD' =>
      whitePoint_mem_of_side_eq (hWW' D ⟨hD, hD'⟩)
    have hmem {W : WhiteFace} {x : Ball} (h : whitePoint e W ∈ connectedComponentIn
        (cut E (Q.vert d) (Q.vert (Q.flip d))) x) :
        whitePoint e W ∈ draw e '' freeSides E (Q.vert d) (Q.vert (Q.flip d)) x :=
      ⟨_, ⟨h, fun h => h.elim (disjoint_left.1 (disjoint_openFace _ Sum.inl_ne_inr) (hW W))
        (disjoint_left.1 (disjoint_openFace _ Sum.inl_ne_inr) (hW W))⟩, rfl⟩
    have hxc := connectedComponentIn_nonempty_iff.1 ⟨_, hx⟩
    have hxm := hmem (mem_connectedComponentIn hxc)
    refine side_eq_of_subset (isPreconnected_image_draw (((h _ _ hFG _ hxc).resolve_left
      fun h => ?_).isPreconnected)) ?_ hxm (hmem hx)
    · rw [h, image_empty] at hxm
      exact hxm
    · rintro _ ⟨b, hb, rfl⟩ hbD
      exact disjoint_left.1 hD hbD (freeSides_subset E _ _ _ hb)

end FurtherNotions.SpanningDiscs

namespace FurtherTheory.IdealPolyhedron

open FurtherNotions.SpanningDiscs

variable {IdealEdge ShadedFace IdealVertex WhiteFace : Type*} [Finite IdealEdge]
  {Q : CombinatorialMapB IdealEdge ShadedFace IdealVertex WhiteFace} {e : Drawing (medialMap Q)}
  {E : Set (ProductDisc e)} (hne : ∀ d, Q.vert d ≠ Q.vert (Q.flip d)) (hE : E.Finite)
  (hd : E.Pairwise AreDisjoint)
include hne hE hd

/-- **A finite family of disjoint discs spans** when its edges join the ideal vertices of every
product disc. -/
theorem spans_iff : Spans E ↔ ∀ u v, (discGraph Q).Adj u v → (edgeGraph E).Reachable u v :=
  ⟨fun h _ _ => reachable_of_spans hne hE hd h, spans_of_reachable hne⟩

/-- **A finite family of disjoint discs spans** when every product disc compresses into it. -/
theorem spans_iff_forall_compressesInto : Spans E ↔ ∀ D, CompressesInto E D := by
  rw [spans_iff hne hE hd]
  constructor
  · intro h D
    obtain ⟨u, v, -, hD⟩ := D.isProductCurve.exists_ne_joins
    exact (compressesInto_iff hne hD).2 (h u v (adj_of_joins hne hD))
  · intro h u v huv
    obtain ⟨D, hD⟩ := exists_joins_of_adj hne e huv
    exact (compressesInto_iff hne hD).1 (h D)

end FurtherTheory.IdealPolyhedron
