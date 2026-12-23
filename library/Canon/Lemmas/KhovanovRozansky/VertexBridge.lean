import Canon.Lemmas.KhovanovRozansky.MirrorState
import Canon.Lemmas.KhovanovRozansky.ResolutionCircles
import Canon.Lemmas.KhovanovRozansky.VertexGraph
import Canon.Lemmas.KhovanovRozansky.ClosedGraphLabel
import Canon.Lemmas.KhovanovRozansky.LabelEdge
import Canon.Lemmas.KhovanovRozansky.PlanarMarks
import Canon.Lemmas.KhovanovRozansky.ResolutionPlanar

/-!
# The factorization at a vertex of the cube of a link diagram and the circles of a state

Let `D` be an oriented link diagram, marked once on every arc between two crossings.  At a
vertex `s` of its cube of resolutions every crossing is replaced by a wide edge or by two arcs,
and this gives a closed graph on the marks (`KhovanovRozansky.vertexClosedGraph`).  The circles
left when its wide edges are deleted are the circles through crossings of the state `s` of the
mirror image of `D` (`KhovanovRozansky.circleOf_markEdge_eq_iff`).  So, for `n = 2`, the results
on closed graphs give flags for the pairs of the factorization at the vertex such that the
chosen elements form a regular sequence in some order, generate the kernel of the label model of
the circles of the state, and select basis elements whose degrees add up to the number that the
grading of Khovanov homology needs (`KhovanovRozansky.exists_flags_vertex`).
-/

namespace KhovanovRozansky

open complex MatrixFactorization MatrixFactorization.GradedFactorization

variable (D : Diagram.PD) (o : D.Orientation)

/-- The four marks `x₁`, `x₂`, `x₃`, `x₄` next to a crossing of an oriented link diagram with
one mark on every arc between two crossings, as a family. -/
def vertexMarks (c : D.Crossing) :
    Fin 4 → (Marking.minimal (TangleB.PD.ofLinkCode D)).Mark (linkOrientation D o) :=
  ![(crossingMarks (TangleB.PD.ofLinkCode D) (linkOrientation D o) (Marking.minimal _) c).1,
    (crossingMarks (TangleB.PD.ofLinkCode D) (linkOrientation D o) (Marking.minimal _) c).2.1,
    (crossingMarks (TangleB.PD.ofLinkCode D) (linkOrientation D o) (Marking.minimal _) c).2.2.1,
    (crossingMarks (TangleB.PD.ofLinkCode D) (linkOrientation D o) (Marking.minimal _) c).2.2.2]

/-- The arcs on which the four marks next to a crossing lie: those of the two ends at which the
strands leave the crossing, then those of the two ends at which they arrive. -/
theorem markEdge_vertexMarks (c : D.Crossing) :
    markEdge D o (vertexMarks D o c 0) = D.mirror.edgeOf (c, linkOutIndex D o c + 1) ∧
    markEdge D o (vertexMarks D o c 1) = D.mirror.edgeOf (c, linkOutIndex D o c) ∧
    markEdge D o (vertexMarks D o c 2) = D.mirror.edgeOf (c, linkOutIndex D o c + 3) ∧
    markEdge D o (vertexMarks D o c 3) = D.mirror.edgeOf (c, linkOutIndex D o c + 2) :=
  ⟨markEdge_nearMark D o c _, markEdge_nearMark D o c _, markEdge_nearMark D o c _,
    markEdge_nearMark D o c _⟩

/-- An element of `ℤ/4` is not its successor. -/
theorem succ_ne_self_zmod_four : ∀ j : ZMod 4, j + 1 ≠ j := by
  decide

/-- In `ℤ/4`, adding `2` and adding `3` give different results. -/
theorem add_two_ne_add_three_zmod_four : ∀ j : ZMod 4, j + 2 ≠ j + 3 := by
  decide

/-- The marks next to the ends at which the orientation takes the value `b`, two at each
crossing, are pairwise different and are all the marks. -/
theorem nodup_and_mem_marks_of_out (b : Bool) (i₁ i₂ : D.Crossing → ZMod 4)
    (y₁ y₂ : D.Crossing →
      (Marking.minimal (TangleB.PD.ofLinkCode D)).Mark (linkOrientation D o))
    (h : ∀ c i, o.out (c, i) = b ↔ i = i₁ c ∨ i = i₂ c) (hne : ∀ c, i₁ c ≠ i₂ c)
    (h₁ : ∀ c, markEdge D o (y₁ c) = D.mirror.edgeOf (c, i₁ c))
    (h₂ : ∀ c, markEdge D o (y₂ c) = D.mirror.edgeOf (c, i₂ c)) :
    ((List.finRange D.numCrossings).flatMap fun c => [y₁ c, y₂ c]).Nodup ∧
      ∀ m, m ∈ (List.finRange D.numCrossings).flatMap fun c => [y₁ c, y₂ c] := by
  have e : ((List.finRange D.numCrossings).flatMap fun c => [y₁ c, y₂ c]).map (markEdge D o)
      = ((List.finRange D.numCrossings).flatMap fun c =>
          [Quotient.mk D.edgeSetoid (c, i₁ c), Quotient.mk D.edgeSetoid (c, i₂ c)]).map
            fun q => (Sum.inl q : D.mirror.Edge) := by
    refine List.map_flatMap.trans
      (Eq.trans (List.flatMap_congr fun c _ => ?_) List.map_flatMap.symm)
    show [markEdge D o (y₁ c), markEdge D o (y₂ c)] = _
    rw [h₁, h₂]
    rfl
  refine ⟨List.Nodup.of_map (markEdge D o) ?_, fun m => ?_⟩
  · rw [e]
    exact (nodup_linkArcs_of_out D o b i₁ i₂ h hne).map fun _ _ h => Sum.inl.inj h
  · rw [← List.mem_map_of_injective (markEdge_injective D o), e]
    obtain ⟨d, hd⟩ := exists_markEdge_eq_edgeOf D o m
    rw [hd]
    exact List.mem_map.2 ⟨_, mem_linkArcs_of_out D o b i₁ i₂ h (Quotient.mk D.edgeSetoid d), rfl⟩

/-- The wide edges and arcs that replace the crossings of an oriented link diagram with one mark
on every arc between two crossings, a wide edge where `W` holds and the two arcs of the oriented
resolution elsewhere, are those of a planar graph: named by the arcs of the diagram on which the
marks lie, they are the wide edges and arcs of a resolution of the diagram. -/
theorem isPlanar_vertex (W : Fin D.numCrossings → Bool) :
    IsPlanar (vertexWide (vertexMarks D o) W) (vertexArcs (vertexMarks D o) W) := by
  rw [← isPlanar_map_iff (markEdge_injective D o)]
  have hx : ∀ c, (markEdge D o ∘ vertexMarks D o c)
      = ![D.mirror.edgeOf (c, linkOutIndex D o c + 1), D.mirror.edgeOf (c, linkOutIndex D o c),
        D.mirror.edgeOf (c, linkOutIndex D o c + 3), D.mirror.edgeOf (c, linkOutIndex D o c + 2)] := by
    intro c
    obtain ⟨h0, h1, h2, h3⟩ := markEdge_vertexMarks D o c
    funext k
    fin_cases k
    exacts [h0, h1, h2, h3]
  refine isPlanar_of_code (D := D.mirror) (r := linkOutIndex D o) (s := W)
    ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ (out_iff_linkOutIndex D o) (fun t => ?_)
    (fun c hc => ?_) (fun p hp => ?_) ?_
  · rw [vertexWide, List.map_map, List.mem_map]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c, (List.mem_filter.1 hc).2, hx c⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c, List.mem_filter.2 ⟨List.mem_finRange c, hc⟩, hx c⟩
  · obtain ⟨h0, h1, h2, h3⟩ := markEdge_vertexMarks D o c
    have hmem : ∀ p ∈ [(vertexMarks D o c 0, vertexMarks D o c 3),
        (vertexMarks D o c 1, vertexMarks D o c 2)], p ∈ vertexArcs (vertexMarks D o) W :=
      fun p hp => List.mem_flatMap.2 ⟨c, List.mem_filter.2 ⟨List.mem_finRange c, by simp [hc]⟩, hp⟩
    constructor
    · rw [← h0, ← h3]
      exact List.mem_map.2 ⟨_, hmem _ (List.mem_cons_self ..), rfl⟩
    · rw [← h1, ← h2]
      exact List.mem_map.2 ⟨_, hmem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), rfl⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨c, hc, hqc⟩ := List.mem_flatMap.1 hq
    obtain ⟨h0, h1, h2, h3⟩ := markEdge_vertexMarks D o c
    refine Or.inl ⟨c, by simpa using (List.mem_filter.1 hc).2, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqc
    rcases hqc with rfl | rfl
    · exact Or.inl (Prod.ext h0 h3)
    · exact Or.inr (Prod.ext h1 h2)
  · rw [vertexWide, List.length_map, List.length_map, ← List.toFinset_card_of_nodup
      ((List.nodup_finRange _).filter _), List.toFinset_filter, List.toFinset_finRange]
    rfl

/-- The closed graph at the vertex `s` of the cube of resolutions of an oriented link diagram
with one mark on every arc between two crossings: a crossing is replaced by a wide edge when the
coordinate of `s` is the sign of the crossing, in the convention of Khovanov and Rozansky, and
by the two arcs of its oriented resolution otherwise.  The components of the diagram without
crossings are its loops without marks. -/
def vertexClosedGraph (s : Fin D.numCrossings → Bool) :
    ClosedGraph ((Marking.minimal (TangleB.PD.ofLinkCode D)).Mark (linkOrientation D o)) :=
  ClosedGraph.mk
    (vertexWide (vertexMarks D o) fun c =>
      isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == s c)
    (vertexArcs (vertexMarks D o) fun c =>
      isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == s c) D.loops
    ((perm_headMarks_vertex _ _).nodup_iff.2 (nodup_and_mem_marks_of_out D o true _ _ _ _
      (out_iff_linkOutIndex D o) (fun _ => succ_ne_self_zmod_four _)
      (fun c => (markEdge_vertexMarks D o c).1)
      fun c => (markEdge_vertexMarks D o c).2.1).1)
    (fun m => (perm_headMarks_vertex _ _).mem_iff.2 ((nodup_and_mem_marks_of_out D o true _ _ _ _
      (out_iff_linkOutIndex D o) (fun _ => succ_ne_self_zmod_four _)
      (fun c => (markEdge_vertexMarks D o c).1)
      fun c => (markEdge_vertexMarks D o c).2.1).2 m))
    ((perm_tailMarks_vertex _ _).nodup_iff.2 (nodup_and_mem_marks_of_out D o false _ _ _ _
      (out_eq_false_iff_linkOutIndex D o) (fun _ => add_two_ne_add_three_zmod_four _)
      (fun c => (markEdge_vertexMarks D o c).2.2.2)
      fun c => (markEdge_vertexMarks D o c).2.2.1).1)
    (fun m => (perm_tailMarks_vertex _ _).mem_iff.2 ((nodup_and_mem_marks_of_out D o false _ _ _ _
      (out_eq_false_iff_linkOutIndex D o) (fun _ => add_two_ne_add_three_zmod_four _)
      (fun c => (markEdge_vertexMarks D o c).2.2.2)
      fun c => (markEdge_vertexMarks D o c).2.2.1).2 m))
    (isPlanar_vertex D o _)

/-- The two ends of an arc carry the same mark. -/
theorem nearMark_minimal_edge (d : D.Dart) :
    (Marking.minimal (TangleB.PD.ofLinkCode D)).nearMark (linkOrientation D o)
        (Sum.inl (D.edge d))
      = (Marking.minimal (TangleB.PD.ofLinkCode D)).nearMark (linkOrientation D o) (Sum.inl d) :=
  markEdge_injective D o ((markEdge_nearMark D o (D.edge d).1 (D.edge d).2).trans
    ((mirror_edgeOf_edge D d).trans (markEdge_nearMark D o d.1 d.2).symm))

/-- Two ends of the strands at a crossing that the smoothing of a state of the mirror image
joins carry marks that are joined, in one direction or the other, when the wide edges of the
graph at the vertex are deleted. -/
theorem eqvGen_joined_nearMark_smooth (s : D.mirror.State) (d : D.Dart) :
    Relation.EqvGen (vertexClosedGraph D o s).Joined
      ((Marking.minimal (TangleB.PD.ofLinkCode D)).nearMark (linkOrientation D o) (Sum.inl d))
      ((Marking.minimal (TangleB.PD.ofLinkCode D)).nearMark (linkOrientation D o)
        (Sum.inl (D.mirror.smooth s d))) := by
  obtain ⟨c, i⟩ := d
  have hi : i = linkOutIndex D o c ∨ i = linkOutIndex D o c + 1 ∨ i = linkOutIndex D o c + 2 ∨
      i = linkOutIndex D o c + 3 := by
    generalize linkOutIndex D o c = j
    revert i j
    decide
  have hs' : ∀ c : D.Crossing, s c = (D.mirror.isOver (c, linkOutIndex D o c)
      == (isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == s c)) := by
    intro c
    rw [isPositive_eq_mirror_isOver, outIndex_linkOrientation]
    cases D.mirror.isOver (c, linkOutIndex D o c) <;> cases s c <;> rfl
  have hs : s = resolutionState D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ fun c =>
      isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == s c :=
    funext hs'
  have key : ∀ d₁ d₂ : D.Dart, D.mirror.smooth s d₁ = d₂ →
      Relation.EqvGen (vertexClosedGraph D o s).Joined
        ((Marking.minimal (TangleB.PD.ofLinkCode D)).nearMark (linkOrientation D o) (Sum.inl d₁))
        ((Marking.minimal (TangleB.PD.ofLinkCode D)).nearMark (linkOrientation D o)
          (Sum.inl d₂)) →
      Relation.EqvGen (vertexClosedGraph D o s).Joined
        ((Marking.minimal (TangleB.PD.ofLinkCode D)).nearMark (linkOrientation D o) (Sum.inl d₁))
        ((Marking.minimal (TangleB.PD.ofLinkCode D)).nearMark (linkOrientation D o)
          (Sum.inl (D.mirror.smooth s d₁))) := by
    intro d₁ d₂ h h'
    subst h
    exact h'
  have hj := fun m m' => (vertexClosedGraph D o s).joined_iff_of_vertex
    (x := vertexMarks D o) (W := fun c =>
      isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == s c) rfl rfl m m'
  cases hW : isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == s c
  · obtain ⟨h0, h3, h1, h2⟩ := smooth_resolutionState_of_false D.mirror
      ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ (s := fun c =>
        isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == s c) (c := c) hW
    rw [← hs] at h0 h1 h2 h3
    have r₁ := (hj _ _).2 ⟨c, Or.inr ⟨hW, Or.inl ⟨rfl, rfl⟩⟩⟩
    have r₂ := (hj _ _).2 ⟨c, Or.inr ⟨hW, Or.inr ⟨rfl, rfl⟩⟩⟩
    rcases hi with rfl | rfl | rfl | rfl
    · exact key _ _ h0 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ r₂))
    · exact key _ _ h1 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ r₁))
    · exact key _ _ h2 (Relation.EqvGen.rel _ _ r₁)
    · exact key _ _ h3 (Relation.EqvGen.rel _ _ r₂)
  · obtain ⟨h0, h1, h2, h3⟩ := smooth_resolutionState_of_true D.mirror
      ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ (s := fun c =>
        isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == s c) (c := c) hW
    rw [← hs] at h0 h1 h2 h3
    have r₁ := (hj _ _).2 ⟨c, Or.inl ⟨hW, Or.inl ⟨rfl, rfl⟩⟩⟩
    have r₂ := (hj _ _).2 ⟨c, Or.inl ⟨hW, Or.inr ⟨rfl, rfl⟩⟩⟩
    rcases hi with rfl | rfl | rfl | rfl
    · exact key _ _ h0 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ r₁))
    · exact key _ _ h1 (Relation.EqvGen.rel _ _ r₁)
    · exact key _ _ h2 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ r₂))
    · exact key _ _ h3 (Relation.EqvGen.rel _ _ r₂)

/-- Two marks lie on one circle of a state of the mirror image exactly when they are joined to
one another when the wide edges of the graph at the vertex are deleted. -/
theorem circleOf_markEdge_eq_iff (s : D.mirror.State)
    (m m' : (Marking.minimal (TangleB.PD.ofLinkCode D)).Mark (linkOrientation D o)) :
    D.mirror.circleOf s (markEdge D o m) = D.mirror.circleOf s (markEdge D o m') ↔
      Relation.EqvGen (vertexClosedGraph D o s).Joined m m' := by
  constructor
  · obtain ⟨d, hd⟩ := exists_markEdge_eq_edgeOf D o m
    obtain ⟨d', hd'⟩ := exists_markEdge_eq_edgeOf D o m'
    have hm : m = (Marking.minimal (TangleB.PD.ofLinkCode D)).nearMark (linkOrientation D o)
        (Sum.inl d) :=
      markEdge_injective D o (hd.trans (markEdge_nearMark D o d.1 d.2).symm)
    have hm' : m' = (Marking.minimal (TangleB.PD.ofLinkCode D)).nearMark (linkOrientation D o)
        (Sum.inl d') :=
      markEdge_injective D o (hd'.trans (markEdge_nearMark D o d'.1 d'.2).symm)
    rw [hd, hd', hm, hm']
    intro h
    have h' : StateCircles.circleSetoid D.mirror.edge (D.mirror.smooth s) d d' :=
      (D.mirror.dartCircle_eq_iff_circleSetoid s d d').1 h
    clear hd hd' hm hm' h
    induction h' with
    | rel d d' hdd' =>
      rcases hdd' with rfl | rfl
      · exact Eq.subst (motive := fun z => Relation.EqvGen _ _ z) (nearMark_minimal_edge D o d).symm
          (Relation.EqvGen.refl _)
      · exact eqvGen_joined_nearMark_smooth D o s d
    | refl d => exact Relation.EqvGen.refl _
    | symm d d' _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans d d' d'' _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel m m' hmm' =>
      obtain ⟨c, ⟨hW, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hW, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ :=
        ((vertexClosedGraph D o s).joined_iff_of_vertex (x := vertexMarks D o) (W := fun c =>
          isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == s c) rfl rfl m m').1 hmm'
      · exact ((circleOf_markEdge_crossingMarks D o s c).1 hW).1
      · exact ((circleOf_markEdge_crossingMarks D o s c).1 hW).2
      · exact ((circleOf_markEdge_crossingMarks D o s c).2 hW).1.symm
      · exact ((circleOf_markEdge_crossingMarks D o s c).2 hW).2.symm
    | refl m => rfl
    | symm m m' _ ih => exact ih.symm
    | trans m m' m'' _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The circles of a state of the mirror image are the circles left when the wide edges of the
graph at the vertex are deleted, together with the components without crossings. -/
theorem card_circle_mirror (s : D.mirror.State) :
    Fintype.card (D.mirror.Circle s)
      = Nat.card (Quot (vertexClosedGraph D o s).Joined) + D.loops := by
  have := (vertexClosedGraph D o s).finite
  have e : Nat.card (Quot (vertexClosedGraph D o s).Joined ⊕ Fin D.loops)
      = Nat.card (D.mirror.Circle s) := by
    refine Nat.card_congr (Equiv.ofBijective (Sum.elim
      (Quot.lift (fun m => D.mirror.circleOf s (markEdge D o m)) fun a b h =>
        (circleOf_markEdge_eq_iff D o s a b).2 (Relation.EqvGen.rel _ _ h))
      (D.mirror.loopCircle s)) ⟨?_, ?_⟩)
    · rintro (⟨⟨m⟩⟩ | l) (⟨⟨m'⟩⟩ | l') h
      · exact congrArg Sum.inl (Quot.eqvGen_sound ((circleOf_markEdge_eq_iff D o s m m').1 h))
      · obtain ⟨d, hd⟩ := exists_markEdge_eq_edgeOf D o m
        have h' : D.mirror.circleOf s (markEdge D o m) = D.mirror.loopCircle s l' := h
        rw [hd] at h'
        exact absurd h' (D.mirror.dartCircle_ne_loopCircle s d l')
      · obtain ⟨d, hd⟩ := exists_markEdge_eq_edgeOf D o m'
        have h' : D.mirror.loopCircle s l = D.mirror.circleOf s (markEdge D o m') := h
        rw [hd] at h'
        exact absurd h'.symm (D.mirror.dartCircle_ne_loopCircle s d l)
      · exact congrArg Sum.inr (D.mirror.loopCircle_injective s h)
    · intro C
      rcases D.mirror.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
      · exact ⟨Sum.inl (Quot.mk _ ((Marking.minimal (TangleB.PD.ofLinkCode D)).nearMark
          (linkOrientation D o) (Sum.inl d))),
          congrArg (D.mirror.circleOf s) (markEdge_nearMark D o d.1 d.2)⟩
      · exact ⟨Sum.inr l, rfl⟩
  rw [← Nat.card_eq_fintype_card, ← e, Nat.card_sum, Nat.card_fin]

/-- For every state `s` there are flags `f₁`, `f₂` such that
(a) the chosen elements of the pairs of the vertex `s` form a regular sequence in some order;
(b) the ideal they generate is the kernel of the label model of the circles of the state `s` of
the mirror image, with the signs `η`;
(c) the degrees of the selected basis elements of the terms of the crossings add up to
`#loops - #circles(s) - |s| - #positive + 2 #negative`, signs in the convention of Khovanov and
Rozansky. -/
theorem exists_flags_vertex (η : D.mirror.Edge → ℚ) (hη : ∀ e, η e * η e = 1)
    (hηc : ∀ c : D.Crossing,
      η (markEdge D o (crossingMarks (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal _) c).2.2.2)
        = η (markEdge D o (crossingMarks (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal _) c).1) ∧
      η (markEdge D o (crossingMarks (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal _) c).2.1)
        = -η (markEdge D o (crossingMarks (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal _) c).1) ∧
      η (markEdge D o (crossingMarks (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal _) c).2.2.1)
        = -η (markEdge D o (crossingMarks (TangleB.PD.ofLinkCode D)
          (linkOrientation D o) (Marking.minimal _) c).1))
    (s : D.mirror.State) :
    ∃ f₁ f₂ : Fin D.numCrossings → Bool,
      (∃ l', (vertexPairs 2 (TangleB.PD.ofLinkCode D) (linkOrientation D o)
          (Marking.minimal _) s f₁ f₂).Perm l' ∧
        RingTheory.Sequence.IsWeaklyRegular (MvPolynomial ((Marking.minimal
          (TangleB.PD.ofLinkCode D)).Mark (linkOrientation D o)) ℚ) (l'.map Kos.chosen)) ∧
      (∀ P : MvPolynomial ((Marking.minimal (TangleB.PD.ofLinkCode D)).Mark
          (linkOrientation D o)) ℚ,
        P ∈ Ideal.ofList ((vertexPairs 2 (TangleB.PD.ofLinkCode D) (linkOrientation D o)
            (Marking.minimal _) s f₁ f₂).map Kos.chosen) ↔
          labelCoeff (labelHom (D.mirror.circleOf s) η
            (MvPolynomial.rename (markEdge D o) P)) = 0) ∧
      (∑ c : Fin D.numCrossings, crossingGenDeg 2
          (isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c) (s c)
          (twoStepSel (f₁ c) (f₂ c))
        = (D.loops : ℤ) - (Fintype.card (D.mirror.Circle s) : ℤ)
          - ((Finset.univ.filter fun c : D.mirror.Crossing => s c = true).card : ℤ)
          - ((Finset.univ.filter fun c : Fin D.numCrossings =>
              isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = true).card : ℤ)
          + 2 * ((Finset.univ.filter fun c : Fin D.numCrossings =>
              isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c = false).card : ℤ)) := by
  have hperm : (vertexPairs 2 (TangleB.PD.ofLinkCode D) (linkOrientation D o) (Marking.minimal _) s
      (fun c => bif isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == s c then
        (vertexClosedGraph D o s).isClosing (Sum.inl (vertexMarks D o c))
        else (vertexClosedGraph D o s).isClosing
          (Sum.inr (vertexMarks D o c 0, vertexMarks D o c 3)))
      (fun c => bif isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == s c then true
        else (vertexClosedGraph D o s).isClosing
          (Sum.inr (vertexMarks D o c 1, vertexMarks D o c 2)))).Perm
      (vertexClosedGraph D o s).closingPairs := by
    unfold vertexPairs
    rw [List.ofFn_eq_map, ← List.flatMap_def]
    exact perm_flatMap_crossingPair_koszulPairs 2 (vertexMarks D o)
      (fun c => isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == s c)
      (fun t => (vertexClosedGraph D o s).isClosing (Sum.inl t)) (fun _ => true)
      fun a => (vertexClosedGraph D o s).isClosing (Sum.inr a)
  refine ⟨fun c => bif isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == s c then
      (vertexClosedGraph D o s).isClosing (Sum.inl (vertexMarks D o c))
      else (vertexClosedGraph D o s).isClosing
        (Sum.inr (vertexMarks D o c 0, vertexMarks D o c 3)),
    fun c => bif isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == s c then true
      else (vertexClosedGraph D o s).isClosing
        (Sum.inr (vertexMarks D o c 1, vertexMarks D o c 2)), ?_, fun P => ?_, ?_⟩
  · obtain ⟨l', h₁, h₂⟩ := (vertexClosedGraph D o s).exists_perm_isWeaklyRegular_closingPairs
    exact ⟨l', hperm.trans h₁, h₂⟩
  · have hne : ∀ m, η (markEdge D o m) ≠ 0 := fun m h0 => by
      have := hη (markEdge D o m)
      rw [h0, mul_zero] at this
      exact zero_ne_one this
    rw [show Ideal.ofList (List.map Kos.chosen _)
        = Ideal.ofList ((vertexClosedGraph D o s).closingPairs.map Kos.chosen) from
      congrArg Ideal.span (Set.ext fun _ => (hperm.map _).mem_iff),
      (vertexClosedGraph D o s).mem_ofList_closingPairs_iff
        (fun m => D.mirror.circleOf s (markEdge D o m)) (fun m => η (markEdge D o m))
        (circleOf_markEdge_eq_iff D o s) hne ?_ ?_ P, labelHom_rename]
    · rfl
    · intro a ha
      obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 (show a ∈ vertexArcs (vertexMarks D o) _ from ha)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      obtain ⟨h₄, h₂, h₃⟩ := hηc c
      rcases hc with rfl | rfl
      · exact h₄.symm
      · exact h₂.trans h₃.symm
    · intro t ht
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 (show t ∈ vertexWide (vertexMarks D o) _ from ht)
      obtain ⟨h₄, h₂, h₃⟩ := hηc c
      constructor
      · exact (congrArg (η (markEdge D o (vertexMarks D o c 0)) + ·) h₂).trans (add_neg_cancel _)
      · exact (congrArg₂ (· + ·) h₃ h₄).trans (neg_add_cancel _)
  · have h₁ := sum_crossingGenDeg_two (n := D.numCrossings)
      (fun c => isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c) s
      (fun c => (vertexClosedGraph D o s).isClosing (Sum.inl (vertexMarks D o c)))
      (fun c => (vertexClosedGraph D o s).isClosing
        (Sum.inr (vertexMarks D o c 0, vertexMarks D o c 3)))
      (fun c => (vertexClosedGraph D o s).isClosing
        (Sum.inr (vertexMarks D o c 1, vertexMarks D o c 2)))
    have h₂ := (vertexClosedGraph D o s).natCard_quot_joined_of_vertex (x := vertexMarks D o)
      (W := fun c => isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c == s c) rfl rfl
    rw [← h₂] at h₁
    refine h₁.trans ?_
    rw [card_circle_mirror D o s, Nat.cast_add]
    have e : ∀ A B C C' N L : ℤ, C = C' →
        2 * A - B - C - N = L - (N + L) - C' - B + 2 * A := by
      intro A B C C' N L h
      rw [h]
      ring
    exact e _ _ _ _ _ _ rfl

end KhovanovRozansky
