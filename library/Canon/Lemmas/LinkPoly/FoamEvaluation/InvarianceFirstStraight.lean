/-
A curl pulled straight inside its quadrilateral.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstFrame
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstLocal

/-!
# The diagram without the curl

In place of the loop of a curl and the two segments of its crossing the strand is drawn along
three pieces of the ladder there.  The segments stay segments of a drawn diagram, which is the
straightening of the curl and corresponds to every diagram that is the given one without it.

* `GlFoam.DrawnDiagram.uncurl`: this diagram.
* `GlFoam.DrawnDiagram.CurlMatch.exists_straightening`: it straightens the curl and corresponds
  to the diagram without it.
-/

namespace GlFoam

open Function Set

namespace DrawnDiagram

/-- The first segment of a crossing that is reached along plain segments ends the arc. -/
theorem arcEnd_eq_of_iterate {D : DrawnDiagram} {x y : Fin D.numCrossings × Bool} {n : ℕ}
    (h : D.succEdge^[n + 1] (D.strand x) = D.strand y)
    (hp : ∀ j < n, D.IsPlain (D.succEdge^[j + 1] (D.strand x))) : D.arcEnd x = y := by
  have hn : D.arcLength x = n := by
    rcases Nat.lt_trichotomy (D.arcLength x) n with hlt | heq | hgt
    · exact absurd (hp _ hlt) (D.strand_arcEnd x ▸ D.not_isPlain_strand _)
    · exact heq
    · exact absurd (h ▸ D.isPlain_iterate hgt) (D.not_isPlain_strand _)
  exact D.strand_injective ((D.strand_arcEnd x).trans (hn.symm ▸ h))

/-- The colour is the same all along an arc. -/
theorem colour_succEdge (D : DrawnDiagram) (e : Fin D.numEdges) :
    D.colour (D.succEdge e) = D.colour e :=
  D.colour_next e _ (D.tail_succEdge e)

/-- The three pieces of a smoothed crossing along which a strand goes past a loop on the side
`l`. -/
def passPiece : Bool → Fin 3 → Fin 8
  | true => ![1, 3, 6]
  | false => ![0, 2, 7]

/-- They follow each other. -/
theorem passPiece_chain : ∀ l, Injective (passPiece l) ∧
    ladderTarget (passPiece l 0) = ladderSource (passPiece l 1) ∧
    ladderTarget (passPiece l 1) = ladderSource (passPiece l 2) ∧
    Injective (ladderSource ∘ passPiece l) ∧ Injective (ladderTarget ∘ passPiece l) ∧
    (∀ i, i ≠ 0 → 4 ≤ ladderSource (passPiece l i)) ∧
    ∀ i, i ≠ 2 → 4 ≤ ladderTarget (passPiece l i) := by
  unfold Injective
  decide

variable (D : DrawnDiagram) (c : Fin D.numCrossings) (l : Bool)

/-- The segments of the loop: the two of the crossing and the plain ones between them. -/
def loopEdges : Set (Fin D.numEdges) :=
  insert (D.strand (c, l)) (range fun k => D.arcSegment ⟨(c, !l), k⟩)

/-- The segment by which the strand comes to the curl is on the loop. -/
theorem strand_mem_loopEdges_not : D.strand (c, !l) ∈ D.loopEdges c l :=
  .inr ⟨0, rfl⟩

/-- Both segments of the crossing are on the loop. -/
theorem strand_mem_loopEdges (b : Bool) : D.strand (c, b) ∈ D.loopEdges c l := by
  rcases Bool.eq_or_eq_not b l with rfl | rfl
  · exact .inl rfl
  · exact D.strand_mem_loopEdges_not c l

/-- The other segments of the loop are plain. -/
theorem isPlain_or_of_mem_loopEdges {e : Fin D.numEdges} (he : e ∈ D.loopEdges c l) :
    D.IsPlain e ∨ e = D.strand (c, l) ∨ e = D.strand (c, !l) := by
  rcases he with rfl | ⟨k, rfl⟩
  · exact .inr (.inl rfl)
  · by_cases hk : k.val = 0
    · exact .inr (.inr (by simp [arcSegment, hk]))
    · exact .inl ((D.isPlain_arcSegment_iff _).2 hk)

/-- The segments of other crossings are off the loop. -/
theorem strand_notMem_loopEdges {x : Fin D.numCrossings × Bool} (hx : x.1 ≠ c) :
    D.strand x ∉ D.loopEdges c l := by
  intro h
  rcases D.isPlain_or_of_mem_loopEdges c l h with h | h | h
  · exact D.not_isPlain_strand x h
  all_goals exact hx (congrArg Prod.fst (D.strand_injective h))

/-- A kept segment that is not plain is one of another crossing. -/
theorem exists_strand_of_notMem {e : Fin D.numEdges} (he : e ∉ D.loopEdges c l)
    (hp : ¬ D.IsPlain e) : ∃ x, x.1 ≠ c ∧ D.strand x = e := by
  obtain ⟨⟨d, b⟩, rfl⟩ := D.not_isPlain_iff.1 hp
  exact ⟨(d, b), fun h => he (by cases h; exact D.strand_mem_loopEdges _ l b), rfl⟩

section Loop

variable {D c l} (h : D.arcEnd (c, !l) = (c, l))

include h

/-- What follows a segment off the loop is off the loop too, or enters it. -/
theorem succEdge_loopEdges {e : Fin D.numEdges}
    (he : e = D.strand (c, l) ∨ e ∉ D.loopEdges c l)
    (hs : D.succEdge e ∈ D.loopEdges c l) : D.succEdge e = D.strand (c, !l) := by
  have hlast : D.succEdge (D.arcSegment ⟨(c, !l), Fin.last _⟩) = D.strand (c, l) := by
    rw [D.succEdge_arcSegment, dif_neg (by simp), h]
  have off : ∀ k, e ≠ D.arcSegment ⟨(c, !l), k⟩ := by
    rcases he with rfl | he
    · intro k hk
      by_cases hk0 : k.val = 0
      · simpa using congrArg Prod.snd (D.strand_injective (hk.trans (show _ = D.strand (c, !l) by
          simp [arcSegment, hk0])))
      · exact D.not_isPlain_strand (c, l) (hk ▸ (D.isPlain_arcSegment_iff _).2 hk0)
    · exact fun k hk => he (.inr ⟨k, hk.symm⟩)
  rcases hs with hs | ⟨⟨k, hk⟩, hs⟩
  · exact absurd (D.succEdge.injective (hs.trans hlast.symm)) (off _)
  · cases k with
    | zero => exact hs.symm
    | succ k =>
      refine absurd (D.succEdge.injective ?_) (off ⟨k, by omega⟩)
      rw [D.succEdge_arcSegment, dif_pos (show k < D.arcLength (c, !l) by omega)]
      exact hs.symm

/-- Both segments of the crossing have one colour. -/
theorem colour_loop : D.colour (D.strand (c, !l)) = D.colour (D.strand (c, l)) := by
  have key : ∀ n, D.colour (D.succEdge^[n] (D.strand (c, !l))) = D.colour (D.strand (c, !l)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', D.colour_succEdge, ih]
  rw [← h, D.strand_arcEnd]
  exact (key _).symm

end Loop

/-- The segments of the diagram without the curl: those off the loop and three new ones. -/
abbrev UncurlEdge : Type :=
  {e // e ∉ D.loopEdges c l} ⊕ Fin 3

/-- Where such a segment starts. -/
noncomputable def uncurlTail : D.UncurlEdge c l → ℝ × ℝ :=
  Sum.elim (fun e => D.tail e.1) fun i => D.node c (ladderSource (passPiece l i))

/-- Where it ends. -/
noncomputable def uncurlHead : D.UncurlEdge c l → ℝ × ℝ :=
  Sum.elim (fun e => D.head e.1) fun i => D.node c (ladderTarget (passPiece l i))

/-- Its colour. -/
noncomputable def uncurlColour : D.UncurlEdge c l → ℕ :=
  Sum.elim (fun e => D.colour e.1) fun _ => D.colour (D.strand (c, l))

/-- The new segments start and end the strand where the segments of the crossing did. -/
theorem node_passPiece : D.node c (ladderSource (passPiece l 0)) = D.tail (D.strand (c, !l)) ∧
    D.node c (ladderTarget (passPiece l 2)) = D.head (D.strand (c, l)) := by
  cases l <;> exact ⟨rfl, rfl⟩

/-- The segments start at different points. -/
theorem uncurlTail_injective : Injective (D.uncurlTail c l) := by
  obtain ⟨-, -, -, hs, -, hi, -⟩ := passPiece_chain l
  have key : ∀ (e : {e // e ∉ D.loopEdges c l}) i,
      D.tail e.1 ≠ D.node c (ladderSource (passPiece l i)) := by
    intro e i he
    by_cases hi0 : i = 0
    · subst hi0
      rw [(D.node_passPiece c l).1] at he
      exact e.2 (D.tail_injective he ▸ D.strand_mem_loopEdges_not c l)
    · exact (D.inner_ne_end c (hi i hi0) e.1).1 he.symm
  rintro (a | a) (b | b) hab
  · exact congrArg Sum.inl (Subtype.ext (D.tail_injective hab))
  · exact absurd hab (key a b)
  · exact absurd hab.symm (key b a)
  · exact congrArg Sum.inr (hs (D.node_injective c hab))

/-- They end at different points. -/
theorem uncurlHead_injective : Injective (D.uncurlHead c l) := by
  obtain ⟨-, -, -, -, ht, -, hi⟩ := passPiece_chain l
  have key : ∀ (e : {e // e ∉ D.loopEdges c l}) i,
      D.head e.1 ≠ D.node c (ladderTarget (passPiece l i)) := by
    intro e i he
    by_cases hi2 : i = 2
    · subst hi2
      rw [(D.node_passPiece c l).2] at he
      exact e.2 (D.head_injective he ▸ D.strand_mem_loopEdges c l l)
    · exact (D.inner_ne_end c (hi i hi2) e.1).2 he.symm
  rintro (a | a) (b | b) hab
  · exact congrArg Sum.inl (Subtype.ext (D.head_injective hab))
  · exact absurd hab (key a b)
  · exact absurd hab.symm (key b a)
  · exact congrArg Sum.inr (ht (D.node_injective c hab))

section Uncurl

variable {D c l} (h : D.arcEnd (c, !l) = (c, l))

include h

/-- Each segment is followed by one of the same colour. -/
theorem exists_uncurl_next (t : D.UncurlEdge c l) :
    ∃ t', D.uncurlTail c l t' = D.uncurlHead c l t ∧
    D.uncurlColour c l t' = D.uncurlColour c l t := by
  obtain ⟨-, h₀, h₁, -⟩ := passPiece_chain l
  have key : ∀ e, (e = D.strand (c, l) ∨ e ∉ D.loopEdges c l) →
      ∃ t', D.uncurlTail c l t' = D.head e ∧ D.uncurlColour c l t' = D.colour e := by
    intro e he
    by_cases hs : D.succEdge e ∈ D.loopEdges c l
    · have hu := succEdge_loopEdges h he hs
      refine ⟨.inr 0, ?_, ?_⟩
      · rw [← D.tail_succEdge e, hu]
        exact (D.node_passPiece c l).1
      · rw [← D.colour_succEdge e, hu]
        exact (colour_loop h).symm
    · exact ⟨.inl ⟨_, hs⟩, D.tail_succEdge e, D.colour_succEdge e⟩
  rcases t with e | i
  · exact key e.1 (.inr e.2)
  · fin_cases i
    · exact ⟨.inr 1, congrArg (D.node c) h₀.symm, rfl⟩
    · exact ⟨.inr 2, congrArg (D.node c) h₁.symm, rfl⟩
    · obtain ⟨t', ht, hc⟩ := key _ (.inl rfl)
      exact ⟨t', ht.trans (D.node_passPiece c l).2.symm, hc⟩

/-- Each segment follows one. -/
theorem exists_uncurl_prev (t : D.UncurlEdge c l) :
    ∃ t', D.uncurlHead c l t' = D.uncurlTail c l t := by
  choose f hf hc using exists_uncurl_next h
  have hinj : Injective f := fun a b hab => D.uncurlHead_injective c l
    ((hf a).symm.trans ((congrArg _ hab).trans (hf b)))
  obtain ⟨a, rfl⟩ := (Finite.injective_iff_surjective.1 hinj) t
  exact ⟨a, (hf a).symm⟩

end Uncurl

/-- The numbering of the segments of the diagram without the curl. -/
noncomputable def uncurlEdgeEquiv : Fin (Nat.card (D.UncurlEdge c l)) ≃ D.UncurlEdge c l :=
  (Finite.equivFin _).symm

/-- The numbering of the other crossings. -/
noncomputable def uncurlCrossingEquiv :
    Fin (Nat.card {d // d ∉ ({c} : Set (Fin D.numCrossings))}) ≃
      {d // d ∉ ({c} : Set (Fin D.numCrossings))} :=
  (Finite.equivFin _).symm

/-- The four corners of a crossing. -/
def cornerSet (d : Fin D.numCrossings) : Set (ℝ × ℝ) :=
  {D.tail (D.overEdge d), D.head (D.overEdge d), D.tail (D.underEdge d), D.head (D.underEdge d)}

/-- The segments of another crossing are off the loop. -/
theorem overEdge_notMem_loopEdges (d : {d // d ∉ ({c} : Set (Fin D.numCrossings))}) :
    D.overEdge d.1 ∉ D.loopEdges c l ∧ D.underEdge d.1 ∉ D.loopEdges c l := by
  have hd : ∀ b, D.strand (d.1, b) ∉ D.loopEdges c l := fun b =>
    D.strand_notMem_loopEdges c l (x := (d.1, b)) d.2
  rcases D.strands d.1 with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩
  · exact ⟨hl ▸ hd true, hr ▸ hd false⟩
  · exact ⟨hr ▸ hd false, hl ▸ hd true⟩

/-- A segment off the loop is none of the curl's crossing. -/
theorem ne_of_notMem_loopEdges {e : Fin D.numEdges} (he : e ∉ D.loopEdges c l) :
    e ≠ D.overEdge c ∧ e ≠ D.underEdge c := by
  have hd : ∀ b, D.strand (c, b) ≠ e := fun b h => he (h ▸ D.strand_mem_loopEdges c l b)
  rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩
  · exact ⟨fun h => hd true (hl.trans h.symm), fun h => hd false (hr.trans h.symm)⟩
  · exact ⟨fun h => hd false (hr.trans h.symm), fun h => hd true (hl.trans h.symm)⟩

/-- A piece of a ladder meets the corners in its ends. -/
theorem mem_ends_of_mem_cornerSet {i : Fin 8} {z : ℝ × ℝ} (hz : z ∈ D.cornerSet c)
    (hs : z ∈ segment ℝ (D.node c (ladderSource i)) (D.node c (ladderTarget i))) :
    z ∈ ({D.node c (ladderSource i), D.node c (ladderTarget i)} : Set (ℝ × ℝ)) := by
  obtain ⟨k, hk, rfl⟩ := D.exists_corner c hz
  exact ladder_corner (D.strands_cross c).1 (D.strands_cross c).2 hk hs

/-- A piece of a ladder lies in the quadrilateral. -/
theorem segment_node_subset (i : Fin 8) :
    segment ℝ (D.node c (ladderSource i)) (D.node c (ladderTarget i)) ⊆
      convexHull ℝ (D.cornerSet c) :=
  (convex_convexHull ℝ _).segment_subset (D.node_mem_hull c _) (D.node_mem_hull c _)

/-- Segments without a crossing in common meet at most in common ends. -/
theorem uncurl_meet (a b : D.UncurlEdge c l) (hab : a ≠ b)
    (hX : ∀ d : {d // d ∉ ({c} : Set (Fin D.numCrossings))},
      ¬(a = .inl ⟨D.overEdge d.1, (D.overEdge_notMem_loopEdges c l d).1⟩ ∧
        b = .inl ⟨D.underEdge d.1, (D.overEdge_notMem_loopEdges c l d).2⟩) ∧
      ¬(b = .inl ⟨D.overEdge d.1, (D.overEdge_notMem_loopEdges c l d).1⟩ ∧
        a = .inl ⟨D.underEdge d.1, (D.overEdge_notMem_loopEdges c l d).2⟩)) :
    segment ℝ (D.uncurlTail c l a) (D.uncurlHead c l a) ∩
        segment ℝ (D.uncurlTail c l b) (D.uncurlHead c l b) ⊆
      ({D.uncurlTail c l a, D.uncurlHead c l a} : Set (ℝ × ℝ)) ∩
        {D.uncurlTail c l b, D.uncurlHead c l b} := by
  have mixed : ∀ (e : {e // e ∉ D.loopEdges c l}) (i : Fin 3),
      segment ℝ (D.tail e.1) (D.head e.1) ∩
          segment ℝ (D.node c (ladderSource (passPiece l i)))
            (D.node c (ladderTarget (passPiece l i))) ⊆
        ({D.tail e.1, D.head e.1} : Set (ℝ × ℝ)) ∩
          {D.node c (ladderSource (passPiece l i)), D.node c (ladderTarget (passPiece l i))} := by
    rintro e i z ⟨hz, hz'⟩
    obtain ⟨hn, hn'⟩ := D.ne_of_notMem_loopEdges c l e.2
    obtain ⟨h1, h2⟩ := D.quad_edge c e.1 hn hn' ⟨D.segment_node_subset c _ hz', hz⟩
    exact ⟨h2, D.mem_ends_of_mem_cornerSet c h1 hz'⟩
  rcases a with e | i <;> rcases b with e' | j
  · refine D.meet e.1 e'.1 (fun h => hab (congrArg Sum.inl (Subtype.ext h))) fun d => ?_
    obtain ⟨hn, hn'⟩ := D.ne_of_notMem_loopEdges c l e.2
    by_cases hd : d = c
    · subst hd
      exact ⟨fun h => hn h.1.symm, fun h => hn' h.2.symm⟩
    · obtain ⟨h₁, h₂⟩ := hX ⟨d, hd⟩
      exact ⟨fun h => h₁ ⟨congrArg Sum.inl (Subtype.ext h.1.symm),
          congrArg Sum.inl (Subtype.ext h.2.symm)⟩,
        fun h => h₂ ⟨congrArg Sum.inl (Subtype.ext h.1.symm),
          congrArg Sum.inl (Subtype.ext h.2.symm)⟩⟩
  · exact mixed e j
  · exact fun z hz => (mixed e' i ⟨hz.2, hz.1⟩).symm
  · exact ladder_meet (D.strands_cross c).1 (D.strands_cross c).2
      ((passPiece_chain l).1.ne fun h => hab (congrArg Sum.inr h))

/-- The quadrilateral of another crossing meets the other segments at most in common ends. -/
theorem uncurl_quad_edge (d : {d // d ∉ ({c} : Set (Fin D.numCrossings))}) (t : D.UncurlEdge c l)
    (h₁ : t ≠ .inl ⟨D.overEdge d.1, (D.overEdge_notMem_loopEdges c l d).1⟩)
    (h₂ : t ≠ .inl ⟨D.underEdge d.1, (D.overEdge_notMem_loopEdges c l d).2⟩) :
    convexHull ℝ (D.cornerSet d.1) ∩ segment ℝ (D.uncurlTail c l t) (D.uncurlHead c l t) ⊆
      D.cornerSet d.1 ∩ {D.uncurlTail c l t, D.uncurlHead c l t} := by
  rcases t with e | i
  · exact D.quad_edge d.1 e.1 (fun h => h₁ (congrArg Sum.inl (Subtype.ext h)))
      fun h => h₂ (congrArg Sum.inl (Subtype.ext h))
  · rintro z ⟨hz, hz'⟩
    obtain ⟨h1, h2⟩ := D.quad_quad d.1 c d.2 ⟨hz, D.segment_node_subset c _ hz'⟩
    exact ⟨h1, D.mem_ends_of_mem_cornerSet c h2 hz'⟩

variable {D c l} (h : D.arcEnd (c, !l) = (c, l))

/-- **The diagram without the curl**, the strand drawn along three pieces of the ladder. -/
noncomputable def uncurl : DrawnDiagram where
  numEdges := Nat.card (D.UncurlEdge c l)
  tail i := D.uncurlTail c l (D.uncurlEdgeEquiv c l i)
  head i := D.uncurlHead c l (D.uncurlEdgeEquiv c l i)
  colour i := D.uncurlColour c l (D.uncurlEdgeEquiv c l i)
  colour_pos i := by
    rcases D.uncurlEdgeEquiv c l i with e | j <;> exact D.colour_pos _
  tail_ne_head i := by
    rcases D.uncurlEdgeEquiv c l i with e | j
    · exact D.tail_ne_head e.1
    · exact D.pieceTail_ne_pieceHead (.inr (c, passPiece l j))
  existsUnique_next i := by
    obtain ⟨t, ht, -⟩ := exists_uncurl_next h (D.uncurlEdgeEquiv c l i)
    refine existsUnique_of_exists_of_unique ⟨(D.uncurlEdgeEquiv c l).symm t, by simpa using ht⟩
      fun a b ha hb => (D.uncurlEdgeEquiv c l).injective (D.uncurlTail_injective c l ?_)
    exact ha.trans hb.symm
  existsUnique_prev i := by
    obtain ⟨t, ht⟩ := exists_uncurl_prev h (D.uncurlEdgeEquiv c l i)
    refine existsUnique_of_exists_of_unique ⟨(D.uncurlEdgeEquiv c l).symm t, by simpa using ht⟩
      fun a b ha hb => (D.uncurlEdgeEquiv c l).injective (D.uncurlHead_injective c l ?_)
    exact ha.trans hb.symm
  colour_next i j hij := by
    obtain ⟨t, ht, hc⟩ := exists_uncurl_next h (D.uncurlEdgeEquiv c l i)
    rwa [← D.uncurlTail_injective c l (hij.trans ht.symm)] at hc
  numCrossings := Nat.card {d // d ∉ ({c} : Set (Fin D.numCrossings))}
  overEdge d := (D.uncurlEdgeEquiv c l).symm
    (.inl ⟨_, (D.overEdge_notMem_loopEdges c l (D.uncurlCrossingEquiv c d)).1⟩)
  underEdge d := (D.uncurlEdgeEquiv c l).symm
    (.inl ⟨_, (D.overEdge_notMem_loopEdges c l (D.uncurlCrossingEquiv c d)).2⟩)
  crossing_injective := by
    have key : ∀ d d' : {d // d ∉ ({c} : Set (Fin D.numCrossings))},
        (D.overEdge d.1 = D.overEdge d'.1 → d = d') ∧
        (D.underEdge d.1 = D.underEdge d'.1 → d = d') ∧ D.overEdge d.1 ≠ D.underEdge d'.1 :=
      fun d d' => ⟨fun e => Subtype.ext (Sum.inl.inj (@D.crossing_injective (.inl _) (.inl _) e)),
        fun e => Subtype.ext (Sum.inr.inj (@D.crossing_injective (.inr _) (.inr _) e)),
        fun e => Sum.inl_ne_inr (@D.crossing_injective (.inl _) (.inr _) e)⟩
    have hinl : ∀ {e e' : {e // e ∉ D.loopEdges c l}},
        (D.uncurlEdgeEquiv c l).symm (.inl e) = (D.uncurlEdgeEquiv c l).symm (.inl e') →
          e.1 = e'.1 :=
      fun hh => congrArg Subtype.val (Sum.inl.inj ((D.uncurlEdgeEquiv c l).symm.injective hh))
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl ((D.uncurlCrossingEquiv c).injective ((key _ _).1 (hinl hab)))
    · exact absurd (hinl hab) (key _ _).2.2
    · exact absurd (hinl hab).symm (key _ _).2.2
    · exact congrArg Sum.inr ((D.uncurlCrossingEquiv c).injective ((key _ _).2.1 (hinl hab)))
  crosses d := by
    simp only [Equiv.apply_symm_apply]
    exact D.crosses _
  meet i j hij hX := by
    refine D.uncurl_meet c l _ _ ((D.uncurlEdgeEquiv c l).injective.ne hij) fun d => ?_
    obtain ⟨d, rfl⟩ := (D.uncurlCrossingEquiv c).surjective d
    have hs := fun {t : D.UncurlEdge c l} {i} => ((D.uncurlEdgeEquiv c l).symm_apply_eq
      (x := t) (y := i)).2
    exact ⟨fun e => (hX d).1 ⟨hs e.1.symm, hs e.2.symm⟩,
      fun e => (hX d).2 ⟨hs e.1.symm, hs e.2.symm⟩⟩
  quad_edge d i h₁ h₂ := by
    simp only [Equiv.apply_symm_apply]
    refine D.uncurl_quad_edge c l (D.uncurlCrossingEquiv c d) _ (fun e => h₁ ?_) fun e => h₂ ?_
    · exact ((D.uncurlEdgeEquiv c l).symm_apply_apply i).symm.trans (congrArg _ e)
    · exact ((D.uncurlEdgeEquiv c l).symm_apply_apply i).symm.trans (congrArg _ e)
  quad_quad d d' hd := by
    simp only [Equiv.apply_symm_apply]
    exact D.quad_quad _ _ fun e => hd ((D.uncurlCrossingEquiv c).injective (Subtype.ext e))

/-- The crossings of the diagram without the curl. -/
noncomputable def uncurlCrossing :
    Fin (uncurl h).numCrossings ≃ {d // d ∉ ({c} : Set (Fin D.numCrossings))} :=
  D.uncurlCrossingEquiv c

/-- Its segment for a segment off the loop. -/
noncomputable def uncurlKept (e : {e // e ∉ D.loopEdges c l}) : Fin (uncurl h).numEdges :=
  (D.uncurlEdgeEquiv c l).symm (.inl e)

/-- Its new segments. -/
noncomputable def uncurlNew (i : Fin 3) : Fin (uncurl h).numEdges :=
  (D.uncurlEdgeEquiv c l).symm (.inr i)

/-- A segment starts as its name says. -/
theorem uncurl_tail_symm (t : D.UncurlEdge c l) :
    (uncurl h).tail ((D.uncurlEdgeEquiv c l).symm t) = D.uncurlTail c l t := by
  simp [uncurl]

/-- A segment ends as its name says. -/
theorem uncurl_head_symm (t : D.UncurlEdge c l) :
    (uncurl h).head ((D.uncurlEdgeEquiv c l).symm t) = D.uncurlHead c l t := by
  simp [uncurl]

/-- A segment has the colour that its name says. -/
theorem uncurl_colour_symm (t : D.UncurlEdge c l) :
    (uncurl h).colour ((D.uncurlEdgeEquiv c l).symm t) = D.uncurlColour c l t := by
  simp [uncurl]

/-- Signs stay. -/
theorem isPositive_uncurl (d : Fin (uncurl h).numCrossings) :
    (uncurl h).IsPositive d ↔ D.IsPositive (uncurlCrossing h d).1 := by
  simp only [IsPositive, uncurl, uncurlCrossing, Equiv.apply_symm_apply]
  rfl

/-- The segments of a crossing stay. -/
theorem strands_uncurl (d : Fin (uncurl h).numCrossings) (b : Bool) :
    (uncurl h).strand (d, b) = uncurlKept h ⟨D.strand ((uncurlCrossing h d).1, b),
      D.strand_notMem_loopEdges c l (x := ((uncurlCrossing h d).1, b))
        (uncurlCrossing h d).2⟩ := by
  have hp := isPositive_uncurl h d
  cases b <;> simp only [strand, cond_true, cond_false, leftStrand, rightStrand] <;>
    by_cases hD : D.IsPositive (uncurlCrossing h d).1 <;>
    simp only [hD, iff_true, iff_false] at hp <;> simp only [hp, hD, if_true, if_false] <;> rfl

/-- The ladders stay. -/
theorem node_uncurl (d : Fin (uncurl h).numCrossings) (k : Fin 8) :
    D.node (uncurlCrossing h d).1 k = (uncurl h).node d k := by
  have hl := strands_uncurl h d true
  have hr := strands_uncurl h d false
  simp only [strand, cond_true, cond_false] at hl hr
  simp only [node, hl, hr, uncurlKept, uncurl_tail_symm, uncurl_head_symm]
  rfl

/-- A segment off the loop is plain as it was. -/
theorem isPlain_uncurlKept (e : {e // e ∉ D.loopEdges c l}) :
    (uncurl h).IsPlain (uncurlKept h e) ↔ D.IsPlain e.1 := by
  constructor
  · intro he
    by_contra hp
    obtain ⟨⟨d, b⟩, hd, hx⟩ := D.exists_strand_of_notMem c l e.2 hp
    refine (uncurl h).not_isPlain_strand ((uncurlCrossing h).symm ⟨d, hd⟩, b) ?_
    rw [strands_uncurl]
    simpa only [Equiv.apply_symm_apply, hx] using he
  · intro he d
    refine ⟨fun hh => ?_, fun hh => ?_⟩ <;>
      have := congrArg Subtype.val (Sum.inl.inj ((D.uncurlEdgeEquiv c l).symm.injective hh))
    · exact (he _).1 this
    · exact (he _).2 this

/-- A new segment is plain. -/
theorem isPlain_uncurlNew (i : Fin 3) : (uncurl h).IsPlain (uncurlNew h i) := fun _ =>
  ⟨fun hh => Sum.inl_ne_inr ((D.uncurlEdgeEquiv c l).symm.injective hh),
    fun hh => Sum.inl_ne_inr ((D.uncurlEdgeEquiv c l).symm.injective hh)⟩

section Successor

/-- The following segment is read from the ends. -/
theorem succEdge_uncurl {t t' : D.UncurlEdge c l}
    (ht : D.uncurlTail c l t' = D.uncurlHead c l t) :
    (uncurl h).succEdge ((D.uncurlEdgeEquiv c l).symm t) = (D.uncurlEdgeEquiv c l).symm t' := by
  refine (uncurl h).follows_iff.1 ?_
  show (uncurl h).tail _ = (uncurl h).head _
  rw [uncurl_tail_symm, uncurl_head_symm, ht]

/-- A segment that does not enter the loop is followed as it was. -/
theorem succEdge_uncurlKept (e : {e // e ∉ D.loopEdges c l})
    (hs : D.succEdge e.1 ∉ D.loopEdges c l) :
    (uncurl h).succEdge (uncurlKept h e) = uncurlKept h ⟨_, hs⟩ :=
  succEdge_uncurl h (D.tail_succEdge e.1)

/-- A segment that enters the loop is followed by the first new one. -/
theorem succEdge_uncurlKept_enter (e : {e // e ∉ D.loopEdges c l})
    (hs : D.succEdge e.1 = D.strand (c, !l)) :
    (uncurl h).succEdge (uncurlKept h e) = uncurlNew h 0 :=
  succEdge_uncurl h ((D.node_passPiece c l).1.trans (hs ▸ D.tail_succEdge e.1))

/-- The new segments follow each other, and the last is followed as the segment by which the
strand left the curl. -/
theorem succEdge_uncurlNew :
    (uncurl h).succEdge (uncurlNew h 0) = uncurlNew h 1 ∧
      (uncurl h).succEdge (uncurlNew h 1) = uncurlNew h 2 ∧
      (∀ hs : D.succEdge (D.strand (c, l)) ∉ D.loopEdges c l,
        (uncurl h).succEdge (uncurlNew h 2) = uncurlKept h ⟨_, hs⟩) ∧
      (D.succEdge (D.strand (c, l)) = D.strand (c, !l) →
        (uncurl h).succEdge (uncurlNew h 2) = uncurlNew h 0) :=
  ⟨succEdge_uncurl h (congrArg (D.node c) (passPiece_chain l).2.1.symm),
    succEdge_uncurl h (congrArg (D.node c) (passPiece_chain l).2.2.1.symm),
    fun _ => succEdge_uncurl h ((D.tail_succEdge _).trans (D.node_passPiece c l).2.symm),
    fun hs => succEdge_uncurl h ((D.node_passPiece c l).1.trans
      ((hs ▸ D.tail_succEdge _).trans (D.node_passPiece c l).2.symm))⟩

/-- Rows of segments off the loop stay. -/
theorem iterate_succEdge_uncurlKept (e : {e // e ∉ D.loopEdges c l}) (n : ℕ)
    (hn : ∀ j ≤ n, D.succEdge^[j] e.1 ∉ D.loopEdges c l) :
    (uncurl h).succEdge^[n] (uncurlKept h e) =
      uncurlKept h ⟨D.succEdge^[n] e.1, hn n le_rfl⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih fun j hj => hn j (hj.trans n.le_succ)]
    have hs : D.succEdge (D.succEdge^[n] e.1) ∉ D.loopEdges c l := by
      simpa only [iterate_succ_apply'] using hn (n + 1) le_rfl
    rw [succEdge_uncurlKept h _ hs]
    exact congrArg _ (Subtype.ext (iterate_succ_apply' D.succEdge n e.1).symm)

/-- The segments along an arc are off the loop, except those of the loop. -/
theorem arcSegment_notMem_loopEdges (p : Σ x : Fin D.numCrossings × Bool, Fin (D.arcLength x + 1))
    (hu : p.1 ≠ (c, !l)) (hv : p.1 = (c, l) → p.2.val ≠ 0) :
    D.arcSegment p ∉ D.loopEdges c l := by
  rintro (hs | ⟨k, hk⟩)
  · have hpq : p = ⟨(c, l), 0⟩ := D.arcSegment_injective (hs.trans rfl)
    subst hpq
    exact hv rfl rfl
  · exact hu (congrArg Sigma.fst (D.arcSegment_injective hk)).symm

/-- The row of segments after a segment of another crossing. -/
theorem iterate_uncurl_arc {x : Fin D.numCrossings × Bool} (hx : x.1 ≠ c) {j : ℕ}
    (hj : j ≤ D.arcLength x) :
    ∃ hmem, (uncurl h).succEdge^[j]
        (uncurlKept h ⟨D.strand x, D.strand_notMem_loopEdges c l hx⟩) =
      uncurlKept h ⟨D.succEdge^[j] (D.strand x), hmem⟩ := by
  have hne : x ≠ (c, !l) ∧ x ≠ (c, l) :=
    ⟨fun e => hx (congrArg Prod.fst e), fun e => hx (congrArg Prod.fst e)⟩
  have hout : ∀ i ≤ D.arcLength x, D.succEdge^[i] (D.strand x) ∉ D.loopEdges c l :=
    fun i hi => arcSegment_notMem_loopEdges ⟨x, i, by omega⟩ hne.1 fun e => absurd e hne.2
  exact ⟨hout j hj, iterate_succEdge_uncurlKept h ⟨_, _⟩ j fun i hi => hout i (hi.trans hj)⟩

/-- The row of segments after the strand has left the curl for another crossing, or while it
stays on plain segments. -/
theorem succEdge_iterate_notMem {i : ℕ}
    (hi : i < D.arcLength (c, l) ∨
      i = D.arcLength (c, l) ∧ (D.arcEnd (c, l)).1 ≠ c) :
    D.succEdge^[i + 1] (D.strand (c, l)) ∉ D.loopEdges c l := by
  rcases hi with hi | ⟨rfl, hz⟩
  · exact arcSegment_notMem_loopEdges ⟨(c, l), i + 1, by omega⟩
      (fun e => by simpa using congrArg Prod.snd e) fun _ => Nat.succ_ne_zero i
  · rw [← D.strand_arcEnd]
    exact D.strand_notMem_loopEdges c l hz

/-- The row of segments after the third new one. -/
theorem iterate_uncurlNew_two {i : ℕ}
    (hi : ∀ i' ≤ i, i' < D.arcLength (c, l) ∨
      i' = D.arcLength (c, l) ∧ (D.arcEnd (c, l)).1 ≠ c) :
    ∃ hmem, (uncurl h).succEdge^[i + 1] (uncurlNew h 2) =
      uncurlKept h ⟨D.succEdge^[i + 1] (D.strand (c, l)), hmem⟩ := by
  have hout := fun i' (hi' : i' ≤ i) => succEdge_iterate_notMem (hi i' hi')
  refine ⟨hout i le_rfl, ?_⟩
  have h₀ : D.succEdge (D.strand (c, l)) ∉ D.loopEdges c l := hout 0 (Nat.zero_le i)
  have hrow := iterate_succEdge_uncurlKept h ⟨_, h₀⟩ i fun j hj => hout j hj
  rw [iterate_succ_apply, (succEdge_uncurlNew h).2.2.1 h₀]
  exact hrow.trans (congrArg _ (Subtype.ext rfl))

/-- An arc past the curl stays. -/
theorem arcEnd_uncurl {x : Fin (uncurl h).numCrossings × Bool}
    {z : Fin (uncurl h).numCrossings × Bool}
    (hz : D.arcEnd ((uncurlCrossing h x.1).1, x.2) = ((uncurlCrossing h z.1).1, z.2)) :
    (uncurl h).arcEnd x = z := by
  obtain ⟨d, b⟩ := x
  obtain ⟨d', b'⟩ := z
  set y : Fin D.numCrossings × Bool := ((uncurlCrossing h d).1, b)
  refine arcEnd_eq_of_iterate (n := D.arcLength y) ?_ fun j hj => ?_
  · obtain ⟨_, hA⟩ := iterate_uncurl_arc h (x := y) (uncurlCrossing h d).2 (le_refl _)
    rw [iterate_succ_apply', strands_uncurl, hA, strands_uncurl]
    have hz' : D.succEdge (D.succEdge^[D.arcLength y] (D.strand y)) =
        D.strand ((uncurlCrossing h d').1, b') := by
      rw [← iterate_succ_apply' D.succEdge, ← D.strand_arcEnd]
      exact congrArg D.strand hz
    rw [succEdge_uncurlKept h _
      (hz'.symm ▸ D.strand_notMem_loopEdges c l (uncurlCrossing h d').2)]
    exact congrArg _ (Subtype.ext hz')
  · obtain ⟨_, hA⟩ := iterate_uncurl_arc h (x := y) (uncurlCrossing h d).2
      (show j + 1 ≤ D.arcLength y by omega)
    rw [strands_uncurl, hA, isPlain_uncurlKept]
    exact D.isPlain_iterate hj

/-- An arc through the curl runs along the new segments. -/
theorem arcEnd_uncurl_through {x : Fin (uncurl h).numCrossings × Bool}
    {z : Fin (uncurl h).numCrossings × Bool}
    (hu : D.arcEnd ((uncurlCrossing h x.1).1, x.2) = (c, !l))
    (hz : D.arcEnd (c, l) = ((uncurlCrossing h z.1).1, z.2)) :
    (uncurl h).arcEnd x = z := by
  obtain ⟨d, b⟩ := x
  obtain ⟨d', b'⟩ := z
  obtain ⟨n₀, n₁, -, -⟩ := succEdge_uncurlNew h
  set y : Fin D.numCrossings × Bool := ((uncurlCrossing h d).1, b)
  set F := (uncurl h).succEdge
  have hA := fun (j : ℕ) (hj : j ≤ D.arcLength y) =>
    iterate_uncurl_arc h (x := y) (uncurlCrossing h d).2 hj
  have e₀ : F^[D.arcLength y + 1] ((uncurl h).strand (d, b)) = uncurlNew h 0 := by
    obtain ⟨_, hAy⟩ := hA _ le_rfl
    rw [iterate_succ_apply', strands_uncurl, hAy]
    refine succEdge_uncurlKept_enter h _ ?_
    rw [← iterate_succ_apply' D.succEdge, ← D.strand_arcEnd]
    exact congrArg D.strand hu
  have e₁ : F^[D.arcLength y + 2] ((uncurl h).strand (d, b)) = uncurlNew h 1 := by
    rw [iterate_succ_apply', e₀]; exact n₀
  have e₂ : F^[D.arcLength y + 3] ((uncurl h).strand (d, b)) = uncurlNew h 2 := by
    rw [iterate_succ_apply', e₁]; exact n₁
  have hne : (D.arcEnd (c, l)).1 ≠ c := hz ▸ (uncurlCrossing h d').2
  have eB : ∀ i ≤ D.arcLength (c, l), ∃ hmem,
      F^[(i + 1) + (D.arcLength y + 3)] ((uncurl h).strand (d, b)) =
        uncurlKept h ⟨D.succEdge^[i + 1] (D.strand (c, l)), hmem⟩ := by
    intro i hi
    obtain ⟨hm, he⟩ := iterate_uncurlNew_two h (i := i) fun i' hi' =>
      (Nat.lt_or_eq_of_le (hi'.trans hi)).imp id fun e => ⟨e, hne⟩
    exact ⟨hm, by rw [iterate_add_apply, e₂]; exact he⟩
  refine arcEnd_eq_of_iterate (n := D.arcLength (c, l) + (D.arcLength y + 3)) ?_ fun j hj => ?_
  · obtain ⟨_, he⟩ := eB _ le_rfl
    rw [show D.arcLength (c, l) + (D.arcLength y + 3) + 1 =
      (D.arcLength (c, l) + 1) + (D.arcLength y + 3) by omega, he, strands_uncurl]
    exact congrArg _ (Subtype.ext ((D.strand_arcEnd _).symm.trans (congrArg D.strand hz)))
  · rcases Nat.lt_or_ge j (D.arcLength y) with hy | hy
    · obtain ⟨_, hj'⟩ := hA (j + 1) hy
      rw [strands_uncurl, hj', isPlain_uncurlKept]
      exact D.isPlain_iterate hy
    rcases Nat.lt_or_ge j (D.arcLength y + 3) with hn | hn
    · have hcases : j + 1 = D.arcLength y + 1 ∨ j + 1 = D.arcLength y + 2 ∨
          j + 1 = D.arcLength y + 3 := by omega
      rcases hcases with e | e | e <;> rw [e]
      · rw [e₀]; exact isPlain_uncurlNew h 0
      · rw [e₁]; exact isPlain_uncurlNew h 1
      · rw [e₂]; exact isPlain_uncurlNew h 2
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + (D.arcLength y + 3) :=
        ⟨j - (D.arcLength y + 3), by omega⟩
      obtain ⟨_, he⟩ := eB i (by omega)
      rw [Nat.add_right_comm, he, isPlain_uncurlKept]
      exact D.isPlain_iterate (by omega)

end Successor

section Components

/-- A segment of the diagram without the curl is kept or new. -/
theorem uncurlKept_or_new (t : Fin (uncurl h).numEdges) :
    (∃ e, t = uncurlKept h e) ∨ ∃ i, t = uncurlNew h i := by
  rcases ht : D.uncurlEdgeEquiv c l t with e | i
  · exact .inl ⟨e, ((D.uncurlEdgeEquiv c l).symm_apply_eq.2 ht.symm).symm⟩
  · exact .inr ⟨i, ((D.uncurlEdgeEquiv c l).symm_apply_eq.2 ht.symm).symm⟩

/-- Kept segments are different from new ones. -/
theorem uncurlKept_ne_new (e : {e // e ∉ D.loopEdges c l}) (i : Fin 3) :
    uncurlKept h e ≠ uncurlNew h i := fun hh =>
  Sum.inl_ne_inr ((D.uncurlEdgeEquiv c l).symm.injective hh)

/-- Different kept segments are different. -/
theorem uncurlKept_injective : Injective (uncurlKept h) := fun _ _ hh =>
  Sum.inl.inj ((D.uncurlEdgeEquiv c l).symm.injective hh)

/-- A component without crossings is off the loop. -/
theorem notMem_loopEdges_of_mem_loop {S : D.PlainLoop} {e : Fin D.numEdges} (he : e ∈ S.1) :
    e ∉ D.loopEdges c l := by
  rintro (rfl | ⟨k, rfl⟩)
  · exact D.not_isPlain_strand _ (D.isPlain_of_mem_loop he)
  · exact D.arcSegment_not_mem _ S he

/-- A component without crossings stays. -/
theorem keptLoop_mem (S : D.PlainLoop) :
    uncurlKept h '' (Subtype.val ⁻¹' S.1) ∈ (uncurl h).plainComponents := by
  have hmem : ∀ n, D.succEdge^[n] (D.loopBase S) ∈ S.1 :=
    fun n => (D.mem_loop_iff S _).2 ⟨n, rfl⟩
  have hrow := fun n => iterate_succEdge_uncurlKept h
    ⟨D.loopBase S, notMem_loopEdges_of_mem_loop (hmem 0)⟩ n
      fun j _ => notMem_loopEdges_of_mem_loop (hmem j)
  refine ⟨uncurlKept h ⟨_, notMem_loopEdges_of_mem_loop (hmem 0)⟩, Set.ext fun t => ⟨?_, ?_⟩,
    ?_⟩
  · rintro ⟨⟨e, he⟩, heS, rfl⟩
    obtain ⟨n, rfl⟩ := (D.mem_loop_iff S e).1 heS
    exact (uncurl h).reflTransGen_follows_iff.2 ⟨n, hrow n⟩
  · intro ht
    obtain ⟨n, rfl⟩ := (uncurl h).reflTransGen_follows_iff.1 ht
    exact ⟨_, hmem n, (hrow n).symm⟩
  · rintro t ⟨⟨e, he⟩, heS, rfl⟩
    exact (isPlain_uncurlKept h _).2 (D.isPlain_of_mem_loop heS)

/-- Where the curl is a whole component, the new segments are part of a component without
crossings. -/
theorem newLoop_mem (hv : D.arcEnd (c, l) = (c, !l)) :
    {t | Relation.ReflTransGen (uncurl h).Follows (uncurlNew h 0) t} ∈
      (uncurl h).plainComponents := by
  refine ⟨_, rfl, fun t ht => ?_⟩
  obtain ⟨n₀, n₁, n₂, n₂'⟩ := succEdge_uncurlNew h
  suffices key : (∃ i, t = uncurlNew h i) ∨ ∃ k, ∃ he, k < D.arcLength (c, l) ∧
      t = uncurlKept h ⟨D.succEdge^[k + 1] (D.strand (c, l)), he⟩ by
    rcases key with ⟨i, rfl⟩ | ⟨k, he, hk, rfl⟩
    · exact isPlain_uncurlNew h i
    · exact (isPlain_uncurlKept h _).2 (D.isPlain_iterate hk)
  have hback : D.succEdge^[D.arcLength (c, l) + 1] (D.strand (c, l)) = D.strand (c, !l) := by
    rw [← D.strand_arcEnd, hv]
  induction ht with
  | refl => exact .inl ⟨0, rfl⟩
  | tail _ hstep ih =>
    obtain rfl := (uncurl h).follows_iff.1 hstep
    rcases ih with ⟨i, rfl⟩ | ⟨k, he, hk, rfl⟩
    · fin_cases i
      · exact .inl ⟨1, n₀⟩
      · exact .inl ⟨2, n₁⟩
      · rcases Nat.eq_zero_or_pos (D.arcLength (c, l)) with h0 | h0
        · rw [h0] at hback
          exact .inl ⟨0, n₂' hback⟩
        · have hm := succEdge_iterate_notMem (c := c) (l := l) (.inl h0)
          exact .inr ⟨0, hm, h0, n₂ hm⟩
    · rcases Nat.lt_or_ge (k + 1) (D.arcLength (c, l)) with hlt | hge
      · have hm := succEdge_iterate_notMem (c := c) (l := l) (.inl hlt)
        have hs : D.succEdge (D.succEdge^[k + 1] (D.strand (c, l))) ∉ D.loopEdges c l := by
          rwa [← iterate_succ_apply' D.succEdge]
        refine .inr ⟨k + 1, hm, hlt, ?_⟩
        rw [succEdge_uncurlKept h _ hs]
        exact congrArg _ (Subtype.ext (iterate_succ_apply' D.succEdge _ _).symm)
      · refine .inl ⟨0, succEdge_uncurlKept_enter h _ ?_⟩
        rw [← iterate_succ_apply' D.succEdge, show k + 1 = D.arcLength (c, l) by omega]
        exact hback

/-- A component without crossings of the diagram without the curl either comes from one of the
diagram or holds the new segments, the curl then being a whole component. -/
theorem loop_uncurl_cases (T : (uncurl h).PlainLoop) :
    (∃ S : D.PlainLoop, uncurlKept h '' (Subtype.val ⁻¹' S.1) = T.1) ∨
      (D.arcEnd (c, l) = (c, !l) ∧ uncurlNew h 0 ∈ T.1) := by
  obtain ⟨n₀, n₁, n₂, -⟩ := succEdge_uncurlNew h
  have hfwd : ∀ {t}, t ∈ T.1 → ∀ n, (uncurl h).succEdge^[n] t ∈ T.1 := by
    intro t ht n
    obtain ⟨m, rfl⟩ := ((uncurl h).mem_loop_iff T t).1 ht
    exact ((uncurl h).mem_loop_iff T _).2 ⟨n + m, iterate_add_apply _ n m _⟩
  by_cases hnew : ∃ i, uncurlNew h i ∈ T.1
  · obtain ⟨i, hi⟩ := hnew
    have h₂ : uncurlNew h 2 ∈ T.1 := by
      fin_cases i
      · have := hfwd hi 2
        simpa only [iterate_succ, iterate_zero, comp_apply, id_eq, Fin.isValue, Fin.zero_eta,
          n₀, n₁] using this
      · have := hfwd hi 1
        simpa only [iterate_one, Fin.isValue, Fin.mk_one, n₁] using this
      · exact hi
    have hc : (D.arcEnd (c, l)).1 = c := by
      by_contra hc
      obtain ⟨_, he⟩ := iterate_uncurlNew_two h (i := D.arcLength (c, l)) fun i' hi' =>
        (Nat.lt_or_eq_of_le hi').imp id fun e => ⟨e, hc⟩
      have hp := (uncurl h).isPlain_of_mem_loop (hfwd h₂ (D.arcLength (c, l) + 1))
      rw [he, isPlain_uncurlKept] at hp
      simp only [← D.strand_arcEnd] at hp
      exact D.not_isPlain_strand _ hp
    have hv : D.arcEnd (c, l) = (c, !l) := by
      rcases Bool.eq_or_eq_not (D.arcEnd (c, l)).2 l with e | e
      · have : D.arcEnd (c, l) = D.arcEnd (c, !l) := (Prod.ext hc e).trans h.symm
        simpa using congrArg Prod.snd (D.arcEnd_injective this)
      · exact Prod.ext hc e
    have h0 := newLoop_mem h hv
    refine .inr ⟨hv, ?_⟩
    have hT : T = ⟨_, h0⟩ := (uncurl h).loop_ext h₂
      ((uncurl h).reflTransGen_follows_iff.2 ⟨2, by
        simp only [iterate_succ, iterate_zero, comp_apply, id_eq, n₀, n₁]⟩)
    subst hT
    exact Relation.ReflTransGen.refl
  · simp only [not_exists] at hnew
    obtain ⟨⟨e, he⟩, hbase⟩ : ∃ e, (uncurl h).loopBase T = uncurlKept h e :=
      (uncurlKept_or_new h _).resolve_right fun ⟨i, hi⟩ =>
        hnew i (hi ▸ ((uncurl h).mem_loop_iff T _).2 ⟨0, rfl⟩)
    have hb : uncurlKept h ⟨e, he⟩ ∈ T.1 := ((uncurl h).mem_loop_iff T _).2 ⟨0, hbase⟩
    have hrow : ∀ n, ∃ hm, (uncurl h).succEdge^[n] (uncurlKept h ⟨e, he⟩) =
        uncurlKept h ⟨D.succEdge^[n] e, hm⟩ := by
      intro n
      induction n with
      | zero => exact ⟨he, rfl⟩
      | succ n ih =>
        obtain ⟨hm, ih⟩ := ih
        by_cases hs : D.succEdge (D.succEdge^[n] e) ∈ D.loopEdges c l
        · refine absurd ?_ (hnew 0)
          rw [← succEdge_uncurlKept_enter h ⟨_, hm⟩ (succEdge_loopEdges h (.inr hm) hs),
            ← ih,
            ← iterate_succ_apply' (uncurl h).succEdge]
          exact hfwd hb (n + 1)
        · refine ⟨by rwa [iterate_succ_apply'], ?_⟩
          rw [iterate_succ_apply', ih, succEdge_uncurlKept h _ hs]
          exact congrArg _ (Subtype.ext (iterate_succ_apply' D.succEdge n e).symm)
    have hplain : ∀ n, D.IsPlain (D.succEdge^[n] e) := fun n => by
      obtain ⟨hm, hn⟩ := hrow n
      have := (uncurl h).isPlain_of_mem_loop (hfwd hb n)
      rwa [hn, isPlain_uncurlKept] at this
    let S : D.PlainLoop := ⟨{x | Relation.ReflTransGen D.Follows e x}, e, rfl, fun x hx => by
      obtain ⟨n, rfl⟩ := D.reflTransGen_follows_iff.1 hx
      exact hplain n⟩
    refine .inl ⟨S, congrArg Subtype.val ((uncurl h).loop_ext (S := ⟨_, keptLoop_mem h S⟩)
      ⟨⟨e, he⟩, Relation.ReflTransGen.refl, rfl⟩ hb)⟩

/-- The piece of the diagram that a piece of the diagram without the curl is. -/
noncomputable def uncurlPiece : (uncurl h).Piece → D.Piece :=
  Sum.elim (fun t => Sum.elim (fun e => Sum.inl e.1) (fun i => Sum.inr (c, passPiece l i))
    (D.uncurlEdgeEquiv c l t)) fun x => .inr ((uncurlCrossing h x.1).1, x.2)

/-- A kept segment stays a segment. -/
theorem uncurlPiece_kept (e : {e // e ∉ D.loopEdges c l}) :
    uncurlPiece h (.inl (uncurlKept h e)) = .inl e.1 :=
  congrArg (Sum.elim (fun e : {e // e ∉ D.loopEdges c l} => (Sum.inl e.1 : D.Piece))
      fun i => Sum.inr (c, passPiece l i))
    ((D.uncurlEdgeEquiv c l).apply_symm_apply (.inl e))

/-- A new segment is a piece of the ladder of the curl. -/
theorem uncurlPiece_new (i : Fin 3) :
    uncurlPiece h (.inl (uncurlNew h i)) = .inr (c, passPiece l i) :=
  congrArg (Sum.elim (fun e : {e // e ∉ D.loopEdges c l} => (Sum.inl e.1 : D.Piece))
      fun i => Sum.inr (c, passPiece l i))
    ((D.uncurlEdgeEquiv c l).apply_symm_apply (.inr i))

end Components

namespace CurlMatch

variable {D D' : DrawnDiagram} (m : CurlMatch D D')

/-- The components without crossings of the diagram without the curl. -/
theorem card_loop_uncurl : Nat.card (uncurl m.arc).PlainLoop = Nat.card (D'.PlainLoop ⊕
    cyclesWithin D'.arcPerm {x | x.1 ∈ ({m.curl} : Set (Fin D'.numCrossings))}) := by
  by_cases hc : (D'.arcEnd (m.curl, m.side)).1 = m.curl
  · have hv : D'.arcEnd (m.curl, m.side) = (m.curl, !m.side) :=
      m.arcEnd_of_mem (fun e => by simpa using congrArg Prod.snd e) hc
    refine (Nat.card_congr (Equiv.ofBijective (Sum.elim
      (fun S => (⟨_, keptLoop_mem m.arc S⟩ : (uncurl m.arc).PlainLoop))
      fun _ => ⟨_, newLoop_mem m.arc hv⟩) ⟨?_, fun T => ?_⟩)).symm
    · rintro (S | O) (S' | O') hSS <;>
        simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at hSS
      · exact congrArg Sum.inl (Subtype.ext ((image_eq_image (uncurlKept_injective m.arc)).1 hSS
          |> fun hh => Set.ext fun e => ⟨fun he =>
            (Set.ext_iff.1 hh ⟨e, notMem_loopEdges_of_mem_loop he⟩).1 he, fun he =>
            (Set.ext_iff.1 hh ⟨e, notMem_loopEdges_of_mem_loop he⟩).2 he⟩))
      · obtain ⟨e, -, he⟩ :=
          (Set.ext_iff.1 hSS (uncurlNew m.arc 0)).2 Relation.ReflTransGen.refl
        exact absurd he (uncurlKept_ne_new m.arc e 0)
      · obtain ⟨e, -, he⟩ :=
          (Set.ext_iff.1 hSS (uncurlNew m.arc 0)).1 Relation.ReflTransGen.refl
        exact absurd he (uncurlKept_ne_new m.arc e 0)
      · have hone := fun O'' : cyclesWithin D'.arcPerm {x | x.1 ∈ ({m.curl} : Set _)} =>
          (show O''.1 = {x | x.1 ∈ ({m.curl} : Set (Fin D'.numCrossings))} from
            Set.mem_singleton_iff.1 ((m.cyclesWithin_of_mem hc).subset O''.2))
        exact congrArg Sum.inr (Subtype.ext ((hone O).trans (hone O').symm))
    · rcases loop_uncurl_cases m.arc T with ⟨S, hS⟩ | ⟨-, hT⟩
      · exact ⟨.inl S, Subtype.ext hS⟩
      · refine ⟨.inr ⟨{x | x.1 ∈ ({m.curl} : Set _)}, (m.cyclesWithin_of_mem hc).symm ▸ rfl⟩,
          ?_⟩
        exact (uncurl m.arc).loop_ext Relation.ReflTransGen.refl hT
  · rw [Nat.card_sum, m.cyclesWithin_of_notMem hc]
    simp only [Nat.card_coe_set_eq, Set.ncard_empty, add_zero]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun S => (⟨_, keptLoop_mem m.arc S⟩ : (uncurl m.arc).PlainLoop))
        ⟨?_, fun T => ?_⟩)).symm.trans (Nat.card_coe_set_eq _)
    · intro S S' hSS
      have hh := (image_eq_image (uncurlKept_injective m.arc)).1 (congrArg Subtype.val hSS)
      exact Subtype.ext (Set.ext fun e => ⟨fun he =>
        (Set.ext_iff.1 hh ⟨e, notMem_loopEdges_of_mem_loop he⟩).1 he, fun he =>
        (Set.ext_iff.1 hh ⟨e, notMem_loopEdges_of_mem_loop he⟩).2 he⟩)
    · rcases loop_uncurl_cases m.arc T with ⟨S, hS⟩ | ⟨hv, -⟩
      · exact ⟨S, Subtype.ext hS⟩
      · exact absurd (congrArg Prod.fst hv) hc

/-- **The curl pulled straight.**  There is a straightening of the curl that corresponds to the
diagram without the curl. -/
theorem exists_straightening :
    ∃ E, Nonempty (CurlStraightening E D' m.curl m.side) ∧ Nonempty (CodeMatch D E) := by
  refine ⟨uncurl m.arc, ⟨?_⟩, ⟨?_⟩⟩
  · refine
      { crossing := uncurlCrossing m.arc
        positive_iff := fun d => (isPositive_uncurl m.arc d).symm
        node_eq := node_uncurl m.arc
        colour_eq := fun hD e => ?_
        piece := uncurlPiece m.arc
        piece_injective := ?_, piece_inr := fun _ _ => rfl, tail_piece := ?_, head_piece := ?_
        thickness_piece := ?_, piece_notMem := ?_, exists_piece := ?_ }
    · rcases uncurlKept_or_new m.arc e with ⟨e, rfl⟩ | ⟨i, rfl⟩ <;>
        exact (uncurl_colour_symm m.arc _).trans (hD _)
    · rintro (a | ⟨a, i⟩) (b | ⟨b, j⟩) hab
      · refine congrArg Sum.inl ?_
        rcases uncurlKept_or_new m.arc a with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
          rcases uncurlKept_or_new m.arc b with ⟨e', rfl⟩ | ⟨e', rfl⟩ <;>
          simp only [uncurlPiece_kept, uncurlPiece_new, Sum.inl.injEq, Sum.inr.injEq,
            reduceCtorEq, Prod.mk.injEq, true_and] at hab
        · rw [Subtype.ext hab]
        · rw [(passPiece_chain m.side).1 hab]
      · rcases uncurlKept_or_new m.arc a with ⟨e, rfl⟩ | ⟨e, rfl⟩
        · exact absurd ((uncurlPiece_kept m.arc e).symm.trans hab) Sum.inl_ne_inr
        · exact absurd (congrArg Prod.fst (Sum.inr.inj
            ((uncurlPiece_new m.arc e).symm.trans hab))).symm (uncurlCrossing m.arc b).2
      · rcases uncurlKept_or_new m.arc b with ⟨e, rfl⟩ | ⟨e, rfl⟩
        · exact absurd ((uncurlPiece_kept m.arc e).symm.trans hab.symm) Sum.inl_ne_inr
        · exact absurd (congrArg Prod.fst (Sum.inr.inj
            ((uncurlPiece_new m.arc e).symm.trans hab.symm))).symm (uncurlCrossing m.arc a).2
      · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (Sum.inr.inj hab)
        exact congrArg Sum.inr (Prod.ext ((uncurlCrossing m.arc).injective (Subtype.ext h₁)) h₂)
    · rintro (t | ⟨d, i⟩)
      · rcases uncurlKept_or_new m.arc t with ⟨e, rfl⟩ | ⟨e, rfl⟩
        · rw [uncurlPiece_kept]; exact (uncurl_tail_symm m.arc (.inl e)).symm
        · rw [uncurlPiece_new]; exact (uncurl_tail_symm m.arc (.inr e)).symm
      · exact node_uncurl m.arc d _
    · rintro (t | ⟨d, i⟩)
      · rcases uncurlKept_or_new m.arc t with ⟨e, rfl⟩ | ⟨e, rfl⟩
        · rw [uncurlPiece_kept]; exact (uncurl_head_symm m.arc (.inl e)).symm
        · rw [uncurlPiece_new]; exact (uncurl_head_symm m.arc (.inr e)).symm
      · exact node_uncurl m.arc d _
    · intro hD r R hr hc x
      rcases x with t | ⟨d, i⟩
      · rcases uncurlKept_or_new m.arc t with ⟨e, rfl⟩ | ⟨i, rfl⟩
        · rw [uncurlPiece_kept]
          have hiff := isPlain_uncurlKept m.arc e
          by_cases hp : D'.IsPlain e.1
          · simp only [pieceThickness, Sum.elim_inl, if_pos hp, if_pos (hiff.2 hp)]
            exact (uncurl_colour_symm m.arc (.inl e)).symm
          · simp only [pieceThickness, Sum.elim_inl, if_neg hp, if_neg (fun hh => hp (hiff.1 hh))]
        · rw [uncurlPiece_new]
          have hlabel : ∀ l i, ladderLabel 1 1 0 (passPiece l i) = 1 := by decide
          simp only [pieceThickness, Sum.elim_inl, Sum.elim_inr, if_pos (isPlain_uncurlNew m.arc i),
            rung, hc, leftColour, rightColour, hD, Nat.sub_self, hlabel]
          exact ((uncurl_colour_symm m.arc (.inr i)).trans (hD _)).symm
      · have hcol : ∀ b, D'.colour (D'.strand ((uncurlCrossing m.arc d).1, b)) =
            (uncurl m.arc).colour ((uncurl m.arc).strand (d, b)) := fun b => by
          rw [strands_uncurl]
          exact (uncurl_colour_symm m.arc (.inl ⟨_, D'.strand_notMem_loopEdges _ _
            (x := ((uncurlCrossing m.arc d).1, b)) (uncurlCrossing m.arc d).2⟩)).symm
        have hl : D'.leftColour (uncurlCrossing m.arc d).1 = (uncurl m.arc).leftColour d :=
          hcol true
        have hr' : D'.rightColour (uncurlCrossing m.arc d).1 = (uncurl m.arc).rightColour d :=
          hcol false
        show ladderLabel (D'.leftColour (uncurlCrossing m.arc d).1) _
            (D'.rung R (uncurlCrossing m.arc d).1) i =
          ladderLabel ((uncurl m.arc).leftColour d) _ ((uncurl m.arc).rung r d) i
        simp only [rung, hr d, hl, hr']
    · rintro (t | ⟨d, i⟩) hx
      · rcases uncurlKept_or_new m.arc t with ⟨⟨e, he⟩, rfl⟩ | ⟨j, rfl⟩
        · rw [uncurlPiece_kept] at hx
          simp only [bigonSide, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_map,
            reduceCtorEq, false_or, Sum.inl.injEq, exists_false, or_false, and_false] at hx
          obtain ⟨k, rfl⟩ := hx
          exact he (.inr ⟨⟨k.val + 1, by omega⟩, rfl⟩)
        · have hside : ∀ (l : Bool) (j : Fin 3), passPiece l j ≠ bigonExit l ∧
              passPiece l j ≠ bigonEntry l ∧ passPiece l j ∉ bigonInner l false := by decide
          rw [uncurlPiece_new] at hx
          simp only [bigonSide, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_map,
            reduceCtorEq, exists_false, false_or, Sum.inr.injEq, Prod.mk.injEq, true_and] at hx
          obtain ⟨h₁, h₂, h₃⟩ := hside m.side j
          rcases hx with hx | hx | ⟨k, hk, hx⟩
          exacts [h₁ hx, h₂ hx, h₃ (hx ▸ hk)]
      · have hd : (uncurlCrossing m.arc d).1 ≠ m.curl := (uncurlCrossing m.arc d).2
        replace hx : (Sum.inr ((uncurlCrossing m.arc d).1, i) : D'.Piece) ∈
          D'.bigonSide m.side false m.curl m.curl := hx
        simp [bigonSide, hd, List.mem_ofFn, Ne.symm hd] at hx
    · intro R hc y hy hside
      rcases y with e | ⟨d, i⟩
      · have hp : D'.IsPlain e := D'.isPlain_of_present R hy
        have he : e ∉ D'.loopEdges m.curl m.side := by
          rintro (rfl | ⟨⟨k, hk⟩, rfl⟩)
          · exact D'.not_isPlain_strand _ hp
          · cases k with
            | zero => exact D'.not_isPlain_strand _ hp
            | succ k =>
              refine hside ?_
              simp only [bigonSide, List.mem_cons, List.mem_append, List.mem_ofFn]
              exact .inr (.inl ⟨⟨k, by omega⟩, rfl⟩)
        exact ⟨.inl (uncurlKept m.arc ⟨e, he⟩), uncurlPiece_kept m.arc _⟩
      · by_cases hd : d = m.curl
        · subst hd
          have hkeep : ∀ (l : Bool) (i : Fin 8), i ≠ 4 → i ≠ 5 → i ≠ bigonExit l →
              i ≠ bigonEntry l → i ∉ bigonInner l false → ∃ j, passPiece l j = i := by
            decide
          have hmem : ∀ j ∈ bigonExit m.side :: bigonEntry m.side :: bigonInner m.side false,
              i ≠ j := by
            rintro j hj rfl
            refine hside ?_
            simp only [List.mem_cons] at hj
            simp only [bigonSide, List.mem_cons, List.mem_append, List.mem_map]
            rcases hj with rfl | rfl | hj
            exacts [.inl rfl, .inr (.inr (.inl rfl)), .inr (.inr (.inr ⟨i, hj, rfl⟩))]
          have hcol : D'.leftColour m.curl = D'.rightColour m.curl := by
            have := colour_loop m.arc
            revert this
            cases m.side <;> intro this
            exacts [this, this.symm]
          have hrung : i ≠ 4 ∧ i ≠ 5 := by
            constructor <;> rintro rfl <;> refine hy ?_ <;>
              simp [pieceThickness, rung, hc, ladderLabel, hcol]
          obtain ⟨j, hj⟩ := hkeep m.side i hrung.1 hrung.2 (hmem _ (by simp))
            (hmem _ (by simp)) fun hi => hmem i (by simp [hi]) rfl
          exact ⟨.inl (uncurlNew m.arc j), (uncurlPiece_new m.arc j).trans (by rw [hj])⟩
        · refine ⟨.inr ((uncurlCrossing m.arc).symm ⟨d, hd⟩, i), ?_⟩
          show Sum.inr (((uncurlCrossing m.arc) ((uncurlCrossing m.arc).symm ⟨d, hd⟩)).1, i) = _
          rw [Equiv.apply_symm_apply]
  · refine
      { crossing := m.erasure.crossing.trans (uncurlCrossing m.arc).symm
        positive_iff := fun d => ?_
        arcEnd_map := fun x => ?_
        loop := (Finite.card_eq.1 ?_).some }
    · rw [isPositive_uncurl, Equiv.trans_apply, Equiv.apply_symm_apply, m.erasure.positive_iff]
    · rcases m.arcRow x with hx | ⟨hx, hz⟩
      · exact arcEnd_uncurl m.arc (by simpa using hx)
      · exact arcEnd_uncurl_through m.arc (by simpa using hx) (by simpa using hz)
    · rw [m.card_loop_uncurl]
      exact Nat.card_congr m.erasure.loop

end CurlMatch

end DrawnDiagram

end GlFoam
