/-
The order along the arcs of a diagram in a disc.
-/
import Canon.Lemmas.FloerLinks.RootValue.Flow
import Canon.Lemmas.FoamCategories.Lasagna.InsideResolutions
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeArcs
import Canon.FoamCategories.Lasagna.MoveMaps

/-!
# Arcs in a disc and ranked resolutions

If the part of a diagram in a disc consists of arcs that enter it, each of its segments has a
place on the arc of an entry.  Numbers of the segments that grow along the arcs and agree on the
two strands of each crossing give an order along the flow of every resolution inside the disc.

## Main definitions

* `FloerLinks.RootValue.IsArcPlacing`: an entry and a place for each segment in the disc.
* `FloerLinks.RootValue.IsSegmentRank`: numbers that grow along arcs and agree at crossings.

## Main results

* `FloerLinks.RootValue.exists_isArcPlacing`.
* `FloerLinks.RootValue.IsSegmentRank.isRankedInside_resolution`.
* `FloerLinks.RootValue.isRankedInside_of_crossingless`.
-/

open GlFoam FoamCat Set

namespace FloerLinks.RootValue

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m a k : ℕ}

/-- The segments at which arcs enter the disc. -/
def discEntries (D : DrawnDiagram) (U : Set (ℝ × ℝ)) : Set (Fin D.numEdges) :=
  {e | InDisc D U e ∧ ∀ e', D.head e' = D.tail e → ¬InDisc D U e'}

/-- Every segment in the disc has the entry of its arc and its place on it. -/
structure IsArcPlacing (D : DrawnDiagram) (U : Set (ℝ × ℝ))
    (root : Fin D.numEdges → Fin D.numEdges) (pos : Fin D.numEdges → ℕ) : Prop where
  /-- The next segment is on the same arc, one place further. -/
  next : ∀ e e', InDisc D U e → InDisc D U e' → D.tail e' = D.head e →
    root e' = root e ∧ pos e' = pos e + 1
  /-- The root is an entry. -/
  root_mem : ∀ e, InDisc D U e → root e ∈ discEntries D U
  /-- Arc and place determine the segment. -/
  eq : ∀ e e', InDisc D U e → InDisc D U e' → root e = root e' → pos e = pos e' → e = e'
  /-- Segments with one root lie on one arc. -/
  sameArc : ∀ e e', InDisc D U e → InDisc D U e' → root e = root e' → SameArc D U e e'
  /-- The places on an arc count from one without gaps. -/
  prev : ∀ e, InDisc D U e → 1 ≤ pos e ∧
    (pos e = 1 ∨ ∃ e', InDisc D U e' ∧ D.tail e = D.head e')

/-- Lying on one arc is symmetric. -/
theorem sameArc_symm {e e' : Fin D.numEdges} (h : SameArc D U e e') : SameArc D U e' e := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.head ⟨hs.2.1, hs.1, hs.2.2.symm⟩ ih

/-- **Arcs that enter have places.** -/
theorem exists_isArcPlacing (h : IsMoveShape D U m a k) :
    ∃ root pos, IsArcPlacing D U root pos := by
  classical
  obtain ⟨-, -, harc, -, -⟩ := h
  let p : Fin D.numEdges → Fin D.numEdges := fun e => (D.existsUnique_prev e).choose
  have hp : ∀ e, D.head (p e) = D.tail e := fun e => (D.existsUnique_prev e).choose_spec.1
  have hpe : ∀ e e', D.head e' = D.tail e → p e = e' := fun e e' h =>
    (D.existsUnique_prev e).unique (hp e) h
  have hinj : Function.Injective p := fun e e' h =>
    (D.existsUnique_next (p e)).unique (hp e).symm (by rw [h]; exact (hp e').symm)
  have hfin : ∀ e, InDisc D U e → ∃ n, ¬InDisc D U (p^[n] e) := by
    intro e he
    obtain ⟨x, hx, hxe⟩ := harc e he
    clear he
    induction hxe with
    | refl => exact ⟨1, hx.2 _ (hp _)⟩
    | @tail b c _ hstep ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨hb, -, hbc | hbc⟩ := hstep
      · refine ⟨n + 1, ?_⟩
        rw [Function.iterate_succ_apply, hpe c b hbc.symm]
        exact hn
      · rcases n with _ | n
        · exact absurd hb hn
        · refine ⟨n, ?_⟩
          rwa [Function.iterate_succ_apply, hpe b c hbc.symm] at hn
  let pos : Fin D.numEdges → ℕ := fun e =>
    if h : InDisc D U e then Nat.find (hfin e h) else 0
  let root : Fin D.numEdges → Fin D.numEdges := fun e => p^[pos e - 1] e
  have spec : ∀ e, InDisc D U e →
      ¬InDisc D U (p^[pos e] e) ∧ 1 ≤ pos e ∧ ∀ j < pos e, InDisc D U (p^[j] e) := by
    intro e he
    simp only [pos, dif_pos he]
    refine ⟨Nat.find_spec (hfin e he), ?_, fun j hj => not_not.1 (Nat.find_min (hfin e he) hj)⟩
    by_contra h0
    exact Nat.find_spec (hfin e he) (by rw [show Nat.find (hfin e he) = 0 by omega]; exact he)
  have chain : ∀ e, InDisc D U e → ∀ j < pos e, SameArc D U e (p^[j] e) := by
    intro e he j hj
    induction j with
    | zero => exact Relation.ReflTransGen.refl
    | succ j ih =>
      refine (ih (by omega)).tail ⟨(spec e he).2.2 j (by omega), (spec e he).2.2 _ hj, .inr ?_⟩
      rw [Function.iterate_succ_apply', hp]
  have hnext : ∀ e e', InDisc D U e → InDisc D U e' → D.tail e' = D.head e →
      pos e' = pos e + 1 ∧ p e' = e := by
    intro e e' he he' h
    have e₁ := hpe e' e h.symm
    obtain ⟨h₁, h₂, h₃⟩ := spec e he
    refine ⟨?_, e₁⟩
    simp only [pos, dif_pos he'] at h₁ h₂ h₃ ⊢
    rw [Nat.find_eq_iff]
    refine ⟨by rw [Function.iterate_succ_apply, e₁]; exact h₁, fun j hj => not_not.2 ?_⟩
    rcases j with _ | j
    · exact he'
    · rw [Function.iterate_succ_apply, e₁]
      exact h₃ j (by omega)
  have hroot : ∀ e, InDisc D U e → root e ∈ discEntries D U := fun e he => by
    obtain ⟨h₁, h₂, h₃⟩ := spec e he
    refine ⟨h₃ _ (by omega), fun e' h' => ?_⟩
    rw [← hpe _ e' h', ← Function.iterate_succ_apply' p, Nat.succ_eq_add_one,
      Nat.sub_add_cancel h₂]
    exact h₁
  refine ⟨root, pos, ⟨fun e e' he he' h => ?_, hroot, fun e e' he he' hr hpos => ?_,
    fun e e' he he' hr => ?_, fun e he => ?_⟩⟩
  · obtain ⟨e₁, e₂⟩ := hnext e e' he he' h
    refine ⟨?_, e₁⟩
    show p^[pos e' - 1] e' = p^[pos e - 1] e
    obtain ⟨j, hj⟩ : ∃ j, pos e = j + 1 := ⟨pos e - 1, by have := (spec e he).2.1; omega⟩
    rw [e₁, hj, Nat.add_sub_cancel, Function.iterate_succ_apply, e₂, Nat.add_sub_cancel]
  · have : p^[pos e - 1] e = p^[pos e' - 1] e' := hr
    rw [hpos] at this
    exact hinj.iterate _ this
  · refine (chain e he (pos e - 1) (by have := (spec e he).2.1; omega)).trans ?_
    rw [show p^[pos e - 1] e = p^[pos e' - 1] e' from hr]
    exact sameArc_symm (chain e' he' (pos e' - 1) (by have := (spec e' he').2.1; omega))
  · obtain ⟨-, h₂, h₃⟩ := spec e he
    refine ⟨h₂, ?_⟩
    by_cases h1 : pos e = 1
    · exact .inl h1
    · exact .inr ⟨p e, h₃ 1 (by omega), (hp e).symm⟩

/-- Numbers of segments that grow along arcs in the disc and agree on the strands of each crossing
inside. -/
def IsSegmentRank (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) (ρ : Fin D.numEdges → ℕ) : Prop :=
  (∀ e e', InDisc D U e → InDisc D U e' → D.tail e' = D.head e → ρ e < ρ e') ∧
    ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) → ρ (D.overEdge c) = ρ (D.underEdge c)

/-- The height of a piece in its ladder. -/
def ladderLevel : Fin 8 → ℕ :=
  ![0, 0, 2, 2, 1, 3, 4, 4]

/-- Heights grow along the ladder. -/
theorem ladderLevel_lt : ∀ i j : Fin 8, ladderTarget i = ladderSource j →
    ladderLevel i < ladderLevel j := by
  decide

/-- Pieces at a corner start at the foot of a strand. -/
theorem ladderSource_lt_four : ∀ i : Fin 8, ladderSource i < 4 →
    i = 0 ∧ ladderSource i = 0 ∨ i = 1 ∧ ladderSource i = 1 := by
  decide

/-- Pieces that end at a corner end at the head of a strand. -/
theorem ladderTarget_lt_four : ∀ i : Fin 8, ladderTarget i < 4 →
    i = 6 ∧ ladderTarget i = 2 ∨ i = 7 ∧ ladderTarget i = 3 := by
  decide

/-- The strands at a crossing inside have the rank of the crossing. -/
theorem IsSegmentRank.strands {ρ : Fin D.numEdges → ℕ} (h : IsSegmentRank D U m ρ)
    {c : Fin D.numCrossings} (hc : m ≤ (c : ℕ)) :
    ρ (D.leftStrand c) = ρ (D.overEdge c) ∧ ρ (D.rightStrand c) = ρ (D.overEdge c) := by
  rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;> rw [hl, hr]
  exacts [⟨rfl, (h.2 c hc).symm⟩, ⟨(h.2 c hc).symm, rfl⟩]

/-- The strands at a crossing inside lie in the disc. -/
theorem inDisc_strands (hD : FitsDisc D U m) {c : Fin D.numCrossings} (hc : m ≤ (c : ℕ)) :
    InDisc D U (D.leftStrand c) ∧ InDisc D U (D.rightStrand c) := by
  obtain ⟨ho, hu⟩ := hD.2.2.2 c hc
  rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;> rw [hl, hr]
  exacts [⟨ho, hu⟩, ⟨hu, ho⟩]

/-- The foot of a strand of a crossing inside. -/
theorem node_source_eq (hD : FitsDisc D U m) {ρ : Fin D.numEdges → ℕ}
    (h : IsSegmentRank D U m ρ) {c : Fin D.numCrossings} (hc : m ≤ (c : ℕ)) {k : Fin 8}
    (hk : ladderSource k < 4) :
    ∃ s, InDisc D U s ∧ ρ s = ρ (D.overEdge c) ∧ D.node c (ladderSource k) = D.tail s := by
  rcases ladderSource_lt_four k hk with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
  · exact ⟨_, (inDisc_strands hD hc).1, (h.strands hc).1, rfl⟩
  · exact ⟨_, (inDisc_strands hD hc).2, (h.strands hc).2, rfl⟩

/-- The head of a strand of a crossing inside. -/
theorem node_target_eq (hD : FitsDisc D U m) {ρ : Fin D.numEdges → ℕ}
    (h : IsSegmentRank D U m ρ) {c : Fin D.numCrossings} (hc : m ≤ (c : ℕ)) {k : Fin 8}
    (hk : ladderTarget k < 4) :
    ∃ s, InDisc D U s ∧ ρ s = ρ (D.overEdge c) ∧ D.node c (ladderTarget k) = D.head s := by
  rcases ladderTarget_lt_four k hk with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
  · exact ⟨_, (inDisc_strands hD hc).1, (h.strands hc).1, rfl⟩
  · exact ⟨_, (inDisc_strands hD hc).2, (h.strands hc).2, rfl⟩

/-- **Ranked segments give ranked resolutions.** -/
theorem IsSegmentRank.isRankedInside_resolution {ρ : Fin D.numEdges → ℕ}
    (h : IsSegmentRank D U m ρ) (hU : StrictConvex ℝ U) (hint : (interior U).Nonempty)
    (hD : FitsDisc D U m) (r : D.State) : IsRankedInside U (D.resolution r) := by
  let σ : D.Piece → ℕ :=
    Sum.elim (fun e => 10 * ρ e) fun x => 10 * ρ (D.overEdge x.1) + ladderLevel x.2
  refine ⟨fun i => σ (D.pieceAt r i), fun i i' hj hi hi' => ?_⟩
  change D.pieceHead (D.pieceAt r i') = D.pieceTail (D.pieceAt r i) at hj
  simp only [LeavesDisc, not_or, not_not] at hi hi'
  change D.pieceTail (D.pieceAt r i) ∈ U ∧ D.pieceHead (D.pieceAt r i) ∈ U at hi
  change D.pieceTail (D.pieceAt r i') ∈ U ∧ D.pieceHead (D.pieceAt r i') ∈ U at hi'
  show σ (D.pieceAt r i') < σ (D.pieceAt r i)
  have inside : ∀ c k, D.pieceTail (.inr (c, k)) ∈ U → D.pieceHead (.inr (c, k)) ∈ U →
      m ≤ (c : ℕ) := fun c k h₁ h₂ => by
    by_contra hc
    have hout := fun {z : ℝ × ℝ} (hz : z ∈ interior (convexHull ℝ (corners D c))) =>
      notMem_of_mem_interior hU.convex hint (hD.2.2.1 c (not_le.1 hc)) hz
    rcases (piece_mem_interior c k).1 with q | q
    exacts [hout q h₁, hout q h₂]
  generalize D.pieceAt r i = x at *
  generalize D.pieceAt r i' = x' at *
  rcases x' with e' | ⟨c', k'⟩ <;> rcases x with e | ⟨c, k⟩
  · have := h.1 e' e hi' hi hj.symm
    show 10 * ρ e' < 10 * ρ e
    omega
  · have hc := inside c k hi.1 hi.2
    by_cases hk : ladderSource k < 4
    · obtain ⟨s, hs, hρ, hn⟩ := node_source_eq hD h hc hk
      have := h.1 e' s hi' hs (hn.symm.trans hj.symm)
      show 10 * ρ e' < 10 * ρ (D.overEdge c) + ladderLevel k
      omega
    · exact absurd hj.symm (D.inner_ne_end c (not_lt.1 hk) e').2
  · have hc := inside c' k' hi'.1 hi'.2
    by_cases hk : ladderTarget k' < 4
    · obtain ⟨s, hs, hρ, hn⟩ := node_target_eq hD h hc hk
      have := h.1 s e hs hi (hj.symm.trans hn)
      have hl : ∀ j, ladderLevel j < 10 := by decide
      have := hl k'
      show 10 * ρ (D.overEdge c') + ladderLevel k' < 10 * ρ e
      omega
    · exact absurd hj (D.inner_ne_end c' (not_lt.1 hk) e).1
  · have hc := inside c k hi.1 hi.2
    have hc' := inside c' k' hi'.1 hi'.2
    change D.node c' (ladderTarget k') = D.node c (ladderSource k) at hj
    show 10 * ρ (D.overEdge c') + ladderLevel k' < 10 * ρ (D.overEdge c) + ladderLevel k
    by_cases hk : ladderTarget k' < 4
    · by_cases hk₂ : ladderSource k < 4
      · obtain ⟨s', hs', hρ', hn'⟩ := node_target_eq hD h hc' hk
        obtain ⟨s, hs, hρ, hn⟩ := node_source_eq hD h hc hk₂
        have := h.1 s' s hs' hs (hn.symm.trans (hj.symm.trans hn'))
        have hl : ∀ j, ladderLevel j < 10 := by decide
        have := hl k'
        omega
      · obtain ⟨-, e⟩ := D.inner_inj (not_lt.1 hk₂) hj.symm
        exact absurd (e ▸ hk) hk₂
    · obtain ⟨rfl, e⟩ := D.inner_inj (not_lt.1 hk) hj
      have := ladderLevel_lt k' k e
      omega

/-- **Without crossings inside every resolution is ranked.** -/
theorem isRankedInside_of_crossingless (hU : StrictConvex ℝ U) (hint : (interior U).Nonempty)
    (hD : FitsDisc D U m) (hs : IsMoveShape D U m a 0) (r : D.State) :
    IsRankedInside U (D.resolution r) := by
  obtain ⟨root, pos, hp⟩ := exists_isArcPlacing hs
  refine IsSegmentRank.isRankedInside_resolution (m := m) (ρ := pos) ⟨fun e e' he he' h => ?_,
    fun c hc => ?_⟩ hU hint hD r
  · have := (hp.next e e' he he' h).2
    omega
  · have := c.2
    have := hs.1
    omega

end FloerLinks.RootValue
