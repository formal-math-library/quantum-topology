/-
Colourings of the webs of the local model, read as lists of masks.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelSteps
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelClasses
import Canon.Lemmas.LinkPoly.FoamEvaluation.CrossingRoundTrip
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepFar

/-!
# Colourings in the local model

A colouring of pieces is constant along each edge of the model and balanced at its nodes, so the
pigments of the edges are those of the three lower legs.  Named in their order, they make every
colouring a list of masks that the model counts, and a coloured step moves the mask of its
membrane round the walk.

* `GlFoam.BraidModel.Reads`: a mask reads a set of pigments.
* `GlFoam.DrawnDiagram.ReadsEdges`: masks read the pigments of the edges.
* `GlFoam.DrawnDiagram.IsBraidWord.exists_readsEdges`: every colouring is read by a listed one.
* `GlFoam.DrawnDiagram.IsBraidWord.exists_moved`, `GlFoam.DrawnDiagram.IsBraidWord.exists_step`:
  coloured steps are the moves of masks.
-/

namespace GlFoam

open BraidModel

namespace BraidModel

variable {C : Type*}

/-- Different local pigments have different names. -/
def IsNaming (idx : C → ℕ) : Prop :=
  ∀ i j, idx i < 3 → idx i = idx j → i = j

/-- The mask `s` says which pigments are in `T`, all of them local. -/
structure Reads (idx : C → ℕ) (T : Finset C) (s : ℕ) : Prop where
  /-- The pigments of the set are those whose bits are there. -/
  mem_iff : ∀ i, i ∈ T ↔ hasBit s (idx i) = true
  /-- A bit is the name of a local pigment. -/
  used : ∀ t, hasBit s t = true → t < 3 ∧ ∃ i, idx i = t

/-- The bits of a union. -/
theorem hasBit_or (s u t : ℕ) : hasBit (s ||| u) t = (hasBit s t || hasBit u t) :=
  Nat.testBit_or s u t

/-- The bits of a sum modulo two. -/
theorem hasBit_xor (s u t : ℕ) : hasBit (s ^^^ u) t = (hasBit s t).xor (hasBit u t) :=
  Nat.testBit_xor s u t

/-- The bits of a mask are below three. -/
theorem size_eq_card (s : ℕ) :
    size s = ((Finset.range 3).filter fun t => hasBit s t = true).card := by
  rw [size, ← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range]

namespace Reads

variable {idx : C → ℕ} {T U : Finset C} {s u : ℕ}

/-- The pigments of a set that is read are local. -/
theorem idx_lt (h : Reads idx T s) {i : C} (hi : i ∈ T) : idx i < 3 :=
  (h.used _ ((h.mem_iff i).1 hi)).1

/-- A mask that reads is below eight. -/
theorem lt_eight (h : Reads idx T s) : s < 8 :=
  Nat.lt_pow_two_of_testBit (n := 3) s fun t ht =>
    Bool.eq_false_iff.2 fun e => absurd (h.used t e).1 (by omega)

/-- One mask reads a set. -/
theorem eq (h : Reads idx T s) (h' : Reads idx T u) : s = u := by
  refine Nat.eq_of_testBit_eq fun t => Bool.eq_iff_iff.2 ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨i, rfl⟩ := (h.used t e).2
    exact (h'.mem_iff i).1 ((h.mem_iff i).2 e)
  · obtain ⟨i, rfl⟩ := (h'.used t e).2
    exact (h.mem_iff i).1 ((h'.mem_iff i).2 e)

/-- A mask reads one set. -/
theorem ext (h : Reads idx T s) (h' : Reads idx U s) : T = U :=
  Finset.ext fun i => (h.mem_iff i).trans (h'.mem_iff i).symm

/-- The mask has as many bits as the set has pigments. -/
theorem card_eq (h : Reads idx T s) (hn : IsNaming idx) : T.card = size s := by
  rw [size_eq_card]
  refine Finset.card_bij (fun i _ => idx i) (fun i hi => ?_)
    (fun i hi j _ e => hn i j (h.idx_lt hi) e) fun t ht => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (h.idx_lt hi), (h.mem_iff i).1 hi⟩
  · obtain ⟨i, rfl⟩ := (h.used t (Finset.mem_filter.1 ht).2).2
    exact ⟨i, (h.mem_iff i).2 (Finset.mem_filter.1 ht).2, rfl⟩

/-- Disjoint sets have masks without a common bit, and conversely. -/
theorem and_eq_zero_iff (h : Reads idx T s) (h' : Reads idx U u) :
    s &&& u = 0 ↔ ∀ i ∈ U, i ∉ T := by
  refine ⟨fun e i hU hT => ?_, fun e => Nat.eq_of_testBit_eq fun t => ?_⟩
  · have := congrArg (fun z : ℕ => z.testBit (idx i)) e
    simp only [Nat.testBit_and, Nat.zero_testBit,
      show s.testBit (idx i) = true from (h.mem_iff i).1 hT,
      show u.testBit (idx i) = true from (h'.mem_iff i).1 hU, Bool.and_self, Bool.true_eq_false]
      at this
  · rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
    by_contra hb
    simp only [not_or, Bool.not_eq_false] at hb
    obtain ⟨i, rfl⟩ := (h.used t hb.1).2
    exact e i ((h'.mem_iff i).2 hb.2) ((h.mem_iff i).2 hb.1)

/-- A subset has a mask of some of the bits, and conversely. -/
theorem and_eq_iff (h : Reads idx T s) (h' : Reads idx U u) : s &&& u = u ↔ U ⊆ T := by
  refine ⟨fun e i hU => (h.mem_iff i).2 ?_, fun e => Nat.eq_of_testBit_eq fun t => ?_⟩
  · have hb : (s &&& u).testBit (idx i) = true := by
      rw [e]
      exact (h'.mem_iff i).1 hU
    rw [Nat.testBit_and, Bool.and_eq_true] at hb
    exact hb.1
  · rw [Nat.testBit_and, Bool.and_eq_right_iff_imp]
    intro hb
    obtain ⟨i, rfl⟩ := (h'.used t hb).2
    exact (h.mem_iff i).1 (e ((h'.mem_iff i).2 hb))

variable [DecidableEq C]

/-- Sets that are added have masks that are added. -/
theorem union (h : Reads idx T s) (h' : Reads idx U u) : Reads idx (T ∪ U) (s ||| u) where
  mem_iff i := by rw [Finset.mem_union, h.mem_iff, h'.mem_iff, hasBit_or, Bool.or_eq_true]
  used t ht := by
    rw [hasBit_or, Bool.or_eq_true] at ht
    exact ht.elim (h.used t) (h'.used t)

/-- A subset is taken away by removing its bits. -/
theorem sdiff (h : Reads idx T s) (h' : Reads idx U u) (hU : U ⊆ T) :
    Reads idx (T \ U) (s ^^^ u) where
  mem_iff i := by
    rw [Finset.mem_sdiff, hasBit_xor]
    have := fun e => (h.mem_iff i).1 (hU ((h'.mem_iff i).2 e))
    rw [h.mem_iff, h'.mem_iff]
    revert this
    cases hasBit s (idx i) <;> cases hasBit u (idx i) <;> simp
  used t ht := by
    rw [hasBit_xor] at ht
    cases hs : hasBit s t
    · rw [hs, Bool.false_xor] at ht
      exact h'.used t ht
    · exact h.used t hs

end Reads

variable {idx : C → ℕ} {T : Finset C}

/-- A set of local pigments is read by a mask. -/
theorem exists_reads [DecidableEq C] (hn : IsNaming idx) (hT : ∀ i ∈ T, idx i < 3) :
    ∃ s, Reads idx T s := by
  classical
  refine ⟨Nat.ofBits fun t : Fin 3 => decide (∃ i ∈ T, idx i = t), ⟨fun i => ?_, fun t ht => ?_⟩⟩
  · simp only [hasBit, Nat.testBit_ofBits]
    constructor
    · intro hi
      rw [dif_pos (hT i hi), decide_eq_true_eq]
      exact ⟨i, hi, rfl⟩
    · intro e
      split_ifs at e with hl
      obtain ⟨j, hj, e'⟩ := of_decide_eq_true e
      exact hn j i (hT j hj) e' ▸ hj
  · simp only [hasBit, Nat.testBit_ofBits] at ht
    split_ifs at ht with hl
    obtain ⟨j, -, e'⟩ := of_decide_eq_true ht
    exact ⟨hl, j, e'⟩

/-- A mask whose bits are names is read off a set. -/
theorem exists_reads_of_used [Fintype C] {s : ℕ}
    (h : ∀ t, hasBit s t = true → t < 3 ∧ ∃ i, idx i = t) : ∃ T : Finset C, Reads idx T s :=
  ⟨Finset.univ.filter fun i => hasBit s (idx i) = true, fun i => by simp, h⟩

/-- The mask of one pigment. -/
theorem reads_singleton [DecidableEq C] (hn : IsNaming idx) {i : C} (hi : idx i < 3) :
    Reads idx {i} (2 ^ idx i) where
  mem_iff j := by
    simp only [Finset.mem_singleton, hasBit, Nat.testBit_two_pow, decide_eq_true_eq]
    exact ⟨fun e => e ▸ rfl, fun e => (hn i j hi e).symm⟩
  used t ht := by
    simp only [hasBit, Nat.testBit_two_pow, decide_eq_true_eq] at ht
    exact ⟨ht ▸ hi, i, ht⟩

/-- An entry of a table on the edges. -/
theorem getD_map_range {f : ℕ → ℕ} {k : ℕ} (hk : k < 27) :
    ((List.range 27).map f).getD k 0 = f k := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

/-- A sum of signs counts both sides. -/
theorem sum_signs {α : Type*} (L : List α) (p q : α → Bool) :
    (L.map fun k => (if p k then (1 : ℤ) else 0) - if q k then 1 else 0).sum =
      ((L.filter p).length : ℤ) - (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons, List.filter_cons]
    cases p a <;> cases q a <;> simp <;> ring

/-- As many on both sides, from a sum of signs. -/
theorem length_filter_eq {L : List ℕ} {p q : ℕ → Bool}
    (h : (L.map fun k => (if p k then (1 : ℤ) else 0) - if q k then 1 else 0).sum = 0) :
    (L.filter p).length = (L.filter q).length := by
  rw [sum_signs] at h
  omega

/-- Every edge but the lower legs starts at a node, after the edges that end there. -/
theorem order_source : ∀ k : Fin 27, k.val ≠ 21 → k.val ≠ 22 → k.val ≠ 23 → source k < 16 ∧
    ∀ k' ∈ edgesAt (source k), target k' = source k →
      (order.map Prod.fst).idxOf k' < (order.map Prod.fst).idxOf k.val := by
  decide +kernel

end BraidModel

namespace DrawnDiagram

variable (D : DrawnDiagram) {N : ℕ} (c : Fin 4 → Fin D.numCrossings)

/-- The first piece of an edge. -/
def firstPiece (k : ℕ) : D.Piece :=
  .inr (c (endSlots k).1.1, (endSlots k).1.2)

/-- The masks `μ` read the pigments `κ` of the edges by the names `idx`. -/
structure ReadsEdges (idx : Fin N → ℕ) (κ : D.Piece → Finset (Fin N)) (μ : List ℕ) : Prop where
  /-- One mask for each edge. -/
  length : μ.length = 27
  /-- Each reads the pieces of its edge. -/
  reads : ∀ k < 27, ∀ x ∈ D.edgePath c k, Reads idx (κ x) (μ.getD k 0)

variable {D c}

/-- The piece of an edge at a node. -/
def nodePiece (c : Fin 4 → Fin D.numCrossings) (v : Fin 16) (k : ℕ) : D.Piece :=
  .inr (c (nodeCrossing v), slotAt (nodeCrossing v) k)

open Classical in
/-- A colouring is stepped round a walk exactly when each pigment of the membrane follows the flow
of the walk on the pieces. -/
theorem isPigmentStep_iff_walkFlow {n : ℕ} [NeZero n] {s s' : D.State} {g g' : D.Piece → ℕ}
    {hg : D.IsThinning s g} {hg' : D.IsThinning s' g'} {v : Fin n → D.Piece × Bool} {m : ℕ}
    {left : Bool}
    (hs : IsCycleStep (D.pieceWeb hg) (D.pieceWeb hg') m (fun j => D.stepStart (v j)) left)
    (hflow : ∀ x, (g' x : ℤ) = g x + m * D.walkFlow v x)
    (γ : Fin (D.pieceWeb hg).numEdges → Finset (Fin N))
    (γ' : Fin (D.pieceWeb hg').numEdges → Finset (Fin N)) (S : Finset (Fin N)) :
    IsPigmentStep γ γ' S (fun j => D.stepStart (v j)) ↔
      ∀ x i, (if i ∈ D.webColour g' γ' x then (1 : ℤ) else 0) =
        (if i ∈ D.webColour g γ x then 1 else 0) + if i ∈ S then D.walkFlow v x else 0 := by
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast hs.pos.ne'
  have hturn : ∀ p q, polygonTurns (fun j => D.stepStart (v j)) p q =
      ∑ x, D.walkFlow v x * D.pieceSign x p q := by
    intro p q
    have e := hs.netFlow_eq p q
    rw [netFlow_pieceWeb, netFlow_pieceWeb] at e
    simp only [hflow, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at e
    exact (mul_left_cancel₀ hm (add_left_cancel e)).symm
  have hinv : ∀ x, ¬ D.IsValidPiece x → D.walkFlow v x = 0 := fun x hx => by
    have e := hflow x
    rw [hg.of_not_valid hx, hg'.of_not_valid hx] at e
    exact (mul_eq_zero.1 (by linarith : (m : ℤ) * D.walkFlow v x = 0)).resolve_left hm
  constructor
  · intro h x i
    by_cases hx : D.IsValidPiece x
    · have e := h i (D.pieceTail x) (D.pieceHead x)
      rwa [pigmentFlow_pieceWeb hg', pigmentFlow_pieceWeb hg, hturn,
        D.sum_pieceSign (fun y hy => by
          simp [webColour_of_absent (g := g') γ' (hg'.of_not_valid hy)]) hx,
        D.sum_pieceSign (fun y hy => by
          simp [webColour_of_absent (g := g) γ (hg.of_not_valid hy)]) hx,
        D.sum_pieceSign hinv hx] at e
    · simp [webColour_of_absent (g := g) γ (hg.of_not_valid hx),
        webColour_of_absent (g := g') γ' (hg'.of_not_valid hx), hinv x hx]
  · intro h i p q
    rw [pigmentFlow_pieceWeb hg', pigmentFlow_pieceWeb hg]
    simp only [h _ i, add_mul, Finset.sum_add_distrib]
    split_ifs <;> simp [hturn]

namespace IsBraidWord

variable (h : D.IsBraidWord c) {s : D.State} {g : D.Piece → ℕ}
  {κ : D.Piece → Finset (Fin N)}
include h

/-- The first piece is on its edge. -/
theorem firstPiece_mem {k : ℕ} (hk : k < 27) : D.firstPiece c k ∈ D.edgePath c k :=
  List.mem_of_mem_head? (by rw [(h.edgePath_ends k hk).1]; rfl)

/-- The piece at a node is on its edge. -/
theorem nodePiece_mem {v : Fin 16} {k : ℕ} (hk : k ∈ edgesAt v) :
    nodePiece c v k ∈ D.edgePath c k := by
  have hlt := (edgesAt_lt v.val v.isLt k hk).1
  obtain ⟨k', hk', hs, hm⟩ := h.exists_edge (nodeCrossing v) (slotAt (nodeCrossing v) k)
  have key : ∀ v : Fin 16, ∀ k ∈ edgesAt v.val,
      (nodeCrossing v, slotAt (nodeCrossing v) k) ∈ slotTable.getD k [] := by
    decide +kernel
  exact slotTable_unique hk' hlt hs (key v k hk) ▸ hm

/-- **One colour on each edge.** -/
theorem eq_firstPiece (hκ : D.IsPieceColouring g κ) (hg : D.IsThinning s g) {k : ℕ} (hk : k < 27)
    {x : D.Piece} (hx : x ∈ D.edgePath c k) : κ x = κ (D.firstPiece c k) := by
  have hf := h.firstPiece_mem hk
  by_cases hA : 16 ≤ k ∧ k < 21
  · rw [edgePath, if_pos hA] at hx hf
    have key : ∀ y ∈ D.arcPath (c (edgeArc k).1, (edgeArc k).2),
        κ y = κ (D.exitPiece (c (edgeArc k).1, (edgeArc k).2)) := by
      intro y hy
      simp only [arcPath, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | hy | rfl
      exacts [rfl, hκ.eq_of_mem_plainRun hg hy, hκ.entryPiece_arcEnd hg _]
    rw [key x hx, key _ hf]
  · rw [edgePath, if_neg hA] at hx hf
    have : ∀ k : Fin 27, ¬(16 ≤ k.val ∧ k.val < 21) → ∀ a ∈ slotTable.getD k [],
        ∀ b ∈ slotTable.getD k.val [], a = b := by
      decide
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hf
    rw [← e, this ⟨k, hk⟩ hA a ha b hb]

open Classical in
/-- **Balance at a node.** -/
theorem sum_node (hκ : D.IsPieceColouring g κ) (hg : D.IsThinning s g) (v : Fin 16) (i : Fin N) :
    ((edgesAt v).map fun k => (if i ∈ κ (D.firstPiece c k) ∧ target k = v then (1 : ℤ) else 0) -
      if i ∈ κ (D.firstPiece c k) ∧ source k = v then 1 else 0).sum = 0 := by
  obtain ⟨hinj, hcover, hslot⟩ :=
    (⟨(by decide +kernel : ∀ v : Fin 16, ∀ k ∈ edgesAt v.val, ∀ k' ∈ edgesAt v.val,
        slotAt (nodeCrossing v) k = slotAt (nodeCrossing v) k' → k = k') v,
      (by decide +kernel : ∀ v : Fin 16, ∀ j : Fin 8,
        (ladderSource j = nodePlace v ∨ ladderTarget j = nodePlace v) →
          ∃ k ∈ edgesAt v.val, slotAt (nodeCrossing v) k = j) v,
      (by decide +kernel : ∀ v : Fin 16, ∀ k ∈ edgesAt v.val,
        (ladderSource (slotAt (nodeCrossing v) k) = nodePlace v ↔ source k = v.val) ∧
        (ladderTarget (slotAt (nodeCrossing v) k) = nodePlace v ↔ target k = v.val)) v⟩ :
      _ ∧ _ ∧ _)
  have hnd := (edgesAt_lt v.val v.isLt ((edgesAt v.val).headD 0) ((by decide : ∀ v : Fin 16,
    (edgesAt v.val).headD 0 ∈ edgesAt v.val) v)).2
  have hf := hκ.flow (D.modelNode c v) i
  rw [← Finset.sum_subset (s₁ := (edgesAt v.val).toFinset.image (nodePiece c v))
    (Finset.subset_univ _) (fun x _ hx => ?_),
    Finset.sum_image (g := nodePiece c v) (fun k hk k' hk' e => hinj k (List.mem_toFinset.1 hk) k'
      (List.mem_toFinset.1 hk') (Prod.ext_iff.1 (Sum.inr_injective e)).2),
    List.sum_toFinset _ hnd] at hf
  · refine Eq.trans (congrArg List.sum (List.map_congr_left fun k hk => ?_)) hf
    rw [h.eq_firstPiece hκ hg (edgesAt_lt v.val v.isLt k hk).1 (h.nodePiece_mem hk)]
    have ht : D.pieceTail (nodePiece c v k) = D.modelNode c v ↔ source k = v.val :=
      (D.node_injective _).eq_iff.trans (hslot k hk).1
    have hh : D.pieceHead (nodePiece c v k) = D.modelNode c v ↔ target k = v.val :=
      (D.node_injective _).eq_iff.trans (hslot k hk).2
    simp only [ht, hh, mul_sub, mul_ite, mul_one, mul_zero, ite_and]
    split_ifs <;> rfl
  · by_cases hp : D.pieceTail x = D.modelNode c v ∨ D.pieceHead x = D.modelNode c v
    · obtain ⟨j, rfl, hj⟩ := IsBraidWord.piece_at_node hp
      obtain ⟨k, hk, rfl⟩ := hcover j hj
      exact absurd (Finset.mem_image.2 ⟨k, List.mem_toFinset.2 hk, rfl⟩) hx
    · rw [not_or] at hp
      simp [hp.1, hp.2]

/-- **All pigments come from the lower legs.** -/
theorem mem_legs (hκ : D.IsPieceColouring g κ) (hg : D.IsThinning s g) {k : ℕ} (hk : k < 27)
    {i : Fin N} (hi : i ∈ κ (D.firstPiece c k)) :
    i ∈ κ (D.firstPiece c 21) ∨ i ∈ κ (D.firstPiece c 22) ∨ i ∈ κ (D.firstPiece c 23) := by
  classical
  generalize hn : (order.map Prod.fst).idxOf k = n
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    by_cases h1 : k = 21
    · exact Or.inl (h1 ▸ hi)
    by_cases h2 : k = 22
    · exact Or.inr (Or.inl (h2 ▸ hi))
    by_cases h3 : k = 23
    · exact Or.inr (Or.inr (h3 ▸ hi))
    obtain ⟨hv, hlow⟩ := order_source ⟨k, hk⟩ h1 h2 h3
    have hmem : k ∈ edgesAt (source k) := (mem_edgesAt _ hv k hk).2 (Or.inl rfl)
    by_contra hno
    have hsum := h.sum_node hκ hg ⟨source k, hv⟩ i
    have hzero : ∀ k' ∈ edgesAt (source k),
        ¬(i ∈ κ (D.firstPiece c k') ∧ target k' = source k) := fun k' hk' e =>
      hno (ih _ (hn ▸ hlow k' hk' e.2) (edgesAt_lt _ hv k' hk').1 e.1 rfl)
    have hpos : (1 : ℤ) ≤ ((edgesAt (source k)).map fun k' =>
        if i ∈ κ (D.firstPiece c k') ∧ source k' = source k then (1 : ℤ) else 0).sum := by
      refine List.single_le_sum (fun x hx => ?_) 1 (List.mem_map.2 ⟨k, hmem, if_pos ⟨hi, rfl⟩⟩)
      obtain ⟨k', -, rfl⟩ := List.mem_map.1 hx
      split_ifs <;> simp
    rw [List.map_congr_left (g := fun k' =>
        -(if i ∈ κ (D.firstPiece c k') ∧ source k' = source k then (1 : ℤ) else 0))
      fun k' hk' => by rw [if_neg (hzero k' hk'), zero_sub],
      show ((edgesAt (source k)).map fun k' =>
        -(if i ∈ κ (D.firstPiece c k') ∧ source k' = source k then (1 : ℤ) else 0)) =
          ((edgesAt (source k)).map fun k' =>
            if i ∈ κ (D.firstPiece c k') ∧ source k' = source k then (1 : ℤ) else 0).map Neg.neg by
        rw [List.map_map]; rfl, ← List.sum_neg] at hsum
    omega

variable {idx : Fin N → ℕ} {μ : List ℕ}

/-- The masks of a colouring are conserved. -/
theorem conserved_of_readsEdges (hκ : D.IsPieceColouring g κ) (hg : D.IsThinning s g)
    (hμ : D.ReadsEdges c idx κ μ) {v : ℕ} (hv : v < 16) :
    conserved μ v = true := by
  classical
  rw [conserved, List.all_eq_true]
  intro a _
  rw [beq_iff_eq]
  by_cases ha : a < 3 ∧ ∃ i, idx i = a
  · obtain ⟨i, rfl⟩ := ha.2
    refine length_filter_eq (Eq.trans (congrArg List.sum (List.map_congr_left fun k hk => ?_))
      (h.sum_node hκ hg ⟨v, hv⟩ i))
    have hlt := (edgesAt_lt v hv k hk).1
    have hm := (hμ.reads k hlt _ (h.firstPiece_mem hlt)).mem_iff i
    simp only [Bool.and_eq_true, beq_iff_eq, and_comm (a := target k = v),
      and_comm (a := source k = v), ← hm]
  · refine congrArg List.length (List.filter_congr fun k hk => ?_)
    have hlt := (edgesAt_lt v hv k hk).1
    have hb : hasBit (μ.getD k 0) a = false := Bool.eq_false_iff.2 fun e =>
      ha ((hμ.reads k hlt _ (h.firstPiece_mem hlt)).used a e)
    rw [hb, Bool.and_false, Bool.and_false]

/-- A colouring whose lower legs carry local pigments only is read by masks. -/
theorem exists_readsEdges_of_legs (hκ : D.IsPieceColouring g κ) (hg : D.IsThinning s g)
    (hn : IsNaming idx)
    (hlegs : ∀ k ∈ [21, 22, 23], ∀ i ∈ κ (D.firstPiece c k), idx i < 3) :
    ∃ μ, D.ReadsEdges c idx κ μ := by
  have hall : ∀ k, ∃ u, k < 27 → Reads idx (κ (D.firstPiece c k)) u := by
    intro k
    by_cases hk : k < 27
    · obtain ⟨u, hu⟩ := exists_reads hn (T := κ (D.firstPiece c k)) fun i hi => by
        rcases h.mem_legs hκ hg hk hi with e | e | e
        exacts [hlegs 21 (by simp) i e, hlegs 22 (by simp) i e, hlegs 23 (by simp) i e]
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun e => absurd e hk⟩
  choose f hf using hall
  refine ⟨(List.range 27).map f, by simp, fun k hk x hx => ?_⟩
  rw [getD_map_range hk, h.eq_firstPiece hκ hg hk hx]
  exact hf k hk

/-- **Every colouring is read by a listed one.**  The pigments of the lower legs are named in
their order. -/
theorem exists_readsEdges {gl : List ℕ} (hκ : D.IsPieceColouring g κ) (hg : D.IsThinning s g)
    (hgl : ∀ k < 27, g (D.firstPiece c k) = gl.getD k 0) (hleg : ∀ k, 21 ≤ k → k < 27 →
      gl.getD k 0 = 1) :
    ∃ idx μ, IsNaming idx ∧ (∀ i, idx i < 4) ∧ D.ReadsEdges c idx κ μ ∧ μ ∈ colourings gl := by
  classical
  have hone : ∀ k, 21 ≤ k → k < 27 → ∃ i, κ (D.firstPiece c k) = {i} := fun k h1 h2 =>
    Finset.card_eq_one.1 (((hκ.card _).trans (hgl k h2)).trans (hleg k h1 h2))
  obtain ⟨a, ha⟩ := hone 21 le_rfl (by norm_num)
  obtain ⟨b, hb⟩ := hone 22 (by norm_num) (by norm_num)
  obtain ⟨e, he⟩ := hone 23 (by norm_num) (by norm_num)
  let idx : Fin N → ℕ := fun i => if i = a then 0 else if i = b then 1 else if i = e then 2 else 3
  have hn : IsNaming idx := fun i j hi hij => by
    simp only [idx] at hi hij
    split_ifs at hi hij <;> omega
  obtain ⟨μ, hμ⟩ := h.exists_readsEdges_of_legs hκ hg hn fun k hk i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
      simp only [ha, hb, he, Finset.mem_singleton] at hi <;> subst hi <;> simp only [idx] <;>
        split_ifs <;> omega
  refine ⟨idx, μ, hn, fun i => by simp only [idx]; split_ifs <;> omega, hμ,
    mem_colourings hμ.length (fun k hk => ?_)
    fun v hv => h.conserved_of_readsEdges hκ hg hμ hv⟩
  have hread := hμ.reads k hk _ (h.firstPiece_mem hk)
  have hsize : size (μ.getD k 0) = gl.getD k 0 := by
    rw [← hread.card_eq hn, hκ.card, hgl k hk]
  have hsingle : ∀ i, κ (D.firstPiece c k) = {i} → μ.getD k 0 = 2 ^ idx i := fun i hi => by
    rw [hi] at hread
    exact hread.eq (reads_singleton hn (hread.idx_lt (Finset.mem_singleton_self i)))
  rw [choices, List.mem_filter]
  refine ⟨?_, by simpa using hsize⟩
  split_ifs with h1 h2 h3
  · subst h1
    rw [hsingle a ha]
    simp [idx]
  · subst h2
    simp only [hsingle b hb, idx]
    split_ifs <;> simp_all
  · subst h3
    simp only [hsingle e he, idx]
    split_ifs <;> simp_all
  · exact List.mem_range.2 hread.lt_eight

section Step

variable {r : D.State} {st : Step} {gl : List ℕ} [NeZero (D.edgeWalk c st.walk).length]
  (hgl : isWeb gl = true) (hst : st.fits gl = true)

include hgl hst

/-- The flow of the walk on an edge. -/
theorem walkFlow_edge (r : D.State) {k : ℕ} (hk : k < 27) {x : D.Piece} (hx : x ∈ D.edgePath c k) :
    D.walkFlow (D.edgeWalk c st.walk).get x =
      if (k, true) ∈ st.walk then 1 else if (k, false) ∈ st.walk then -1 else 0 := by
  obtain ⟨-, hm, -, hw, -, -⟩ := IsBraidWord.fits_spec hst
  have e := h.modelThickness_web r hgl hst x
  rw [h.modelThickness_edge r _ hk hx, h.modelThickness_edge r _ hk hx, Step.web,
    getD_map_range hk] at e
  have hm' : (st.m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [List.contains_iff_mem] at e
  refine mul_left_cancel₀ hm' ?_
  split_ifs at e ⊢ with h1 h2
  · push_cast at e
    linarith
  · rw [Nat.cast_sub ((hw _ h2).2 rfl)] at e
    linarith
  · linarith

/-- Off the edges nothing flows. -/
theorem walkFlow_outer (r : D.State) {x : D.Piece} (hx : ∀ k < 27, x ∉ D.edgePath c k) :
    D.walkFlow (D.edgeWalk c st.walk).get x = 0 := by
  have e := h.modelThickness_web r hgl hst x
  rw [IsBraidWord.modelThickness_outer r _ hx, IsBraidWord.modelThickness_outer r _ hx] at e
  have hm : (st.m : ℤ) ≠ 0 := by exact_mod_cast (IsBraidWord.fits_spec hst).2.1.ne'
  exact (mul_eq_zero.1 (by linarith :
    (st.m : ℤ) * D.walkFlow (D.edgeWalk c st.walk).get x = 0)).resolve_left hm

variable {idx : Fin N → ℕ} {μ : List ℕ} (hn : IsNaming idx)
  (hκ : D.IsPieceColouring (D.modelThickness c r gl) κ) (hμ : D.ReadsEdges c idx κ μ)

include hn hκ hμ

omit hκ in
/-- **A coloured step moves a mask.** -/
theorem exists_step {κ' : D.Piece → Finset (Fin N)} {S : Finset (Fin N)} {s' : D.State}
    (hg' : D.IsThinning s' (D.modelThickness c r (st.web gl)))
    (hκ' : D.IsPieceColouring (D.modelThickness c r (st.web gl)) κ') (hS : S.card = st.m)
    (hstep : ∀ x i, (if i ∈ κ' x then (1 : ℤ) else 0) = (if i ∈ κ x then 1 else 0) +
      if i ∈ S then D.walkFlow (D.edgeWalk c st.walk).get x else 0) :
    ∃ u, Reads idx S u ∧ size u = st.m ∧ canMove st.walk u μ = true ∧
      D.ReadsEdges c idx κ' ((List.range 27).map (movedMask st.walk u μ)) := by
  classical
  obtain ⟨hne, -, hnd, hw, -, -⟩ := IsBraidWord.fits_spec hst
  have hexcl : ∀ {k}, (k, true) ∈ st.walk → (k, false) ∉ st.walk := fun h1 h2 => by
    simpa using List.inj_on_of_nodup_map hnd h1 h2 rfl
  have hup : ∀ {k}, (k, true) ∈ st.walk → ∀ {x}, x ∈ D.edgePath c k →
      (∀ i ∈ S, i ∉ κ x) ∧ κ' x = κ x ∪ S := fun {k} h1 {x} hx => by
    have hk : k < 27 := by have := (hw _ h1).1; simp at this; omega
    have key : ∀ i, (if i ∈ κ' x then (1 : ℤ) else 0) =
        (if i ∈ κ x then 1 else 0) + if i ∈ S then 1 else 0 := fun i => by
      rw [hstep, h.walkFlow_edge hgl hst r hk hx, if_pos h1]
    refine ⟨fun i hi hin => ?_, Finset.ext fun i => ?_⟩ <;> have := key i
    · rw [if_pos hin, if_pos hi] at this
      split_ifs at this <;> omega
    · rw [Finset.mem_union]
      split_ifs at this <;> first | omega | tauto
  have hdown : ∀ {k}, (k, false) ∈ st.walk → ∀ {x}, x ∈ D.edgePath c k →
      S ⊆ κ x ∧ κ' x = κ x \ S := fun {k} h1 {x} hx => by
    have hk : k < 27 := by have := (hw _ h1).1; simp at this; omega
    have key : ∀ i, (if i ∈ κ' x then (1 : ℤ) else 0) =
        (if i ∈ κ x then 1 else 0) + if i ∈ S then -1 else 0 := fun i => by
      rw [hstep, h.walkFlow_edge hgl hst r hk hx, if_neg fun e => hexcl e h1, if_pos h1]
    refine ⟨fun i hi => ?_, Finset.ext fun i => ?_⟩ <;> have := key i
    · rw [if_pos hi] at this
      split_ifs at this <;> omega
    · rw [Finset.mem_sdiff]
      split_ifs at this <;> first | omega | tauto
  have hstay : ∀ {k}, (k, true) ∉ st.walk → (k, false) ∉ st.walk → k < 27 →
      ∀ {x}, x ∈ D.edgePath c k → κ' x = κ x := fun {k} h1 h2 hk {x} hx => Finset.ext fun i => by
    have := hstep x i
    rw [h.walkFlow_edge hgl hst r hk hx, if_neg h1, if_neg h2, ite_self, add_zero] at this
    split_ifs at this <;> first | omega | tauto
  have hleg : ∀ k < 27, 21 ≤ k → κ' (D.firstPiece c k) = κ (D.firstPiece c k) := fun k hk h21 =>
    hstay (fun e => absurd (hw _ e).1 (not_lt.2 h21)) (fun e => absurd (hw _ e).1 (not_lt.2 h21))
      hk (h.firstPiece_mem hk)
  have hlocal : ∀ k < 27, ∀ i ∈ κ (D.firstPiece c k), idx i < 3 := fun k hk i hi =>
    (hμ.reads k hk _ (h.firstPiece_mem hk)).idx_lt hi
  obtain ⟨μ', hμ'⟩ := h.exists_readsEdges_of_legs hκ' hg' hn fun k hk i hi => by
    have hk' : k < 27 ∧ 21 ≤ k := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      omega
    exact hlocal k hk'.1 i (hleg k hk'.1 hk'.2 ▸ hi)
  obtain ⟨u, hu⟩ := exists_reads hn (T := S) fun i hi => by
    obtain ⟨⟨k, b⟩, L, hL⟩ := List.exists_cons_of_ne_nil hne
    have hb : (k, b) ∈ st.walk := hL ▸ List.mem_cons_self
    have hk : k < 27 := by have := (hw _ hb).1; simp at this; omega
    cases b
    · exact hlocal k hk i ((hdown hb (h.firstPiece_mem hk)).1 hi)
    · refine (hμ'.reads k hk _ (h.firstPiece_mem hk)).idx_lt ?_
      rw [(hup hb (h.firstPiece_mem hk)).2]
      exact Finset.mem_union_right _ hi
  refine ⟨u, hu, (hu.card_eq hn).symm.trans hS, List.all_eq_true.2 ?_,
    by simp, fun k hk x hx => ?_⟩
  · rintro ⟨k, b⟩ hb
    have hk : k < 27 := by have := (hw _ hb).1; simp at this; omega
    have hr := hμ.reads k hk _ (h.firstPiece_mem hk)
    cases b
    · simpa using (hr.and_eq_iff hu).2 (hdown hb (h.firstPiece_mem hk)).1
    · simpa using (hr.and_eq_zero_iff hu).2 (hup hb (h.firstPiece_mem hk)).1
  · rw [getD_map_range hk]
    simp only [movedMask, List.contains_iff_mem]
    split_ifs with h1 h2
    · rw [(hup h1 hx).2]
      exact (hμ.reads k hk x hx).union hu
    · rw [(hdown h2 hx).2]
      exact (hμ.reads k hk x hx).sdiff hu (hdown h2 hx).1
    · rw [hstay h1 h2 hk hx]
      exact hμ.reads k hk x hx

/-- **A mask that can be moved moves the pigments.** -/
theorem exists_moved {u : ℕ} (hu : size u = st.m) (hcan : canMove st.walk u μ = true)
    (hback : ∃ x ∈ st.walk, x.2 = false) {s s' : D.State}
    (hg : D.IsThinning s (D.modelThickness c r gl))
    (hg' : D.IsThinning s' (D.modelThickness c r (st.web gl))) :
    ∃ S κ', Reads idx S u ∧ S.card = st.m ∧
      D.IsPieceColouring (D.modelThickness c r (st.web gl)) κ' ∧
      (∀ x i, (if i ∈ κ' x then (1 : ℤ) else 0) = (if i ∈ κ x then 1 else 0) +
        if i ∈ S then D.walkFlow (D.edgeWalk c st.walk).get x else 0) ∧
      D.ReadsEdges c idx κ' ((List.range 27).map (movedMask st.walk u μ)) := by
  classical
  obtain ⟨-, hm, -, hw, -, -⟩ := IsBraidWord.fits_spec hst
  have hmask : ∀ {k}, (k, true) ∈ st.walk → μ.getD k 0 &&& u = 0 := fun h1 => by
    simpa using List.all_eq_true.1 hcan _ h1
  have hmask' : ∀ {k}, (k, false) ∈ st.walk → μ.getD k 0 &&& u = u := fun h1 => by
    simpa using List.all_eq_true.1 hcan _ h1
  obtain ⟨⟨k₀, b₀⟩, hb₀, hb₀'⟩ := hback
  simp only at hb₀'
  subst hb₀'
  have hk₀ : k₀ < 27 := by have := (hw _ hb₀).1; simp at this; omega
  obtain ⟨S, hS⟩ := exists_reads_of_used (idx := idx) (s := u) fun t ht => by
    refine (hμ.reads k₀ hk₀ _ (h.firstPiece_mem hk₀)).used t ?_
    have : (μ.getD k₀ 0 &&& u).testBit t = true := by rw [hmask' hb₀]; exact ht
    rw [Nat.testBit_and, Bool.and_eq_true] at this
    exact this.1
  let wf := D.walkFlow (D.edgeWalk c st.walk).get
  let κ' : D.Piece → Finset (Fin N) := fun x =>
    if wf x = 1 then κ x ∪ S else if wf x = -1 then κ x \ S else κ x
  have hcases : ∀ x, wf x = 0 ∨ (wf x = 1 ∧ ∀ i ∈ S, i ∉ κ x) ∨ (wf x = -1 ∧ S ⊆ κ x) := by
    intro x
    by_cases hx : ∃ k < 27, x ∈ D.edgePath c k
    · obtain ⟨k, hk, hx⟩ := hx
      have e := h.walkFlow_edge hgl hst r hk hx
      split_ifs at e with h1 h2
      · exact Or.inr (Or.inl ⟨e, ((hμ.reads k hk x hx).and_eq_zero_iff hS).1 (hmask h1)⟩)
      · exact Or.inr (Or.inr ⟨e, ((hμ.reads k hk x hx).and_eq_iff hS).1 (hmask' h2)⟩)
      · exact Or.inl e
    · simp only [not_exists, not_and] at hx
      exact Or.inl (h.walkFlow_outer hgl hst r hx)
  have hind : ∀ x i, (if i ∈ κ' x then (1 : ℤ) else 0) = (if i ∈ κ x then 1 else 0) +
      if i ∈ S then wf x else 0 := fun x i => by
    rcases hcases x with e | ⟨e, hd⟩ | ⟨e, hd⟩
    · simp [κ', e]
    · have := hd i
      simp only [κ', e, if_true, Finset.mem_union]
      by_cases hi : i ∈ S <;> simp [hi, this]
    · have := @hd i
      simp only [κ', e, show (-1 : ℤ) ≠ 1 by norm_num, if_false, if_true, Finset.mem_sdiff]
      by_cases hi : i ∈ S <;> simp [hi, this]
  have hcard : S.card = st.m := (hS.card_eq hn).trans hu
  refine ⟨S, κ', hS, hcard, ⟨fun x => ?_, fun p i => ?_⟩, hind, by simp, fun k hk x hx => ?_⟩
  · have e := h.modelThickness_web r hgl hst x
    rcases hcases x with e' | ⟨e', hd⟩ | ⟨e', hd⟩ <;> simp only [wf] at e' <;> rw [e'] at e
    · simp only [κ', wf, e', show (0 : ℤ) ≠ 1 by norm_num, show (0 : ℤ) ≠ -1 by norm_num, if_false,
        hκ.card]
      omega
    · simp only [κ', wf, e', if_true]
      rw [Finset.card_union_of_disjoint
        (Finset.disjoint_right.2 fun i hi => hd i hi), hκ.card, hcard]
      omega
    · simp only [κ', wf, e', show (-1 : ℤ) ≠ 1 by norm_num, if_false, if_true]
      rw [Finset.card_sdiff_of_subset hd, hκ.card, hcard]
      omega
  · simp only [hind _ i, add_mul, Finset.sum_add_distrib, hκ.flow p i, zero_add]
    split_ifs
    · have e := hg'.flow p
      simp only [h.modelThickness_web r hgl hst, add_mul, Finset.sum_add_distrib, hg.flow p,
        zero_add, mul_assoc, ← Finset.mul_sum, mul_eq_zero] at e
      exact e.resolve_left (by exact_mod_cast hm.ne')
    · simp
  · rw [getD_map_range hk]
    simp only [movedMask, List.contains_iff_mem]
    have e := h.walkFlow_edge hgl hst r hk hx
    split_ifs at e ⊢ with h1 h2
    · simp only [κ', wf, e, if_true]
      exact (hμ.reads k hk x hx).union hS
    · simp only [κ', wf, e, show (-1 : ℤ) ≠ 1 by norm_num, if_false, if_true]
      exact (hμ.reads k hk x hx).sdiff hS
        (((hμ.reads k hk x hx).and_eq_iff hS).1 (hmask' h2))
    · simp only [κ', wf, e, show (0 : ℤ) ≠ 1 by norm_num, show (0 : ℤ) ≠ -1 by norm_num, if_false]
      exact hμ.reads k hk x hx

end Step

end IsBraidWord

end DrawnDiagram

end GlFoam
