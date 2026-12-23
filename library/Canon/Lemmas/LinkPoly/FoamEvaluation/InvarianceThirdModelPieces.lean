/-
The pieces of a drawn diagram behind the local model of two braid-like triangles.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdLocalCode
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceCorners
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModel
import Canon.Lemmas.Logic.QuickDecide

/-!
# The pieces of two adjacent triangles

Four crossings that form the word `1 2 1 2` have sixteen inner points, the nodes of the local
model, and each of its edges is a piece or the pieces of an arc between them.  A valid piece at a
node ends one of these edges, other points on the edges have two valid pieces only, and at each
node the three edges turn left as in the table of the model.

* `GlFoam.DrawnDiagram.IsBraidWord`: the four crossings.
* `GlFoam.DrawnDiagram.modelNode`, `GlFoam.DrawnDiagram.edgePath`: nodes and edges.
* `GlFoam.DrawnDiagram.IsBraidWord.isEdgeRun`: the shape of an edge.
* `GlFoam.DrawnDiagram.turnsLeft_modelNode`: the turns at the nodes.
-/

namespace GlFoam

open BraidModel

attribute [local instance 5000] QuickDecide.forallFin QuickDecide.forallLt QuickDecide.forallMem

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- Four crossings as in the braid word `1 2 1 2`: the first three form a triangle as in `121`,
the last three one as in `212`. -/
structure IsBraidWord (c : Fin 4 → Fin D.numCrossings) : Prop where
  /-- The crossings are different. -/
  injective : Function.Injective c
  /-- The first triangle. -/
  first : D.IsBraidTriangle true ![c 0, c 1, c 2]
  /-- The second triangle. -/
  second : D.IsBraidTriangle false ![c 1, c 2, c 3]

/-- The crossing of a node. -/
def nodeCrossing (v : Fin 16) : Fin 4 :=
  ⟨v.val / 4, by omega⟩

/-- The place of a node in the ladder of its crossing. -/
def nodePlace (v : Fin 16) : Fin 8 :=
  ⟨4 + v.val % 4, by omega⟩

variable (c : Fin 4 → Fin D.numCrossings)

/-- The point of a node. -/
noncomputable def modelNode (v : Fin 16) : ℝ × ℝ :=
  D.node (c (nodeCrossing v)) (nodePlace v)

/-- The crossings and ladder pieces at which an edge begins and ends. -/
def slotTable : List (List (Fin 4 × Fin 8)) :=
  [[(0, 2)], [(0, 3)], [(0, 4)], [(0, 5)], [(1, 2)], [(1, 3)], [(1, 4)], [(1, 5)], [(2, 2)],
    [(2, 3)], [(2, 4)], [(2, 5)], [(3, 2)], [(3, 3)], [(3, 4)], [(3, 5)], [(0, 6), (1, 0)],
    [(0, 7), (2, 0)], [(1, 7), (2, 1)], [(1, 6), (3, 1)], [(2, 6), (3, 0)], [(0, 0)], [(0, 1)],
    [(1, 1)], [(2, 7)], [(3, 7)], [(3, 6)]]

/-- A ladder piece is on one edge only. -/
theorem slotTable_unique {k k' : ℕ} (hk : k < 27) (hk' : k' < 27) {s : Fin 4 × Fin 8}
    (hs : s ∈ slotTable.getD k []) (hs' : s ∈ slotTable.getD k' []) : k = k' :=
  (by decide +kernel : ∀ k < 27, ∀ k' < 27, ∀ s ∈ slotTable.getD k [],
    s ∈ slotTable.getD k' [] → k = k') k hk k' hk' s hs hs'

/-- The pieces along an arc, from the one that leaves a crossing to the one that enters the
next. -/
noncomputable def arcPath (x : Fin D.numCrossings × Bool) : List D.Piece :=
  D.exitPiece x :: (D.plainRun (D.strand x) (D.arcLength x) ++ [D.entryPiece (D.arcEnd x)])

/-- The arcs behind the edges `16, …, 20`. -/
def edgeArc (k : ℕ) : Fin 4 × Bool :=
  [(0, true), (0, false), (1, false), (1, true), (2, true)].getD (k - 16) (0, true)

/-- The pieces of an edge, in the order of the strands. -/
noncomputable def edgePath (k : ℕ) : List D.Piece :=
  if 16 ≤ k ∧ k < 21 then D.arcPath (c (edgeArc k).1, (edgeArc k).2)
  else (slotTable.getD k []).map fun s => .inr (c s.1, s.2)

variable {D c}

/-- The ends of an arc's pieces. -/
theorem arcPath_ends (x : Fin D.numCrossings × Bool) :
    (D.arcPath x).head? = some (D.exitPiece x) ∧
      (D.arcPath x).getLast? = some (D.entryPiece (D.arcEnd x)) := by
  refine ⟨rfl, ?_⟩
  rw [arcPath, ← List.cons_append, List.getLast?_concat]

/-- The two pieces at the ends of an edge. -/
def endSlots (k : ℕ) : (Fin 4 × Fin 8) × (Fin 4 × Fin 8) :=
  ((slotTable.getD k []).headD (0, 0), (slotTable.getD k []).getLastD (0, 0))

/-- The shape of an edge from `p` to `q`: its pieces follow each other at ends of segments of the
diagram. -/
structure IsEdgeRun (D : DrawnDiagram) (L : List D.Piece) (p q : ℝ × ℝ) : Prop where
  /-- The first piece starts at `p`. -/
  first : ∃ x, L.head? = some x ∧ D.pieceTail x = p
  /-- The last piece ends at `q`. -/
  last : ∃ x, L.getLast? = some x ∧ D.pieceHead x = q
  /-- Each piece starts where the one before ends. -/
  chain : L.IsChain fun x y => D.pieceHead x = D.pieceTail y
  /-- The pieces meet at ends of segments. -/
  inner : ∀ x ∈ L.dropLast, ∃ e, D.pieceHead x = D.head e
  /-- The pieces can be present. -/
  valid : ∀ x ∈ L, D.IsValidPiece x

namespace IsEdgeRun

variable {L : List D.Piece} {p q : ℝ × ℝ}

/-- A piece starts at the start or where one before it ends. -/
theorem tail_cases (h : IsEdgeRun D L p q) {x : D.Piece} (hx : x ∈ L) :
    D.pieceTail x = p ∨ ∃ y ∈ L.dropLast, D.pieceHead y = D.pieceTail x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  cases i with
  | zero =>
    obtain ⟨x, hx, hp⟩ := h.first
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hx
    exact Or.inl (Option.some.inj hx ▸ hp)
  | succ i =>
    refine Or.inr ⟨L[i], ?_, (List.isChain_iff_getElem.1 h.chain) i hi⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp; omega, List.getElem_dropLast _⟩

/-- A piece ends at the end or is not the last. -/
theorem head_cases (h : IsEdgeRun D L p q) {x : D.Piece} (hx : x ∈ L) :
    D.pieceHead x = q ∨ x ∈ L.dropLast := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  by_cases hl : i + 1 = L.length
  · obtain ⟨x, hx, hq⟩ := h.last
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
    refine Or.inl ?_
    simp only [show L.length - 1 = i by omega] at hx
    exact Option.some.inj hx ▸ hq
  · refine Or.inr ?_
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp; omega, List.getElem_dropLast _⟩

end IsEdgeRun

namespace IsBraidWord

variable (h : D.IsBraidWord c)
include h

/-- The nodes are different points. -/
theorem modelNode_injective : Function.Injective (D.modelNode c) := by
  intro v w e
  obtain ⟨e₁, e₂⟩ := D.inner_inj (by simp [nodePlace, Fin.le_def]) e
  have e₁' := congrArg Fin.val (h.injective e₁)
  have e₂' := congrArg Fin.val e₂
  simp only [nodeCrossing, nodePlace] at e₁' e₂'
  omega

/-- The five arcs between the crossings. -/
theorem arcs : D.arcEnd (c 0, true) = (c 1, true) ∧ D.arcEnd (c 0, false) = (c 2, true) ∧
    D.arcEnd (c 1, false) = (c 2, false) ∧ D.arcEnd (c 1, true) = (c 3, false) ∧
    D.arcEnd (c 2, true) = (c 3, true) :=
  ⟨h.first.arc₀₁, h.first.arc₀₂, h.first.arc₁₂, h.second.arc₀₂, h.second.arc₁₂⟩

/-- An edge begins and ends with the pieces of its slots. -/
theorem edgePath_ends : ∀ k < 27,
    (D.edgePath c k).head? = some (.inr (c (endSlots k).1.1, (endSlots k).1.2)) ∧
      (D.edgePath c k).getLast? = some (.inr (c (endSlots k).2.1, (endSlots k).2.2)) := by
  intro k hk
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := h.arcs
  by_cases hA : 16 ≤ k ∧ k < 21
  · rw [edgePath, if_pos hA, (arcPath_ends _).1, (arcPath_ends _).2]
    obtain ⟨h1, h2⟩ := hA
    interval_cases k <;>
      simp [edgeArc, endSlots, slotTable, exitPiece, entryPiece, a₀, a₁, a₂, a₃, a₄]
  · rw [edgePath, if_neg hA]
    interval_cases k <;> exact ⟨rfl, rfl⟩

/-- What the pieces of an edge are. -/
theorem mem_edgePath {k : ℕ} (hk : k < 27) {x : D.Piece} (hx : x ∈ D.edgePath c k) :
    (∃ s ∈ slotTable.getD k [], x = .inr (c s.1, s.2)) ∨
      (16 ≤ k ∧ k < 21) ∧ ∃ n < D.arcLength (c (edgeArc k).1, (edgeArc k).2),
        x = .inl (D.succEdge^[n + 1] (D.strand (c (edgeArc k).1, (edgeArc k).2))) := by
  by_cases hA : 16 ≤ k ∧ k < 21
  · obtain ⟨e₁, e₂⟩ := h.edgePath_ends k hk
    simp only [edgePath, if_pos hA, arcPath_ends, Option.some.injEq] at e₁ e₂
    rw [edgePath, if_pos hA, arcPath, e₁, e₂] at hx
    simp only [List.mem_cons, List.mem_append, plainRun, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hx
    have hs : ∀ k < 27, (endSlots k).1 ∈ slotTable.getD k [] ∧
        (endSlots k).2 ∈ slotTable.getD k [] := by
      decide
    rcases hx with rfl | ⟨n, hn, rfl⟩ | rfl
    exacts [Or.inl ⟨_, (hs k hk).1, rfl⟩, Or.inr ⟨hA, n, hn, rfl⟩, Or.inl ⟨_, (hs k hk).2, rfl⟩]
  · rw [edgePath, if_neg hA] at hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact Or.inl ⟨s, hs, rfl⟩

/-- Each piece of the four crossings is on one edge. -/
theorem exists_edge (i : Fin 4) (j : Fin 8) :
    ∃ k < 27, (i, j) ∈ slotTable.getD k [] ∧ (.inr (c i, j) : D.Piece) ∈ D.edgePath c k := by
  obtain ⟨k, hk, hs⟩ : ∃ k < 27, (i, j) ∈ slotTable.getD k [] := by
    revert i j
    decide
  refine ⟨k, hk, hs, ?_⟩
  by_cases hA : 16 ≤ k ∧ k < 21
  · obtain ⟨e₁, e₂⟩ := h.edgePath_ends k hk
    have hs' : ∀ k < 27, ∀ s ∈ slotTable.getD k [], s = (endSlots k).1 ∨ s = (endSlots k).2 := by
      decide
    rcases hs' k hk _ hs with e | e
    · exact List.mem_of_mem_head? (by rw [e₁, ← e]; rfl)
    · exact List.mem_of_getLast? (by rw [e₂, ← e])
  · rw [edgePath, if_neg hA]
    exact List.mem_map.2 ⟨_, hs, rfl⟩

/-- **An edge has the pieces of one edge only.** -/
theorem edge_unique {k k' : ℕ} (hk : k < 27) (hk' : k' < 27) {x : D.Piece}
    (hx : x ∈ D.edgePath c k) (hx' : x ∈ D.edgePath c k') : k = k' := by
  rcases h.mem_edgePath hk hx with ⟨s, hs, rfl⟩ | ⟨hA, n, hn, rfl⟩ <;>
    rcases h.mem_edgePath hk' hx' with ⟨s', hs', e⟩ | ⟨hA', n', hn', e⟩
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (Sum.inr_injective e)
    obtain rfl : s = s' := Prod.ext (h.injective e₁) e₂
    exact slotTable_unique hk hk' hs hs'
  · exact absurd e Sum.inr_ne_inl
  · exact absurd e Sum.inl_ne_inr
  · obtain ⟨e', -⟩ := plain_iterate_inj hn hn' (Sum.inl_injective e)
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e'
    have e₃ : edgeArc k = edgeArc k' := Prod.ext (h.injective e₁) e₂
    have key : ∀ a b : Fin 21, 16 ≤ a.val → 16 ≤ b.val → edgeArc a = edgeArc b → a = b := by
      decide +kernel
    exact congrArg Fin.val (key ⟨k, hA.2⟩ ⟨k', hA'.2⟩ hA.1 hA'.1 e₃)

/-- An edge has no piece twice. -/
theorem nodup_edgePath {k : ℕ} (hk : k < 27) : (D.edgePath c k).Nodup := by
  by_cases hA : 16 ≤ k ∧ k < 21
  · rw [edgePath, if_pos hA, arcPath, List.nodup_cons, List.nodup_append]
    obtain ⟨e₁, e₂⟩ := h.edgePath_ends k hk
    simp only [edgePath, if_pos hA, arcPath_ends, Option.some.injEq] at e₁ e₂
    refine ⟨?_, nodup_plainRun _, List.nodup_singleton _, ?_⟩
    · rw [e₁, e₂]
      have hne : ∀ k < 21, 16 ≤ k → (endSlots k).1 ≠ (endSlots k).2 := by decide
      simp only [List.mem_append, plainRun, List.mem_map, List.mem_singleton, not_or, not_exists,
        not_and]
      refine ⟨fun n _ e => Sum.inl_ne_inr e, fun e => hne k hA.2 hA.1 ?_⟩
      obtain ⟨a, b⟩ := Prod.ext_iff.1 (Sum.inr_injective e)
      exact Prod.ext (h.injective a) b
    · intro a ha b hb
      obtain rfl := List.mem_singleton.1 hb
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 ha
      exact Sum.inl_ne_inr
  · rw [edgePath, if_neg hA]
    interval_cases k <;> first | omega | simp [slotTable]

omit h in
/-- The nodes at the ends of the edges between the nodes. -/
theorem endSlots_nodes : ∀ k < 21, ∀ v : Fin 16,
    (v.val = source k → nodeCrossing v = (endSlots k).1.1 ∧
      nodePlace v = ladderSource (endSlots k).1.2) ∧
    (v.val = target k → nodeCrossing v = (endSlots k).2.1 ∧
      nodePlace v = ladderTarget (endSlots k).2.2) := by
  decide

/-- **The shape of an edge between nodes.** -/
theorem isEdgeRun {k : ℕ} (hk : k < 21) {u w : Fin 16} (hu : u.val = source k)
    (hw : w.val = target k) :
    IsEdgeRun D (D.edgePath c k) (D.modelNode c u) (D.modelNode c w) := by
  obtain ⟨e₁, e₂⟩ := h.edgePath_ends k (by omega)
  obtain ⟨f₁, f₁'⟩ := (endSlots_nodes k hk u).1 hu
  obtain ⟨f₂, f₂'⟩ := (endSlots_nodes k hk w).2 hw
  refine ⟨⟨_, e₁, ?_⟩, ⟨_, e₂, ?_⟩, ?_, ?_, ?_⟩
  · simp [modelNode, f₁, f₁', pieceTail]
  · simp [modelNode, f₂, f₂', pieceHead]
  all_goals by_cases hA : 16 ≤ k ∧ k < 21
  · rw [edgePath, if_pos hA]
    exact (isChain_plainRun (S := fun _ => False) (left := true) (fun _ hz => hz.elim) (x := _)
      (fun f hf => (Sum.inr_ne_inl hf).elim) (entryPiece_ends _).1).imp
      fun a b hab => hab.1
  · rw [edgePath, if_neg hA]
    interval_cases k <;> first | omega | exact List.IsChain.singleton _
  · rw [edgePath, if_pos hA]
    intro x hx
    rw [arcPath, ← List.cons_append, List.dropLast_concat] at hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, (entryPiece_ends _).2⟩
    · obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨_, rfl⟩
  · rw [edgePath, if_neg hA]
    interval_cases k <;> first | omega | (intro x hx; simp [slotTable] at hx)
  all_goals
    intro x hx e he
    subst he
    rcases h.mem_edgePath (by omega) hx with ⟨s, -, e'⟩ | ⟨-, n, hn, e'⟩
    · exact absurd e' Sum.inl_ne_inr
    · rw [Sum.inl_injective e']
      exact D.isPlain_iterate hn

/-- The pieces of edges can be present. -/
theorem isValidPiece {k : ℕ} (hk : k < 27) {x : D.Piece} (hx : x ∈ D.edgePath c k) :
    D.IsValidPiece x := by
  intro e he
  subst he
  rcases h.mem_edgePath hk hx with ⟨s, -, e'⟩ | ⟨-, n, hn, e'⟩
  · exact absurd e' Sum.inl_ne_inr
  · rw [Sum.inl_injective e']
    exact D.isPlain_iterate hn

omit h in
/-- A piece at a node is one of its crossing, there. -/
theorem piece_at_node {v : Fin 16} {x : D.Piece}
    (hx : D.pieceTail x = D.modelNode c v ∨ D.pieceHead x = D.modelNode c v) :
    ∃ j : Fin 8, x = .inr (c (nodeCrossing v), j) ∧
      (ladderSource j = nodePlace v ∨ ladderTarget j = nodePlace v) := by
  have hv : (4 : Fin 8) ≤ nodePlace v := by simp [nodePlace, Fin.le_def]
  rcases x with e | ⟨d, j⟩
  · rcases hx with hx | hx
    exacts [absurd hx.symm (D.inner_ne_end _ hv e).1, absurd hx.symm (D.inner_ne_end _ hv e).2]
  · rcases hx with hx | hx <;> obtain ⟨rfl, e⟩ := D.inner_inj hv hx.symm
    exacts [⟨j, rfl, Or.inl e.symm⟩, ⟨j, rfl, Or.inr e.symm⟩]

/-- An edge at a node holds the piece there. -/
theorem exists_edgeAt {v : Fin 16} {x : D.Piece}
    (hx : D.pieceTail x = D.modelNode c v ∨ D.pieceHead x = D.modelNode c v) :
    ∃ k < 27, k ∈ edgesAt v ∧ x ∈ D.edgePath c k := by
  obtain ⟨j, rfl, hj⟩ := piece_at_node hx
  obtain ⟨k, hk, hs, hmem⟩ := h.exists_edge (nodeCrossing v) j
  refine ⟨k, hk, ?_, hmem⟩
  have key : ∀ k < 27, ∀ s ∈ slotTable.getD k [], ∀ v : Fin 16, nodeCrossing v = s.1 →
      ladderSource s.2 = nodePlace v ∨ ladderTarget s.2 = nodePlace v → k ∈ edgesAt v := by
    decide +kernel
  exact key k hk _ hs v rfl hj

end IsBraidWord

/-- The ladder piece of an edge at a crossing. -/
def slotAt (i : Fin 4) (k : ℕ) : Fin 8 :=
  ((slotTable.getD k []).find? fun s => s.1 = i).elim 0 Prod.snd

/-- The other end of a ladder piece. -/
def ladderOther (n j : Fin 8) : Fin 8 :=
  if ladderSource j = n then ladderTarget j else ladderSource j

variable (D c)

/-- The next point along an edge at a node. -/
noncomputable def edgeFar (v : Fin 16) (k : ℕ) : ℝ × ℝ :=
  D.node (c (nodeCrossing v)) (ladderOther (nodePlace v) (slotAt (nodeCrossing v) k))

variable {D c}

/-- **The turns at the nodes**: the three edges in the order of the table. -/
theorem turnsLeft_modelNode (v : Fin 16) {a b e : ℕ} (hv : edgesAt v = [a, b, e]) :
    TurnsLeft (D.edgeFar c v a - D.modelNode c v) (D.edgeFar c v b - D.modelNode c v)
      (D.edgeFar c v e - D.modelNode c v) := by
  have key : ∀ v : Fin 16,
      (edgesAt v).map (fun k => ladderOther (nodePlace v) (slotAt (nodeCrossing v) k)) =
        ([[7, 0, 5], [6, 4, 1], [2, 7, 5], [6, 3, 4]] : List (List (Fin 8))).getD (v.val % 4) [] :=
    by decide
  have h := key v
  rw [hv] at h
  simp only [modelNode, edgeFar]
  have hplace : nodePlace v = ⟨4 + v.val % 4, by omega⟩ := rfl
  obtain ⟨h4, h7⟩ := (⟨(D.turnsLeft_node_four (c (nodeCrossing v))).rotate.rotate,
    (D.turnsLeft_node_seven (c (nodeCrossing v))).rotate.rotate⟩ : _ ∧ _)
  obtain ⟨h5, h6⟩ := (⟨(D.turnsLeft_node_five (c (nodeCrossing v))).rotate,
    D.turnsLeft_node_six (c (nodeCrossing v))⟩ : _ ∧ _)
  rw [hplace] at h ⊢
  have hm : v.val % 4 = 0 ∨ v.val % 4 = 1 ∨ v.val % 4 = 2 ∨ v.val % 4 = 3 := by omega
  rcases hm with hm | hm | hm | hm <;> simp only [hm] at h ⊢ <;>
    simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero,
      List.cons.injEq, and_true] at h <;>
    obtain ⟨e₁, e₂, e₃⟩ := h <;> rw [e₁, e₂, e₃]
  exacts [h4, h5, h6, h7]

end DrawnDiagram

end GlFoam
