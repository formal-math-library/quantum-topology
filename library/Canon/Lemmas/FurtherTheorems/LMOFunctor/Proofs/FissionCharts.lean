/-
Where the leaves of the pieces of a cut clasper lie.
-/
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.CutLoops
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.FissionLeaf
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.FissionTwist

/-!
# The leaves of the pieces of a cut clasper

A clasper over star charts without twists is read in the box models, cut there at all edges between
nodes and read back.  A leaf of a piece is then a leaf of the clasper, near which nothing has moved,
or a new one in the middle of a cut edge.
-/

open Set Clasper Canon.Clasper FiniteTypeFoundations Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.LMOFunctor

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)

/-- The clasper of an atlas in the box models. -/
abbrev boxClasper : Canon.GraphClasper o.toOther := h.toOtherClasper ModelBridge.forthModel

/-- A node of an atlas as a constituent of the clasper in the box models. -/
def boxNode (u : Fin nn) : {v // (boxClasper h).kind v = .node} :=
  ⟨(constituentEquiv nl nd nn).symm (.inr (.inr u)), by
    show kindOf (constituentEquiv nl nd nn _) = _
    rw [Equiv.apply_symm_apply]
    rfl⟩

/-- The constituent at an end of an edge. -/
theorem attach_ends (y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    ((boxClasper h).attach (ends y)).1 = (constituentEquiv nl nd nn).symm (endConstituent y) := by
  obtain ⟨x, rfl⟩ := (placeEquiv nl nd nn).surjective y
  have e : (boxClasper h).attach (ends (placeEquiv nl nd nn x)) = x :=
    (boxClasper h).endEquiv.symm_apply_apply x
  rw [e, placeEquiv_apply, endConstituent_endPlace, Equiv.symm_apply_apply]

/-- The kind of the constituent at an end of an edge. -/
theorem kind_attach_ends (y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    (boxClasper h).kind ((boxClasper h).attach (ends y)).1 = kindOf (endConstituent y) := by
  rw [attach_ends]
  show kindOf (constituentEquiv nl nd nn _) = _
  rw [Equiv.apply_symm_apply]

/-- The ends of edges at a node. -/
theorem nodeEnd_boxNode (u : Fin nn) (i : Fin 3) :
    (boxClasper h).nodeEnd (boxNode h u).2 i = ends (.inr (.inr (u, i))) := by
  exact congrArg ends (eq_of_endConstituent_eq_of_endSlot_eq
    ((endConstituent_endPlace _ _).trans (Equiv.apply_symm_apply _ _))
    ((endSlot_endPlace _ _).trans rfl))

/-- Places on one edge are equal or at its two ends. -/
theorem ends_eq_not {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hxy : x ≠ y)
    (he : (ends x).1 = (ends y).1) : ends y = ((ends x).1, !(ends x).2) :=
  Prod.ext he.symm (Bool.eq_not_of_ne fun e => hxy (ends.injective (Prod.ext he e.symm)))

/-- The constituent at the other end of an edge. -/
theorem attach_farEnd {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hxy : x ≠ y)
    (he : (ends x).1 = (ends y).1) :
    (boxClasper h).attach ((boxClasper h).farEnd (ends x)) = (boxClasper h).attach (ends y) :=
  congrArg (boxClasper h).attach (ends_eq_not hxy he).symm

/-- An edge is cut at a node if its other end is at a node. -/
theorem isCutEnd_iff {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hxy : x ≠ y)
    (he : (ends x).1 = (ends y).1) :
    (boxClasper h).IsCutEnd (ends x) ↔ kindOf (endConstituent y) = .node := by
  unfold Canon.GraphClasper.IsCutEnd
  rw [attach_farEnd h hxy he, kind_attach_ends]

/-- A leaf of the clasper is a leaf of the piece at the other end of its edge. -/
theorem pieceLeaf_of_leaf {K : Bool → Space → Space} {x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3}
    {l : Fin nl} (hx : x ≠ .inl l) (he : (ends x).1 = (ends (.inl l)).1) {p : Space}
    (hp : p ∈ Constituent.leaf.region) :
    (boxClasper h).pieceLeaf K (ends x) p = χ (.inl l) (ModelBridge.endMap p) := by
  have hc : ¬(boxClasper h).IsCutEnd (ends x) := fun hc => by
    have := (isCutEnd_iff h hx he).1 hc
    simp [kindOf, endConstituent] at this
  refine (congrFun (if_neg hc) p).trans ?_
  rw [attach_farEnd h hx he, attach_ends]
  show χ (constituentEquiv nl nd nn _) (ModelBridge.forthModel.chart (kindOf (constituentEquiv nl nd
    nn _)) (ModelBridge.forthModel.squeeze (kindOf (constituentEquiv nl nd nn _)) p)) = _
  rw [Equiv.apply_symm_apply]
  show χ (.inl l) (ModelBridge.endMap (ModelBridge.forthModel.squeeze .leaf p)) = _
  rw [(ModelBridge.forthModel.squeeze_spec .leaf).2.2 p hp]

/-- The new leaf at a cut edge. -/
theorem pieceLeaf_of_node {K : Bool → Space → Space} {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3}
    (hxy : x ≠ y) (he : (ends x).1 = (ends y).1) (hy : kindOf (endConstituent y) = .node)
    (p : Space) : (boxClasper h).pieceLeaf K (ends x) p =
      (boxClasper h).edgeChart (ends x).1 (K (ends x).2 (leafPlace (ends x).2 p)) :=
  congrFun (if_pos ((isCutEnd_iff h hxy he).2 hy)) p

section Piece

variable {Q : Canon.GraphClasper o.toOther} {K : Bool → Space → Space} (hK : IsEdgeCut K)
  (ha : Q.IsAllowable) (v : {v // Q.kind v = .node})

/-- The piece at the node `v` in the box models. -/
abbrev boxPiece : Canon.GraphClasper o.toOther :=
  Q.splitPiece hK v.2 _ (isPieceKind_of_isAllowable ha v.2)

/-- The charts of the leaves of a piece that are turned over so that its edges have no twists. -/
def pieceTurn : Fin 3 ⊕ Fin 0 ⊕ Fin 1 → Bool :=
  Sum.elim (ModelBridge.backModel.edgeTwist (boxPiece hK ha v)) fun _ => false

/-- The incidences of a piece. -/
def pieceEnds : Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3 ≃ Fin 3 × Bool :=
  (turnPlace (pieceTurn hK ha v)).trans
    (StarModel.starEnds (boxPiece hK ha v) Cutting.starNumbering Cutting.starKind_starNumbering)

/-- The star charts of a piece without twists. -/
def pieceChart (c : Fin 3 ⊕ Fin 0 ⊕ Fin 1) : ℝ × ℂ → M :=
  ModelBridge.backModel.starChart (boxPiece hK ha v) Cutting.starNumbering c ∘
    turn (pieceTurn hK ha v c)

/-- The edge at a leaf or at a slot of the node of a piece. -/
theorem pieceEnds_fst (i : Fin 3) (u : Fin 1) : (pieceEnds hK ha v (.inl i)).1 = i ∧
    (pieceEnds hK ha v (.inr (.inr (u, i)))).1 = i :=
  ⟨congrArg Prod.fst (boxEnds_leaf (fun _ => .leaf) (fun _ => Constituent.noConfusion)
    (fun j => (Q.nodeEnd v.2 j).2) i ⟨0, Nat.one_pos⟩),
  congrArg Prod.fst (boxEnds_node (fun _ => .leaf) (fun _ => Constituent.noConfusion)
    (fun j => (Q.nodeEnd v.2 j).2) i)⟩

/-- The star charts of a piece form an atlas without twists. -/
theorem isAtlas_pieceChart : IsAtlas o ∅ (Cutting.pieceClasper hK ha v).leaf
    (Cutting.pieceClasper hK ha v).diskLeaf (Cutting.pieceClasper hK ha v).node
    (Cutting.pieceClasper hK ha v).edge (pieceEnds hK ha v) (fun _ => false)
    (pieceChart hK ha v) := by
  have h := (ModelBridge.backModel.isAtlas_starChart (boxPiece hK ha v) Cutting.starNumbering
    Cutting.starKind_starNumbering).turn (pieceTurn hK ha v)
  have ht : turnTwist (StarModel.starEnds (boxPiece hK ha v) Cutting.starNumbering
      Cutting.starKind_starNumbering) (ModelBridge.backModel.edgeTwist (boxPiece hK ha v))
      (pieceTurn hK ha v) = fun _ => false := funext fun i => by
    obtain ⟨e1, e2⟩ := pieceEnds_fst hK ha v i 0
    have e := turnTwist_eq (StarModel.starEnds (boxPiece hK ha v) Cutting.starNumbering
      Cutting.starKind_starNumbering) (ModelBridge.backModel.edgeTwist (boxPiece hK ha v))
      (pieceTurn hK ha v) (x := .inl i) (y := .inr (.inr (0, i))) (by simp) (e1.trans e2.symm)
    have key : ∀ t : Bool, xor t (xor t false) = false := by decide
    exact (congrArg (turnTwist _ _ _) e1).symm.trans
      (e.trans ((congrArg (fun j => xor (ModelBridge.backModel.edgeTwist (boxPiece hK ha v) j) _)
        e1).trans (key _)))
  rw [ht] at h
  exact h

/-- The star chart of a leaf of a piece near the core. -/
theorem pieceChart_leaf (i : Fin 3) {p : ℝ × ℂ}
    (hp : turn (pieceTurn hK ha v (.inl i)) p ∈ ModelBridge.backBody .leaf) :
    pieceChart hK ha v (.inl i) p = Q.pieceLeaf K (Q.nodeEnd v.2 i)
      (ModelBridge.leafBack (ModelBridge.planeChart.symm (turn (pieceTurn hK ha v (.inl i)) p))) :=
  ModelBridge.backModel.chart_of_mem (P := boxPiece hK ha v) (v := i.succ) hp

/-- Around the core a star chart of a leaf goes to the box model. -/
theorem mem_backBody {ζ : ℂ} (h1 : 1 ≤ ‖ζ‖) (h2 : ‖ζ‖ ≤ 101 / 100) :
    ((0 : ℝ), ζ) ∈ ModelBridge.backBody .leaf := by
  refine ⟨⟨.inl ⟨by simp, by linarith⟩, by linarith⟩, fun j hj => ?_⟩
  obtain rfl : j = 0 := hj.resolve_left (by decide)
  rw [ModelBridge.slotRotInv_zero']
  linarith [Complex.re_le_norm ζ]

/-- The core of a leaf of a piece. -/
theorem pieceChart_core (i : Fin 3) {z : ℂ} (hz : ‖z‖ = 1) :
    pieceChart hK ha v (.inl i) (0, z) = Q.pieceLeaf K (Q.nodeEnd v.2 i)
      !₂[z.re, (if pieceTurn hK ha v (.inl i) then -z.im else z.im) / ModelBridge.breadth, 0] := by
  have e : turn (pieceTurn hK ha v (.inl i)) ((0 : ℝ), z) = (0,
      if pieceTurn hK ha v (.inl i) then (starRingEnd ℂ) z else z) := by
    cases pieceTurn hK ha v (.inl i) <;> simp [turn, turnOver]
  have hn : ‖if pieceTurn hK ha v (.inl i) then (starRingEnd ℂ) z else z‖ = 1 := by
    split
    · exact (RCLike.norm_conj _).trans hz
    · exact hz
  refine (pieceChart_leaf hK ha v i (p := (0, z)) ?_).trans ?_
  · rw [e]
    exact mem_backBody hn.ge (by rw [hn]; norm_num)
  rw [e, leafBack_circle hn]
  refine congrArg (Q.pieceLeaf K _) ?_
  cases pieceTurn hK ha v (.inl i) <;> simp

end Piece

/-! ### Old and new leaves -/

section Leaves

variable {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
  (h : IsAtlas o γ leaf diskLeaf node edge ends (fun _ => false) χ) {K : Bool → Space → Space}
  (hK : IsEdgeCut K) (ha : (boxClasper h).IsAllowable)

/-- The charts turned over are those of the new leaves on the sides of the second ends. -/
theorem pieceTurn_boxNode (u : Fin nn) (i : Fin 3) :
    pieceTurn hK ha (boxNode h u) (.inl i) = true ↔
      (boxClasper h).IsCutEnd (ends (.inr (.inr (u, i)))) ∧
        (ends (.inr (.inr (u, i)))).2 = true := by
  rw [← nodeEnd_boxNode]
  exact edgeTwist_splitPiece h hK ha (boxNode h u) i

/-- Near its core an old leaf goes to the box model and back. -/
theorem pieceChart_old {u : Fin nn} {i : Fin 3} {l : Fin nl}
    (hl : (ends (.inr (.inr (u, i)))).1 = (ends (.inl l)).1) {z : ℂ} (h1 : 1 ≤ ‖z‖)
    (h2 : ‖z‖ ≤ 101 / 100) :
    pieceChart hK ha (boxNode h u) (.inl i) (0, z) = χ (.inl l)
      (ModelBridge.endMap (ModelBridge.leafBack (ModelBridge.planeChart.symm (0, z)))) := by
  have hne : (.inr (.inr (u, i)) : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) ≠ .inl l := by simp
  have ht : pieceTurn hK ha (boxNode h u) (.inl i) = false :=
    Bool.eq_false_iff.2 fun e => by
      have := (isCutEnd_iff h hne hl).1 ((pieceTurn_boxNode h hK ha u i).1 e).1
      simp [kindOf, endConstituent] at this
  have hz := mem_backBody h1 h2
  refine (pieceChart_leaf hK ha (boxNode h u) i (p := (0, z)) (by rwa [ht])).trans ?_
  rw [ht, nodeEnd_boxNode]
  exact pieceLeaf_of_leaf h hne hl (ModelBridge.mapsTo_kindBack .leaf hz)

/-- The core of an old leaf stays in its place. -/
theorem pieceChart_old_core {u : Fin nn} {i : Fin 3} {l : Fin nl}
    (hl : (ends (.inr (.inr (u, i)))).1 = (ends (.inl l)).1) {z : ℂ} (hz : ‖z‖ = 1) :
    pieceChart hK ha (boxNode h u) (.inl i) (0, z) = χ (.inl l) (0, z) := by
  rw [pieceChart_old h hK ha hl hz.ge (by rw [hz]; norm_num), leafBack_circle hz, endMap_circle hz]

/-- The core of a new leaf. -/
theorem pieceChart_new_core {a b : Fin nn × Fin 3} (hab : a ≠ b)
    (he : (ends (.inr (.inr a))).1 = (ends (.inr (.inr b))).1) (z : Circle) :
    pieceChart hK ha (boxNode h a.1) (.inl a.2) (0, (z : ℂ)) =
      (boxClasper h).edgeChart (ends (.inr (.inr a))).1
        (cutLoop K (ends (.inr (.inr a))).2 z) := by
  have hne : (.inr (.inr a) : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) ≠ .inr (.inr b) := by
    simpa using hab
  have ht : pieceTurn hK ha (boxNode h a.1) (.inl a.2) = (ends (.inr (.inr a))).2 :=
    Bool.eq_iff_iff.2 ((pieceTurn_boxNode h hK ha a.1 a.2).trans
      (and_iff_right ((isCutEnd_iff h hne he).2 rfl)))
  rw [pieceChart_core hK ha _ _ (Circle.norm_coe z), ht, nodeEnd_boxNode]
  exact pieceLeaf_of_node h hne he rfl _

end Leaves

end FurtherTheorems.LMOFunctor

end
