/-
The webs of the local model in a placed standard third move.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveInside
import Canon.Lemmas.FoamCategories.Lasagna.ClearResolutions
import Canon.Lemmas.FoamCategories.Lasagna.LocalPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelTop

/-!
# The webs of the model, placed

In a diagram with the five standard crossings in the disc a web of the local model over an outer
choice has inside the disc standard segments, with thicknesses given by the model alone, and
outside those of the outer choice.  The pieces of the edges of the model start and end at
standard points.

* `FloerLinks.ThirdMove.Placed`: the diagrams.
* `FloerLinks.ThirdMove.Placed.web`: the webs.
* `FloerLinks.ThirdMove.Placed.innerSegments_web`,
  `FloerLinks.ThirdMove.Placed.outerSegments_web`,
  `FloerLinks.ThirdMove.Placed.isClearOutside_web`: inside and outside the disc.
* `FloerLinks.ThirdMove.Placed.edgePath_points`: the points along the edges.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidModel FoamCat

namespace FloerLinks.ThirdMove

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

set_option maxSynthPendingDepth 3

/-- An uncoloured diagram that fits the disc with the five standard crossings inside. -/
structure Placed where
  /-- The diagram. -/
  E : DrawnDiagram
  /-- The number of crossings outside. -/
  m : ℕ
  /-- Its colours are one. -/
  uncoloured : E.IsUncoloured
  /-- It is standard inside. -/
  inside : SameInside ambient E disc 0 m
  /-- It fits the disc. -/
  fits : FitsDisc E disc m

/-- The possible segments in the disc: eight at each crossing and thirteen plain ones. -/
abbrev InnerPiece : Type := Fin 5 × Fin 8 ⊕ Fin 13

/-- Where they start. -/
def innerTail : InnerPiece → ℤ × ℤ :=
  Sum.elim (fun x => Lattice.innerNode (origin x.1) (ladderSource x.2))
    fun n => (links.getD n (0, 0)).1

/-- Where they end. -/
def innerHead : InnerPiece → ℤ × ℤ :=
  Sum.elim (fun x => Lattice.innerNode (origin x.1) (ladderTarget x.2))
    fun n => (links.getD n (0, 0)).2

/-- The edge of the model with a piece at one of the four crossings of the word. -/
def slotEdge (s : Fin 4 × Fin 8) : ℕ :=
  ((List.range 27).find? fun k => decide (s ∈ slotTable.getD k [])).getD 27

/-- The piece is on that edge. -/
theorem slotEdge_spec : ∀ s, slotEdge s < 27 ∧ s ∈ slotTable.getD (slotEdge s) [] := by
  decide +kernel

/-- The thicknesses in the disc of a web of the model. -/
def innerThickness (g : List ℕ) : InnerPiece → ℕ :=
  Sum.elim (fun x => if h : (x.1 : ℕ) < 4 then g.getD (slotEdge (⟨x.1, h⟩, x.2)) 0
      else ladderLabel 1 1 0 x.2)
    fun n => if n = 3 then g.getD 17 0 else if n = 4 then g.getD 19 0 else
      if n = 10 then g.getD 16 0 else if n = 11 then g.getD 18 0 else
      if n = 12 then g.getD 20 0 else 1

/-- The possible segments lie in the disc. -/
theorem inLattice_inner : ∀ y, InLattice (innerTail y) ∧ InLattice (innerHead y) := by
  decide +kernel

/-- The points along an edge of the model between two nodes. -/
def edgePoints (k : ℕ) : List (ℤ × ℤ) :=
  ([[(1, 1), (1, 3)], [(3, 1), (3, 3)], [(3, 1), (1, 1)], [(1, 3), (3, 3)],
    [(5, 6), (5, 8)], [(7, 6), (7, 8)], [(7, 6), (5, 6)], [(5, 8), (7, 8)],
    [(1, 11), (1, 13)], [(3, 11), (3, 13)], [(3, 11), (1, 11)], [(1, 13), (3, 13)],
    [(5, 16), (5, 18)], [(7, 16), (7, 18)], [(7, 16), (5, 16)], [(5, 18), (7, 18)],
    [(3, 3), (4, 4), (4, 5), (5, 6)], [(1, 3), (0, 4), (0, 10), (1, 11)],
    [(5, 8), (4, 9), (4, 10), (3, 11)], [(7, 8), (8, 9), (8, 15), (7, 16)],
    [(3, 13), (4, 14), (4, 15), (5, 16)]] : List (List (ℤ × ℤ))).getD
    k []

/-- The points along a walk in the model. -/
def walkPoints (w : List (ℕ × Bool)) : List (ℤ × ℤ) :=
  w.flatMap fun e => bif e.2 then (edgePoints e.1).dropLast else (edgePoints e.1).reverse.dropLast

namespace Placed

variable (P : Placed)

/-- The crossings, outer and inner. -/
abbrev split : Fin P.m ⊕ Fin 5 ≃ Fin P.E.numCrossings :=
  splitInside P.inside

/-- Four of them form the word. -/
theorem word : P.E.IsBraidWord fun i : Fin 4 => P.split (.inr i.castSucc) :=
  isBraidWord P.inside P.fits

/-- The state of an outer choice with the five crossings smoothed. -/
noncomputable abbrev base (o : Fin P.m → Fin 2) : P.E.State :=
  outerState P.uncoloured P.split o

/-- The web of the model over an outer choice. -/
noncomputable abbrev web (o : Fin P.m → Fin 2) {g : List ℕ} (hg : isWeb g = true) : PlaneWeb :=
  P.word.modelWeb P.uncoloured (P.base o) hg

/-- A piece with both ends in the disc is one of the standard ones. -/
theorem inner_cases {x : P.E.Piece} (hx : P.E.IsValidPiece x) (ht : P.E.pieceTail x ∈ disc)
    (hh : P.E.pieceHead x ∈ disc) :
    ∃ y, P.E.pieceTail x = intPoint (innerTail y) ∧ P.E.pieceHead x = intPoint (innerHead y) ∧
      ((∃ a j, y = .inl (a, j) ∧ x = .inr (P.split (.inr a), j)) ∨
        ∃ n e, y = .inr n ∧ x = .inl e) := by
  rcases x with e | ⟨c, j⟩
  · obtain ⟨f, hf, et, eh⟩ := exists_inDisc_of_sameInside (sameInside_symm P.inside)
      (show InDisc P.E disc e from ⟨ht, hh⟩)
    have hsort : ∀ f : Fin (Lattice.segments allPlaces links).length,
        Inside (Lattice.seg allPlaces links f) →
          (∃ x, f = Lattice.strandIndex allPlaces links x) ∨
            ∃ n : Fin 13, Lattice.seg allPlaces links f = links.getD n (0, 0) := by
      decide +kernel
    rcases hsort f ((inDisc_iff f).1 hf) with ⟨⟨c, l⟩, rfl⟩ | ⟨n, hn⟩
    · obtain ⟨c', -, -, h₁, -, h₃, -⟩ :=
        exists_crossing_of_sameInside P.inside (c := c) (Nat.zero_le _)
      obtain ⟨hno, hnu⟩ := hx e rfl c'
      have key : Lattice.strandIndex allPlaces links (c, l) = ambient.overEdge c ∨
          Lattice.strandIndex allPlaces links (c, l) = ambient.underEdge c := by
        show _ = Lattice.strandIndex allPlaces links (c, decide ((c : ℕ) < 4)) ∨
          _ = Lattice.strandIndex allPlaces links (c, !decide ((c : ℕ) < 4))
        cases decide ((c : ℕ) < 4) <;> cases l <;> simp
      rcases key with h | h <;> rw [h] at et
      exacts [absurd (P.E.tail_injective (h₁.symm.trans et.symm)) hno,
        absurd (P.E.tail_injective (h₃.symm.trans et.symm)) hnu]
    · exact ⟨.inr n, et.trans (congrArg intPoint (congrArg Prod.fst hn)),
        eh.trans (congrArg intPoint (congrArg Prod.snd hn)), .inr ⟨n, e, rfl, rfl⟩⟩
  · obtain ⟨b | a, rfl⟩ := P.split.surjective c
    · have hout := P.fits.2.2.1 (P.split (.inl b)) b.isLt
      rcases (piece_mem_interior (P.split (.inl b)) j).1 with q | q
      exacts [absurd ht (notMem_of_mem_interior convex_disc nonempty_interior_disc hout q),
        absurd hh (notMem_of_mem_interior convex_disc nonempty_interior_disc hout q)]
    · exact ⟨.inl (a, j), (node_inside P.inside a).1 _, (node_inside P.inside a).1 _,
        .inl ⟨a, j, rfl, rfl⟩⟩

/-- The crossing at the start of each of the five arcs of the word, counted from edge 16. -/
def arcStart : Fin 5 → Fin 5 × Bool :=
  ![(0, true), (0, false), (1, false), (1, true), (2, true)]

/-- The plain segment on each of the five arcs. -/
def arcPiece : Fin 5 → Fin 13 :=
  ![10, 3, 11, 4, 12]

/-- The lengths and the first segments of the five arcs of the word. -/
theorem arc_facts (i : Fin 5) :
    P.E.arcLength (P.split (.inr (arcStart i).1), (arcStart i).2) = 1 ∧
      P.E.tail (P.E.succEdge (P.E.strand (P.split (.inr (arcStart i).1), (arcStart i).2))) =
        intPoint (innerTail (.inr (arcPiece i))) ∧
      P.E.head (P.E.succEdge (P.E.strand (P.split (.inr (arcStart i).1), (arcStart i).2))) =
        intPoint (innerHead (.inr (arcPiece i))) := by
  fin_cases i
  exacts [(arc_link P.inside P.fits (x := (0, true)) (y := (1, true)) (n := 10) (by decide)
      (by decide)).2,
    (arc_link P.inside P.fits (x := (0, false)) (y := (2, true)) (n := 3) (by decide)
      (by decide)).2,
    (arc_link P.inside P.fits (x := (1, false)) (y := (2, false)) (n := 11) (by decide)
      (by decide)).2,
    (arc_link P.inside P.fits (x := (1, true)) (y := (3, false)) (n := 4) (by decide)
      (by decide)).2,
    (arc_link P.inside P.fits (x := (2, true)) (y := (3, true)) (n := 12) (by decide)
      (by decide)).2]

/-- The crossing at the end of each of the five arcs. -/
def arcTarget : Fin 5 → Fin 5 × Bool :=
  ![(1, true), (2, true), (2, false), (3, false), (3, true)]

/-- The arcs of the model start there. -/
theorem edgeArc_eq : ∀ i : Fin 5,
    ((edgeArc (16 + (i : ℕ))).1.castSucc, (edgeArc (16 + (i : ℕ))).2) = arcStart i := by
  decide

/-- A plain segment on an edge is the one on an arc. -/
theorem plain_edge {k : ℕ} (hk : k < 27) {e : Fin P.E.numEdges}
    (he : (.inl e : P.E.Piece) ∈ P.E.edgePath (fun i : Fin 4 => P.split (.inr i.castSucc)) k) :
    ∃ i : Fin 5, k = 16 + (i : ℕ) ∧ P.E.tail e = intPoint (innerTail (.inr (arcPiece i))) := by
  rcases P.word.mem_edgePath hk he with ⟨s, -, e'⟩ | ⟨⟨h₁, h₂⟩, n, hn, e'⟩
  · exact absurd e' Sum.inl_ne_inr
  · cases Sum.inl_injective e'
    obtain ⟨i, rfl⟩ : ∃ i : Fin 5, k = 16 + (i : ℕ) := ⟨⟨k - 16, by omega⟩, by simp; omega⟩
    obtain ⟨l, t, -⟩ := P.arc_facts i
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (edgeArc_eq i)
    simp only at e₁ e₂
    simp only [e₁, e₂, l] at hn ⊢
    obtain rfl : n = 0 := by omega
    exact ⟨i, rfl, t⟩

/-- **The points along an edge.** -/
theorem edgePath_points {k : ℕ} (hk : k < 21) :
    (P.E.edgePath (fun i : Fin 4 => P.split (.inr i.castSucc)) k).map P.E.pieceTail =
        (edgePoints k).dropLast.map intPoint ∧
      (P.E.edgePath (fun i : Fin 4 => P.split (.inr i.castSucc)) k).map P.E.pieceHead =
        (edgePoints k).tail.map intPoint := by
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := P.word.arcs
  have hn : ∀ (i : Fin 4) (n : Fin 8), P.E.node (P.split (.inr i.castSucc)) n =
      intPoint (Lattice.innerNode (origin i.castSucc) n) := fun i n =>
    (node_inside P.inside i.castSucc).1 n
  by_cases h16 : k < 16
  · have one : P.E.edgePath (fun i : Fin 4 => P.split (.inr i.castSucc)) k =
        (slotTable.getD k []).map fun s => .inr (P.split (.inr s.1.castSucc), s.2) := by
      rw [edgePath, if_neg (by omega)]
    have tab : ∀ k : Fin 16, ((slotTable.getD k.val []).map fun s =>
        Lattice.innerNode (origin s.1.castSucc) (ladderSource s.2)) = (edgePoints k).dropLast ∧
      ((slotTable.getD k.val []).map fun s =>
        Lattice.innerNode (origin s.1.castSucc) (ladderTarget s.2)) = (edgePoints k).tail := by
      decide +kernel
    obtain ⟨e₁, e₂⟩ := tab ⟨k, h16⟩
    simp only [one, List.map_map, ← e₁, ← e₂, Function.comp_def]
    exact ⟨List.map_congr_left fun s _ => hn s.1 _, List.map_congr_left fun s _ => hn s.1 _⟩
  · have two : P.E.edgePath (fun i : Fin 4 => P.split (.inr i.castSucc)) k =
        P.E.arcPath (P.split (.inr (edgeArc k).1.castSucc), (edgeArc k).2) := by
      rw [edgePath, if_pos (by omega)]
    simp only [Fin.castSucc_zero, show Fin.castSucc (1 : Fin 4) = (1 : Fin 5) from rfl,
      show Fin.castSucc (2 : Fin 4) = (2 : Fin 5) from rfl,
      show Fin.castSucc (3 : Fin 4) = (3 : Fin 5) from rfl] at a₀ a₁ a₂ a₃ a₄
    have ends : ∀ (x : Fin 5 × Bool), P.E.pieceTail (P.E.exitPiece (P.split (.inr x.1), x.2)) =
          intPoint (Lattice.innerNode (origin x.1) (bif x.2 then 6 else 7)) ∧
        P.E.pieceHead (P.E.exitPiece (P.split (.inr x.1), x.2)) =
          intPoint (Lattice.innerNode (origin x.1) (bif x.2 then 2 else 3)) ∧
        P.E.pieceTail (P.E.entryPiece (P.split (.inr x.1), x.2)) =
          intPoint (Lattice.innerNode (origin x.1) (bif x.2 then 0 else 1)) ∧
        P.E.pieceHead (P.E.entryPiece (P.split (.inr x.1), x.2)) =
          intPoint (Lattice.innerNode (origin x.1) (bif x.2 then 4 else 5)) := by
      rintro ⟨a, b⟩
      cases b
      exacts [⟨(node_inside P.inside a).1 7, (node_inside P.inside a).1 3,
        (node_inside P.inside a).1 1, (node_inside P.inside a).1 5⟩,
        ⟨(node_inside P.inside a).1 6, (node_inside P.inside a).1 2,
        (node_inside P.inside a).1 0, (node_inside P.inside a).1 4⟩]
    have hsucc : ∀ i : Fin 5, P.E.arcEnd (P.split (.inr (arcStart i).1), (arcStart i).2) =
        (P.split (.inr (arcTarget i).1), (arcTarget i).2) := by
      intro i
      fin_cases i
      exacts [a₀, a₁, a₂, a₃, a₄]
    have tab : ∀ i : Fin 5,
        [Lattice.innerNode (origin (arcStart i).1) (bif (arcStart i).2 then 6 else 7),
          innerTail (.inr (arcPiece i)),
          Lattice.innerNode (origin (arcTarget i).1) (bif (arcTarget i).2 then 0 else 1)] =
            (edgePoints (16 + (i : ℕ))).dropLast ∧
        [Lattice.innerNode (origin (arcStart i).1) (bif (arcStart i).2 then 2 else 3),
          innerHead (.inr (arcPiece i)),
          Lattice.innerNode (origin (arcTarget i).1) (bif (arcTarget i).2 then 4 else 5)] =
            (edgePoints (16 + (i : ℕ))).tail := by
      decide +kernel
    obtain ⟨i, rfl⟩ : ∃ i : Fin 5, k = 16 + (i : ℕ) := ⟨⟨k - 16, by omega⟩, by simp; omega⟩
    obtain ⟨l, t, h⟩ := P.arc_facts i
    obtain ⟨x₁, y₁, -, -⟩ := ends (arcStart i)
    obtain ⟨-, -, u, v⟩ := ends (arcTarget i)
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (edgeArc_eq i)
    simp only at e₁ e₂
    obtain ⟨t₁, t₂⟩ := tab i
    rw [two, e₁, e₂, ← t₁, ← t₂]
    simp only [arcPath, plainRun, l, List.range_succ, List.range_zero, List.nil_append,
      List.map_cons, List.map_nil, List.cons_append, hsucc, Function.iterate_one, zero_add,
      x₁, y₁, u, v]
    exact ⟨congrArg (fun z => [_, z, _]) t, congrArg (fun z => [_, z, _]) h⟩

/-- The thickness in a web of the model of a piece in the disc. -/
theorem thickness_inner (o : Fin P.m → Fin 2) (g : List ℕ) :
    (∀ a j, P.E.modelThickness (fun i : Fin 4 => P.split (.inr i.castSucc)) (P.base o) g
        (.inr (P.split (.inr a), j)) = innerThickness g (.inl (a, j))) ∧
      ∀ e (n : Fin 13), P.E.IsPlain e → P.E.tail e = intPoint (innerTail (.inr n)) →
        P.E.modelThickness (fun i : Fin 4 => P.split (.inr i.castSucc)) (P.base o) g (.inl e) =
          innerThickness g (.inr n) := by
  refine ⟨fun a j => ?_, fun e n he ht => ?_⟩
  · by_cases ha : (a : ℕ) < 4
    · obtain ⟨k, hk, hs, hm⟩ := P.word.exists_edge ⟨a, ha⟩ j
      have key : ∀ (s : Fin 4 × Fin 8) (k : Fin 27), s ∈ slotTable.getD k [] → slotEdge s = k := by
        decide +kernel
      refine (P.word.modelThickness_edge (P.base o) g hk hm).trans ?_
      simp [innerThickness, ha, key _ ⟨k, hk⟩ hs]
    · have hno : ∀ k < 27, (.inr (P.split (.inr a), j) : P.E.Piece) ∉
          P.E.edgePath (fun i : Fin 4 => P.split (.inr i.castSucc)) k := fun k hk hm => by
        rcases P.word.mem_edgePath hk hm with ⟨s, -, e⟩ | ⟨-, n, -, e⟩
        · obtain ⟨e₁, -⟩ := Prod.ext_iff.1 (Sum.inr_injective e)
          exact ha (by rw [Sum.inr_injective (P.split.injective e₁)]; exact s.1.isLt)
        · exact Sum.inr_ne_inl e
      rw [IsBraidWord.modelThickness_outer (P.base o) g hno, pieceThickness_ladder P.uncoloured,
        show (P.base o (P.split (.inr a)) : ℕ) = 0 from val_splitState _ _ (o, fun _ => 0) (.inr a)]
      simp [innerThickness, ha]
  · by_cases hk : ∃ k < 27, (.inl e : P.E.Piece) ∈
        P.E.edgePath (fun i : Fin 4 => P.split (.inr i.castSucc)) k
    · obtain ⟨k, hk, hm⟩ := hk
      rw [P.word.modelThickness_edge (P.base o) g hk hm]
      obtain ⟨i, rfl, h⟩ := P.plain_edge hk hm
      have key : ∀ (i : Fin 5) (n : Fin 13),
          innerTail (.inr n) = innerTail (.inr (arcPiece i)) → n = arcPiece i := by
        decide +kernel
      obtain rfl := key i n (intPoint_injective (ht.symm.trans h))
      fin_cases i <;> rfl
    · have hne : ∀ i, n ≠ arcPiece i := by
        rintro i rfl
        obtain ⟨l, t, -⟩ := P.arc_facts i
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (edgeArc_eq i)
        simp only at e₁ e₂
        refine hk ⟨16 + (i : ℕ), by omega, ?_⟩
        obtain rfl := P.E.tail_injective (ht.trans t.symm)
        simp [edgePath, e₁, e₂, arcPath, plainRun, l, show 16 + (i : ℕ) < 21 by omega]
      simp only [not_exists, not_and] at hk
      rw [IsBraidWord.modelThickness_outer (P.base o) g hk]
      have h := fun i => (hne i : n ≠ ![10, 3, 11, 4, 12] i)
      simp [innerThickness, show n ≠ 10 from h 0, show n ≠ 3 from h 1, show n ≠ 11 from h 2,
        show n ≠ 4 from h 3, show n ≠ 12 from h 4, pieceThickness, he, P.uncoloured e]

/-- **Inside the disc a web of the model is standard.** -/
theorem innerSegments_web (o : Fin P.m → Fin 2) {g : List ℕ} (hg : isWeb g = true) :
    innerSegments disc (P.web o hg) = {s | ∃ y, innerThickness g y ≠ 0 ∧
      s = (intPoint (innerTail y), intPoint (innerHead y), innerThickness g y)} := by
  have t := (P.word.isThinning_model P.uncoloured (P.base o) hg).choose_spec
  obtain ⟨hT, hL⟩ := P.thickness_inner o g
  ext s
  constructor
  · rintro ⟨i, hti, hhi, rfl⟩
    set x := P.E.supportAt (P.E.modelThickness (fun i : Fin 4 => P.split (.inr i.castSucc))
      (P.base o) g) i
    have hne : P.E.modelThickness (fun i : Fin 4 => P.split (.inr i.castSucc)) (P.base o) g x ≠ 0 :=
      thickness_supportAt i
    have hv : P.E.IsValidPiece x :=
      P.E.isValidPiece_of_present fun e => hne (t.vanish x e)
    obtain ⟨y, ht, hh, hy⟩ := P.inner_cases hv hti hhi
    have hth : P.E.modelThickness (fun i : Fin 4 => P.split (.inr i.castSucc)) (P.base o) g x =
        innerThickness g y := by
      rcases hy with ⟨a, j, rfl, hx⟩ | ⟨n, e, rfl, hx⟩ <;> rw [hx]
      · exact hT a j
      · refine hL e n (fun c => ?_) (by rw [← ht, hx]; rfl)
        exact hv e hx c
    exact ⟨y, hth ▸ hne, Prod.ext ht (Prod.ext hh hth)⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hi₁, hi₂⟩ := inLattice_inner y
    obtain ⟨x, ht, hh, hth⟩ : ∃ x : P.E.Piece, P.E.pieceTail x = intPoint (innerTail y) ∧
        P.E.pieceHead x = intPoint (innerHead y) ∧
        P.E.modelThickness (fun i : Fin 4 => P.split (.inr i.castSucc)) (P.base o) g x =
          innerThickness g y := by
      rcases y with ⟨a, j⟩ | n
      · exact ⟨.inr (P.split (.inr a), j), (node_inside P.inside a).1 _,
          (node_inside P.inside a).1 _, hT a j⟩
      · obtain ⟨e, he, -, h₁, h₂⟩ := exists_link P.inside P.fits n
        exact ⟨.inl e, h₁, h₂, hL e n he h₁⟩
    obtain ⟨i, hi⟩ := exists_supportAt (g := P.E.modelThickness
      (fun i : Fin 4 => P.split (.inr i.castSucc)) (P.base o) g) (x := x) (hth ▸ hy)
    refine ⟨i, ?_, ?_, ?_⟩
    · show P.E.pieceTail (P.E.supportAt _ i) ∈ disc
      rw [hi, ht]; exact intPoint_mem.2 hi₁
    · show P.E.pieceHead (P.E.supportAt _ i) ∈ disc
      rw [hi, hh]; exact intPoint_mem.2 hi₂
    · show _ = (P.E.pieceTail (P.E.supportAt _ i), P.E.pieceHead (P.E.supportAt _ i),
        P.E.modelThickness _ _ g (P.E.supportAt _ i))
      rw [hi, ht, hh, hth]

/-- A piece that leaves the disc is on no edge between nodes of the model, or is a leg. -/
theorem thickness_outer (o : Fin P.m → Fin 2) (g : List ℕ) {x : P.E.Piece}
    (hx : P.E.pieceTail x ∉ disc ∨ P.E.pieceHead x ∉ disc) :
    P.E.modelThickness (fun i : Fin 4 => P.split (.inr i.castSucc)) (P.base o) g x =
      P.E.pieceThickness (P.base o) x := by
  refine IsBraidWord.modelThickness_outer (P.base o) g fun k hk hm => ?_
  rcases x with e | ⟨c, j⟩
  · obtain ⟨i, -, h⟩ := P.plain_edge hk hm
    obtain ⟨-, t, h'⟩ := P.arc_facts i
    obtain rfl := P.E.tail_injective (h.trans t.symm)
    exact hx.elim
      (fun f => f (show P.E.tail _ ∈ disc by rw [t]; exact intPoint_mem.2 (inLattice_inner _).1))
      fun f => f (show P.E.head _ ∈ disc by rw [h']; exact intPoint_mem.2 (inLattice_inner _).2)
  · rcases P.word.mem_edgePath hk hm with ⟨s, -, e⟩ | ⟨-, n, -, e⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inr_injective e)
      have := inLattice_inner (.inl (s.1.castSucc, s.2))
      exact hx.elim
        (fun f => f (show P.E.node _ _ ∈ disc by
          rw [(node_inside P.inside _).1]; exact intPoint_mem.2 this.1))
        fun f => f (show P.E.node _ _ ∈ disc by
          rw [(node_inside P.inside _).1]; exact intPoint_mem.2 this.2)
    · exact Sum.inr_ne_inl e

/-- **Outside the disc a web of the model is that of the outer choice.** -/
theorem outerSegments_web (o : Fin P.m → Fin 2) {g : List ℕ} (hg : isWeb g = true) :
    outerSegments disc (P.web o hg) = outerSegments disc (P.E.resolution (P.base o)) := by
  ext s
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hne : P.E.modelThickness (fun i : Fin 4 => P.split (.inr i.castSucc)) (P.base o) g
      (P.E.supportAt (P.E.modelThickness (fun i : Fin 4 => P.split (.inr i.castSucc))
        (P.base o) g) i) ≠ 0 := thickness_supportAt i
    rw [P.thickness_outer o g hi] at hne
    obtain ⟨j, jt, jh, -⟩ := ResolutionPieces.exists_segment P.E (P.base o) _ hne
    exact ⟨j, by rw [jt, jh]; exact hi, by rw [jt, jh]; rfl⟩
  · rintro ⟨j, hj, rfl⟩
    have hne := P.E.pieceThickness_pieceAt (P.base o) j
    rw [← P.thickness_outer o g hj] at hne
    obtain ⟨i, hi⟩ := exists_supportAt (g := P.E.modelThickness
      (fun i : Fin 4 => P.split (.inr i.castSucc)) (P.base o) g) hne
    refine ⟨i, ?_, ?_⟩
    · show P.E.pieceTail (P.E.supportAt _ i) ∉ _ ∨ P.E.pieceHead (P.E.supportAt _ i) ∉ _
      rw [hi]; exact hj
    · show _ = (P.E.pieceTail (P.E.supportAt _ i), P.E.pieceHead (P.E.supportAt _ i))
      rw [hi]; rfl

/-- The segments of the diagram are clear of the disc. -/
theorem hasClearSegments : HasClearSegments P.E disc :=
  hasClearSegments_of_strictConvex (strictConvex_roundDisc _ _) P.fits

/-- **A web of the model is clear of the disc outside.** -/
theorem isClearOutside_web (o : Fin P.m → Fin 2) {g : List ℕ} (hg : isWeb g = true) :
    IsClearOutside disc (P.web o hg) :=
  isClearOutside_of_pieces convex_disc nonempty_interior_disc P.fits P.hasClearSegments
    fun i => ⟨P.E.supportAt (P.E.modelThickness (fun i : Fin 4 => P.split (.inr i.castSucc))
      (P.base o) g) i, rfl, rfl⟩

end Placed

end FloerLinks.ThirdMove
