/-
The ordered decompositions of one cell.
-/
import Canon.Lemmas.Jacobi.Ring.SumOrder
import Canon.Lemmas.Jacobi.Ring.SumRestrict

/-!
# The ordered decompositions of one cell

At a point of a cell of a clustered pattern the ordered decompositions with this pattern and these
laps are the lists of the clusters, as placed pieces in the order of their parameters, next to the
lone vertices as a placed diagram of one line.

## Main definitions

* `Jacobi.ThinRing.clusterLegs`: the first legs of the clusters.
* `Jacobi.ThinRing.cellDecompositions`: the ordered decompositions of a cell at a point.
* `Jacobi.ThinRing.cellParts`: their parts.

## Main results

* `Jacobi.ThinRing.ncard_cellDecompositions`
* `Jacobi.ThinRing.multiplicity_of_mem_cellDecompositions`

This file contains lemmas and auxiliary definitions only.
-/

open Set

noncomputable section

namespace Jacobi.ThinRing

open Strands TangleDiagram
open Convergence (Config)

variable {R : RingData} {t s : ℕ} {P : Pattern t s R.laps} {col : Fin s → Fin R.laps}
  {D : Diagram (Fin t) (Fin s)}

/-- The first leg of a placed piece. -/
def PlacedPiece.key {n : ℕ} (p : PlacedPiece n t s) : Fin s := p.leg 0

variable (P) in
open Classical in
/-- The first legs of the clusters. -/
def clusterLegs : Finset (Fin s) :=
  Finset.univ.filter fun a => P.IsAnchor (Sum.inr a) ∧ ¬P.IsLone (Sum.inr a)

theorem mem_clusterLegs {a : Fin s} :
    a ∈ clusterLegs P ↔ P.IsAnchor (Sum.inr a) ∧ ¬P.IsLone (Sum.inr a) := by
  classical
  simp [clusterLegs]

/-- A vertex at whose anchor there is a second one is not lone. -/
theorem not_isLone_of_anchor_eq {v w : Fin t ⊕ Fin s} (hne : w ≠ v)
    (h : P.anchor w = P.anchor v) : ¬P.IsLone v := fun hv => hne (hv w h)

/-- The facts about the pieces of a decomposition that make them the clusters. -/
structure IsClusterList (P : Pattern t s R.laps) (col : Fin s → Fin R.laps)
    (Q : List (Piece R.laps)) (f : (pieceLine Q).V → Fin t) (g : (pieceLine Q).L → Fin s)
    (u : Fin s → ℝ) : Prop where
  anchor : ∀ v, P.anchor (Sum.map f g v) = Sum.inr (g (pieceRoot Q v))
  colour : ∀ l, pieceColour Q l = col (g l)
  order : ∀ l l', pieceIndex Q (Sum.inr l) = pieceIndex Q (Sum.inr l') →
    legNumber Q l < legNumber Q l' → g l < g l'
  mono : ∀ l l', pieceIndex Q (Sum.inr l) < pieceIndex Q (Sum.inr l') →
    u (g (pieceRoot Q (Sum.inr l))) < u (g (pieceRoot Q (Sum.inr l')))

/-- Clusters that are all covered give placed pieces that are clusters. -/
theorem isClusterPiece_splitParts {u : Fin s → ℝ} : ∀ (Q : List (Piece R.laps))
    (f : (pieceLine Q).V → Fin t) (g : (pieceLine Q).L → Fin s), IsClusterList P col Q f g u →
    Function.Injective f → Function.Injective g → IsPart D (pieceLine Q).graph f g →
    (∀ w l, P.anchor w = Sum.inr (g (pieceRoot Q (Sum.inr l))) → w ∈ range (Sum.map f g)) →
    (∀ p ∈ splitParts Q f g, IsClusterPiece P col D p.key p) ∧
      (∀ a, a ∈ (splitParts Q f g).map PlacedPiece.key ↔ ∃ l, g (pieceRoot Q (Sum.inr l)) = a) ∧
      ((splitParts Q f g).map PlacedPiece.key).Pairwise fun a b => u a < u b
  | [], f, g, _, _, _, _, _ => ⟨fun p hp => absurd hp List.not_mem_nil,
      fun a => ⟨fun h => absurd h List.not_mem_nil, fun ⟨l, _⟩ => Empty.elim l⟩,
      List.Pairwise.nil⟩
  | P₀ :: Q, f, g, hC, hf, hg, hpart, hfull => by
    obtain ⟨hp0, hp1⟩ := isPart_sum_iff.1 hpart
    have hC' : IsClusterList P col Q (f ∘ Sum.inr) (g ∘ Sum.inr) u := by
      refine ⟨fun v => ?_, fun l => hC.colour (Sum.inr l),
        fun l l' e h => hC.order (Sum.inr l) (Sum.inr l') (congrArg Fin.succ e) h,
        fun l l' h => hC.mono (Sum.inr l) (Sum.inr l') (Fin.succ_lt_succ_iff.2 h)⟩
      rcases v with v | l
      exacts [hC.anchor (Sum.inl (Sum.inr v)), hC.anchor (Sum.inr (Sum.inr l))]
    have hfull' : ∀ w l, P.anchor w = Sum.inr ((g ∘ Sum.inr) (pieceRoot Q (Sum.inr l))) →
        w ∈ range (Sum.map (f ∘ Sum.inr) (g ∘ Sum.inr)) := fun w l hw => by
      obtain ⟨v, rfl⟩ := hfull w (Sum.inr l) hw
      have h := (hC.anchor v).symm.trans hw
      rcases v with (v | v) | (v | v)
      · exact absurd (hg (Sum.inr_injective h)) Sum.inl_ne_inr
      · exact ⟨Sum.inl v, rfl⟩
      · exact absurd (hg (Sum.inr_injective h)) Sum.inl_ne_inr
      · exact ⟨Sum.inr v, rfl⟩
    obtain ⟨ih1, ih2, ih3⟩ := isClusterPiece_splitParts Q (f ∘ Sum.inr) (g ∘ Sum.inr) hC'
      (hf.comp Sum.inr_injective) (hg.comp Sum.inr_injective) hp1 hfull'
    refine ⟨List.forall_mem_cons.2 ⟨?_, ih1⟩, fun a => ?_, List.pairwise_cons.2 ⟨?_, ih3⟩⟩
    · refine ⟨rfl, fun l l' h => hC.order (Sum.inl l) (Sum.inl l') rfl h,
        hf.comp Sum.inl_injective, fun l => ⟨fun h => ?_, ?_⟩, fun i => ⟨fun h => ?_, ?_⟩,
        fun l => hC.colour (Sum.inl l), hp0⟩
      · obtain ⟨v, hv⟩ := hfull (Sum.inr l) (Sum.inl (0 : Fin (P₀.s + 1))) h
        rcases v with v | v | v
        · exact absurd hv Sum.inl_ne_inr
        · exact ⟨v, Sum.inr_injective hv⟩
        · rw [← hv] at h
          exact absurd (hg (Sum.inr_injective ((hC.anchor (Sum.inr (Sum.inr v))).symm.trans h)))
            Sum.inr_ne_inl
      · rintro ⟨x, rfl⟩
        exact hC.anchor (Sum.inr (Sum.inl x))
      · obtain ⟨v, hv⟩ := hfull (Sum.inl i) (Sum.inl (0 : Fin (P₀.s + 1))) h
        rcases v with (v | v) | v
        · exact ⟨v, Sum.inl_injective hv⟩
        · rw [← hv] at h
          exact absurd (hg (Sum.inr_injective ((hC.anchor (Sum.inl (Sum.inr v))).symm.trans h)))
            Sum.inr_ne_inl
        · exact absurd hv Sum.inr_ne_inl
      · rintro ⟨x, rfl⟩
        exact hC.anchor (Sum.inl (Sum.inl x))
    · rw [splitParts, List.map_cons, List.mem_cons, ih2]
      constructor
      · rintro (rfl | ⟨l, rfl⟩)
        exacts [⟨Sum.inl (0 : Fin (P₀.s + 1)), rfl⟩, ⟨Sum.inr l, rfl⟩]
      · rintro ⟨l | l, rfl⟩
        exacts [Or.inl rfl, Or.inr ⟨l, rfl⟩]
    · intro b hb
      obtain ⟨l, rfl⟩ := (ih2 b).1 hb
      exact hC.mono (Sum.inl (0 : Fin (P₀.s + 1))) (Sum.inr l) (Fin.succ_pos _)

/-- Placed pieces that are clusters, in the order of the parameters, make such a list. -/
theorem isClusterList_joinParts {u : Fin s → ℝ} : ∀ ps : List (PlacedPiece R.laps t s),
    (∀ p ∈ ps, IsClusterPiece P col D p.key p) →
    (ps.map PlacedPiece.key).Pairwise (fun a b => u a < u b) →
    IsClusterList P col (partsEquiv ps).1 (partsEquiv ps).2.1 (partsEquiv ps).2.2 u ∧
      ∀ l, (partsEquiv ps).2.2 (pieceRoot (partsEquiv ps).1 (Sum.inr l)) ∈
        ps.map PlacedPiece.key
  | [], _, _ => ⟨⟨fun v => by rcases v with v | l <;> exact Empty.elim ‹_›,
      fun l => Empty.elim l, fun l => Empty.elim l, fun l => Empty.elim l⟩, fun l => Empty.elim l⟩
  | p :: ps, hall, hpw => by
    rw [List.forall_mem_cons] at hall
    rw [List.map_cons, List.pairwise_cons] at hpw
    obtain ⟨hC, hkeys⟩ := isClusterList_joinParts ps hall.2 hpw.2
    refine ⟨⟨fun v => ?_, fun l => ?_, fun l l' e h => ?_, fun l l' h => ?_⟩, fun l => ?_⟩
    · rcases v with (v | v) | (v | v)
      · exact ((hall.1.mem_vertex _).2 ⟨v, rfl⟩).trans rfl
      · exact hC.anchor (Sum.inl v)
      · exact ((hall.1.mem_leg _).2 ⟨v, rfl⟩).trans rfl
      · exact hC.anchor (Sum.inr v)
    · rcases l with l | l
      exacts [hall.1.colour l, hC.colour l]
    · rcases l with l | l <;> rcases l' with l' | l'
      · exact hall.1.strictMono_leg (Fin.lt_def.2 h)
      · exact absurd e.symm (Fin.succ_ne_zero _)
      · exact absurd e (Fin.succ_ne_zero _)
      · exact hC.order l l' (Fin.succ_inj.mp e) h
    · rcases l with l | l <;> rcases l' with l' | l'
      · exact absurd h (lt_irrefl _)
      · exact hpw.1 _ (hkeys l')
      · exact absurd (Fin.lt_def.1 h) (Nat.not_lt_zero _)
      · exact hC.mono l l' (Fin.succ_lt_succ_iff.1 h)
    · rcases l with l | l
      exacts [List.mem_cons_self, List.mem_cons_of_mem _ (hkeys l)]

/-! ### The decompositions -/

variable (P col D) in
/-- The ordered decompositions of a diagram with a pattern and laps at a point. -/
def cellDecompositions (z : Config t s) : Set (Decomposition R.laps t s) :=
  {δ | δ.assembled = D ∧ δ.pattern = P ∧ δ.legColour = col ∧ δ.IsOrdered z}

/-- The pieces and the rest of a decomposition with the names of their vertices and legs. -/
def cellParts (δ : Decomposition R.laps t s) :
    List (PlacedPiece R.laps t s) × PlacedRest t s :=
  (splitParts δ.pieces (δ.vertexEquiv ∘ Sum.inl) (δ.legEquiv ∘ Sum.inl),
    ⟨δ.verts, δ.legs, δ.rest, δ.linked, δ.vertexEquiv ∘ Sum.inr, δ.legEquiv ∘ Sum.inr⟩)

/-- The parts of an ordered decomposition. -/
theorem cellParts_mem {z : Config t s} {δ : Decomposition R.laps t s}
    (hδ : δ ∈ cellDecompositions P col D z) :
    (∀ p ∈ (cellParts δ).1, IsClusterPiece P col D p.key p) ∧
      ((cellParts δ).1.map PlacedPiece.key).Pairwise (fun a b => z.1 a < z.1 b) ∧
      (∀ a, a ∈ (cellParts δ).1.map PlacedPiece.key ↔ a ∈ clusterLegs P) ∧
      IsLoneRest P D z.1 (cellParts δ).2 := by
  obtain ⟨hD, rfl, rfl, hord⟩ := hδ
  set f := δ.vertexEquiv ∘ Sum.inl
  set g := δ.legEquiv ∘ Sum.inl
  have hparts : IsPart D (pieceLine δ.pieces).graph f g ∧
      IsPart D δ.rest (δ.vertexEquiv ∘ Sum.inr) (δ.legEquiv ∘ Sum.inr) :=
    isPart_sum_iff.1 fun h => by
      rw [← hD]
      exact ((pieceLine δ.pieces).graph.sum δ.rest).map_pair_apply
        (halfEdgeEquiv δ.vertexEquiv δ.legEquiv) h
  have hC : IsClusterList δ.pattern δ.legColour δ.pieces f g z.1 := by
    refine ⟨fun v => ?_, fun l => (δ.legColour_pieces l).symm, hord.legs, fun l l' h => ?_⟩
    · rcases v with v | l
      exacts [δ.anchor_pieces (Sum.inl v), δ.anchor_pieces (Sum.inr l)]
    · have hp : ∀ l, parameters (fun P => movingPieceParameter P) δ.pieces (δ.coordinates z).1
          (pieceIndex δ.pieces (Sum.inr l)) = z.1 (g (pieceRoot δ.pieces (Sum.inr l))) :=
        fun l => by
          rw [δ.coordinates_apply, parameters_listSplit]
          rfl
      rw [← hp, ← hp]
      exact hord.pieces h
  have hfull : ∀ w l, δ.pattern.anchor w = Sum.inr (g (pieceRoot δ.pieces (Sum.inr l))) →
      w ∈ range (Sum.map f g) := fun w l hw => by
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := δ.exists_vertexIndex_eq w
    · exact ⟨v, by rcases v with v | l <;> rfl⟩
    · rw [δ.anchor_rest] at hw
      rcases v with v | v
      · exact absurd hw Sum.inl_ne_inr
      · exact absurd (δ.legEquiv.injective (Sum.inr_injective hw)) Sum.inr_ne_inl
  obtain ⟨h1, h2, h3⟩ := isClusterPiece_splitParts δ.pieces f g hC
    (δ.vertexEquiv.injective.comp Sum.inl_injective) (δ.legEquiv.injective.comp Sum.inl_injective)
    hparts.1 hfull
  refine ⟨h1, h3, fun a => ?_, ?_⟩
  · refine (h2 a).trans (Iff.trans ?_ mem_clusterLegs.symm)
    constructor
    · rintro ⟨l, rfl⟩
      refine ⟨?_, δ.not_isLone_pieces (Sum.inr (pieceRoot δ.pieces (Sum.inr l)))⟩
      refine (δ.anchor_pieces (Sum.inr (pieceRoot δ.pieces (Sum.inr l)))).trans ?_
      rw [(pieceIndex_pieceRoot δ.pieces (Sum.inr l)).2]
      rfl
    · rintro ⟨ha, hlone⟩
      obtain ⟨x | x, rfl⟩ := δ.legEquiv.surjective a
      · exact ⟨x, Sum.inr_injective ((δ.anchor_pieces (Sum.inr x)).symm.trans ha)⟩
      · exact absurd (δ.isLone_rest (Sum.inr x)) hlone
  · refine ⟨fun l l' h => ?_, δ.vertexEquiv.injective.comp Sum.inr_injective,
      fun l => ⟨fun h => ?_, ?_⟩, fun i => ⟨fun h => ?_, ?_⟩, hparts.2⟩
    · show z.1 (δ.legEquiv (Sum.inr l)) < z.1 (δ.legEquiv (Sum.inr l'))
      refine ((δ.linePart_fst z l).symm.trans_lt ?_).trans_eq (δ.linePart_fst z l')
      have := hord.rest h
      rwa [δ.coordinates_apply] at this
    · obtain ⟨x | x, rfl⟩ := δ.legEquiv.surjective l
      exacts [absurd h (δ.not_isLone_pieces (Sum.inr x)), ⟨x, rfl⟩]
    · rintro ⟨x, rfl⟩
      exact δ.isLone_rest (Sum.inr x)
    · obtain ⟨x | x, rfl⟩ := δ.vertexEquiv.surjective i
      exacts [absurd h (δ.not_isLone_pieces (Sum.inl x)), ⟨x, rfl⟩]
    · rintro ⟨x, rfl⟩
      exact δ.isLone_rest (Sum.inl x)

/-- Parts of ordered decompositions of one cell determine them. -/
theorem injOn_cellParts (z : Config t s) :
    InjOn cellParts (cellDecompositions P col D z) := by
  intro δ hδ δ' hδ' h
  obtain ⟨Q, v, l, M, hM, eV, c, eL⟩ := δ
  obtain ⟨Q', v', l', M', hM', eV', c', eL'⟩ := δ'
  simp only [cellParts, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' := partsEquiv.symm.injective (a₁ := ⟨Q, (eV ∘ Sum.inl, eL ∘ Sum.inl)⟩)
    (a₂ := ⟨Q', (eV' ∘ Sum.inl, eL' ∘ Sum.inl)⟩) h1
  injection h1' with hQ hfg
  subst hQ
  injection h2 with hv hl hrest hvi hli
  subst hv hl
  obtain ⟨hf, hg⟩ := Prod.ext_iff.1 (eq_of_heq hfg)
  cases eq_of_heq hrest
  obtain rfl : eV = eV' := Equiv.ext fun x => by
    rcases x with x | x
    exacts [congrFun hf x, congrFun (eq_of_heq hvi) x]
  obtain rfl : eL = eL' := Equiv.ext fun x => by
    rcases x with x | x
    exacts [congrFun hg x, congrFun (eq_of_heq hli) x]
  obtain rfl : c = c' := funext fun x => by
    have e := congrFun (hδ.2.2.1.trans hδ'.2.2.1.symm) (eL (Sum.inr x))
    simpa [Decomposition.legColour] using e
  rfl

/-- Clusters in their order next to the lone vertices come from an ordered decomposition. -/
theorem exists_cellParts_eq (hP : P.Valid) (hC : P.Clustered D) (hcol : P.Fits col)
    {z : Config t s} {ps : List (PlacedPiece R.laps t s)} {q : PlacedRest t s}
    (hps : ∀ p ∈ ps, IsClusterPiece P col D p.key p)
    (hpw : (ps.map PlacedPiece.key).Pairwise fun a b => z.1 a < z.1 b)
    (hkeys : ∀ a, a ∈ ps.map PlacedPiece.key ↔ a ∈ clusterLegs P)
    (hq : IsLoneRest P D z.1 q) :
    ∃ δ ∈ cellDecompositions P col D z, cellParts δ = (ps, q) := by
  obtain ⟨⟨Q, f, g⟩, hx⟩ : ∃ x, x = partsEquiv ps := ⟨_, rfl⟩
  obtain rfl : ps = partsEquiv.symm ⟨Q, (f, g)⟩ := by rw [hx, Equiv.symm_apply_apply]
  set ps := partsEquiv.symm ⟨Q, (f, g)⟩
  obtain ⟨hL, hroot⟩ := isClusterList_joinParts (u := z.1) ps hps hpw
  have hrange := range_partsEquiv ps
  have hpart := (isPart_partsEquiv D ps).2 fun p hp => (hps p hp).isPart
  have hinj := injective_partsEquiv ps (fun p hp => ⟨(hps p hp).injective_vertex,
    (hps p hp).strictMono_leg.injective⟩) ((List.pairwise_map.1 hpw).imp_of_mem
      fun {p p'} hp hp' h => by
        refine ⟨disjoint_left.2 fun i h1 h2 => ?_, disjoint_left.2 fun i h1 h2 => ?_⟩
        · have := Sum.inr_injective ((((hps p hp).mem_vertex i).2 h1).symm.trans
            (((hps p' hp').mem_vertex i).2 h2))
          exact lt_irrefl _ (this ▸ h)
        · have := Sum.inr_injective ((((hps p hp).mem_leg i).2 h1).symm.trans
            (((hps p' hp').mem_leg i).2 h2))
          exact lt_irrefl _ (this ▸ h))
  rw [← hx] at hL hroot hrange hpart hinj
  have hnl : ∀ v, ¬P.IsLone (Sum.map f g v) := fun v => by
    obtain ⟨w, hne, hw⟩ := exists_ne_pieceIndex_eq Q v
    refine not_isLone_of_anchor_eq (w := Sum.map f g w) (fun e => hne (hinj.1.sumMap hinj.2 e)) ?_
    rw [hL.anchor, hL.anchor, (pieceRoot_eq_iff Q).2 hw]
  -- all vertices are named
  have hcov : ∀ w, ¬P.IsLone w → ∃ p ∈ ps, P.anchor w = Sum.inr p.key := fun w hw => by
    obtain ⟨a, ha⟩ := hC.leg w hw
    have hia : P.IsAnchor (Sum.inr a) := ha ▸ hP.idem w
    have hla : ¬P.IsLone (Sum.inr a) := fun h => by
      obtain rfl := h w (ha.trans hia.symm)
      exact hw h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ((hkeys a).2 (mem_clusterLegs.2 ⟨hia, hla⟩))
    exact ⟨p, hp, ha⟩
  let eV : (pieceLine Q).V ⊕ Fin q.verts ≃ Fin t := Equiv.ofBijective (Sum.elim f q.vertex) <| by
    refine ⟨hinj.1.sumElim hq.injective_vertex fun a b e => ?_, fun i => ?_⟩
    · exact hnl (Sum.inl a) (show P.IsLone (Sum.inl (f a)) by
        rw [show f a = q.vertex b from e]
        exact (hq.mem_vertex _).2 ⟨b, rfl⟩)
    · by_cases h : P.IsLone (Sum.inl i)
      · obtain ⟨x, hx'⟩ := (hq.mem_vertex i).1 h
        exact ⟨Sum.inr x, hx'⟩
      · obtain ⟨p, hp, hpi⟩ := hcov _ h
        have hm : i ∈ range f := hrange.1 ▸ mem_iUnion₂.2 ⟨p, hp, ((hps p hp).mem_vertex i).1 hpi⟩
        obtain ⟨x, hx'⟩ := hm
        exact ⟨Sum.inl x, hx'⟩
  let eL : (pieceLine Q).L ⊕ Fin q.legs ≃ Fin s := Equiv.ofBijective (Sum.elim g q.leg) <| by
    refine ⟨hinj.2.sumElim (fun a b e => hq.strictMono_key.injective (congrArg z.1 e))
      fun a b e => ?_, fun i => ?_⟩
    · exact hnl (Sum.inr a) (show P.IsLone (Sum.inr (g a)) by
        rw [show g a = q.leg b from e]
        exact (hq.mem_leg _).2 ⟨b, rfl⟩)
    · by_cases h : P.IsLone (Sum.inr i)
      · obtain ⟨x, hx'⟩ := (hq.mem_leg i).1 h
        exact ⟨Sum.inr x, hx'⟩
      · obtain ⟨p, hp, hpi⟩ := hcov _ h
        have hm : i ∈ range g := hrange.2 ▸ mem_iUnion₂.2 ⟨p, hp, ((hps p hp).mem_leg i).1 hpi⟩
        obtain ⟨x, hx'⟩ := hm
        exact ⟨Sum.inl x, hx'⟩
  let δ : Decomposition R.laps t s :=
    ⟨Q, q.verts, q.legs, q.rest, q.linked, eV, col ∘ q.leg, eL⟩
  have hcolour : δ.legColour = col := funext fun l => by
    obtain ⟨x | x, rfl⟩ := eL.surjective l
    · exact (δ.legColour_pieces x).trans (hL.colour x)
    · exact (congrArg (Sum.elim (pieceColour Q) (col ∘ q.leg)) (eL.symm_apply_apply _)).trans rfl
  have hanchor : δ.pattern.anchor = P.anchor := funext fun w => by
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := δ.exists_vertexIndex_eq w
    · rw [δ.anchor_pieces]
      rcases v with v | v
      exacts [(hL.anchor (Sum.inl v)).symm, (hL.anchor (Sum.inr v)).symm]
    · rw [δ.anchor_rest]
      refine (Pattern.isAnchor_of_isLone hP ?_).symm
      rcases v with v | v
      exacts [(hq.mem_vertex _).2 ⟨v, rfl⟩, (hq.mem_leg _).2 ⟨v, rfl⟩]
  have hpat : δ.pattern = P := by
    have hlap : δ.pattern.lap = P.lap := funext fun l => by
      have h1 : δ.pattern.winding l = P.winding l := by
        rw [δ.fits_pattern l (δ.rootLeg l) rfl, hcolour,
          hcol l (δ.rootLeg l) (congrFun hanchor (Sum.inr l)).symm]
      exact Fin.ext (by simpa [Pattern.winding] using h1)
    rcases hδP : δ.pattern with ⟨A, L⟩
    rw [hδP] at hanchor hlap
    subst hanchor hlap
    rfl
  refine ⟨δ, ⟨?_, hpat, hcolour, ⟨?_, fun l l' h => ?_, hL.order⟩⟩, ?_⟩
  · have h := isPart_sum_iff (f := ⇑eV) (g := ⇑eL).2
      ⟨show IsPart D (pieceLine Q).graph f g from hpart,
        show IsPart D q.rest q.vertex q.leg from hq.isPart⟩
    refine Diagram.ext fun y => ?_
    obtain ⟨x, rfl⟩ := (halfEdgeEquiv eV eL).surjective y
    exact (((pieceLine Q).graph.sum q.rest).map_pair_apply (halfEdgeEquiv eV eL) x).trans
      (h x).symm
  · intro i j hij
    obtain ⟨l, rfl⟩ := exists_pieceIndex Q i
    obtain ⟨l', rfl⟩ := exists_pieceIndex Q j
    rw [δ.coordinates_apply, parameters_listSplit, parameters_listSplit]
    exact hL.mono l l' hij
  · rw [δ.coordinates_apply, δ.linePart_fst, δ.linePart_fst]
    exact hq.strictMono_key h
  · rfl

/-- **The ordered decompositions of a cell at a point are as many as the choices of their
parts.** -/
theorem ncard_cellDecompositions (hP : P.Valid) (hC : P.Clustered D) (hcol : P.Fits col)
    {z : Config t s} (hz : ∀ a ∈ clusterLegs P, ∀ b ∈ clusterLegs P, z.1 a = z.1 b → a = b)
    (hfin : ∀ a ∈ clusterLegs P, {p | IsClusterPiece P col D a p}.Finite) :
    (cellDecompositions P col D z).ncard =
      (∏ a ∈ clusterLegs P, {p | IsClusterPiece P col D a p}.ncard) *
        {q | IsLoneRest P D z.1 q}.ncard := by
  classical
  set le : Fin s → Fin s → Bool := fun a b => decide (z.1 a ≤ z.1 b)
  set L := (clusterLegs P).toList.mergeSort le
  have hperm : L.Perm (clusterLegs P).toList := List.mergeSort_perm _ _
  have hLmem : ∀ a, a ∈ L ↔ a ∈ clusterLegs P := fun a => by rw [hperm.mem_iff, Finset.mem_toList]
  have hnd : L.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList _)
  have hLpw : L.Pairwise fun a b => z.1 a < z.1 b := by
    have h := List.pairwise_mergeSort (le := le)
      (fun a b c h1 h2 => by simp only [le, decide_eq_true_eq] at *; exact h1.trans h2)
      (fun a b => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      (clusterLegs P).toList
    refine (h.and hnd).imp_of_mem fun {a b} ha hb h => ?_
    exact lt_of_le_of_ne (of_decide_eq_true h.1)
      fun e => h.2 (hz a ((hLmem a).1 ha) b ((hLmem b).1 hb) e)
  set good := fun a => {p | a ∈ clusterLegs P ∧ IsClusterPiece P col D a p}
  set T := {l : List (PlacedPiece R.laps t s) | l.map PlacedPiece.key = L ∧
    ∀ p ∈ l, p ∈ good p.key}
  have himg : cellParts '' cellDecompositions P col D z = T ×ˢ {q | IsLoneRest P D z.1 q} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨δ, hδ, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := cellParts_mem hδ
      refine ⟨⟨List.Perm.eq_of_pairwise (fun a b _ _ h h' => absurd h' h.not_gt) h2 hLpw ?_,
        fun p hp => ⟨(h3 _).1 (List.mem_map_of_mem hp), h1 p hp⟩⟩, h4⟩
      refine (List.perm_ext_iff_of_nodup (h2.imp fun h e => h.ne (congrArg z.1 e)) hnd).2 fun a => ?_
      rw [h3, hLmem]
    · rintro ⟨ps, q⟩ ⟨⟨hmap, hall⟩, hq⟩
      obtain ⟨δ, hδ, e⟩ := exists_cellParts_eq hP hC hcol (z := z) (fun p hp => (hall p hp).2)
        (hmap ▸ hLpw)
        (fun a => hmap ▸ hLmem a) hq
      exact ⟨δ, hδ, e⟩
  have hgood : ∀ a, (good a).Finite := fun a => by
    by_cases ha : a ∈ clusterLegs P
    · exact (hfin a ha).subset fun p hp => hp.2
    · exact Set.finite_empty.subset fun p hp => absurd hp.1 ha
  obtain ⟨-, hT⟩ := ncard_lists PlacedPiece.key good (fun a p hp => hp.2.root) hgood L
  rw [← (injOn_cellParts z).ncard_image, himg, ncard_prod, hT]
  congr 1
  rw [← List.prod_toFinset _ hnd]
  refine Finset.prod_congr (Finset.ext fun a => by rw [List.mem_toFinset, hLmem]) fun a ha => ?_
  exact congrArg Set.ncard (ext fun p => and_iff_right ha)

/-- The number of numberings of the parts of an ordered decomposition of a cell. -/
theorem multiplicity_of_mem_cellDecompositions {z : Config t s} {δ : Decomposition R.laps t s}
    (hδ : δ ∈ cellDecompositions P col D z) :
    δ.multiplicity = (∏ a ∈ clusterLegs P,
      ((Nat.card {i // P.anchor (Sum.inl i) = Sum.inr a}).factorial : ℝ)) *
        (Nat.card {i // P.IsLone (Sum.inl i)}).factorial := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := cellParts_mem hδ
  have hcard : ∀ p ∈ (cellParts δ).1,
      Nat.card {i // P.anchor (Sum.inl i) = Sum.inr p.key} = p.piece.t := fun p hp => by
    rw [← Nat.card_fin p.piece.t]
    refine Nat.card_congr ((Equiv.subtypeEquivRight fun i => (h1 p hp).mem_vertex i).trans
      (Equiv.ofInjective _ (h1 p hp).injective_vertex).symm)
  have hpieces : (cellParts δ).1.map PlacedPiece.piece = δ.pieces := by
    rw [← fst_partsEquiv]
    exact congrArg Sigma.fst (joinParts_splitParts δ.pieces _ _)
  have hrest : Nat.card {i // P.IsLone (Sum.inl i)} = δ.verts := by
    rw [← Nat.card_fin δ.verts]
    exact Nat.card_congr ((Equiv.subtypeEquivRight fun i => h4.mem_vertex i).trans
      (Equiv.ofInjective _ h4.injective_vertex).symm)
  rw [Decomposition.multiplicity, hrest, ← hpieces, List.map_map]
  congr 1
  have hnd : ((cellParts δ).1.map PlacedPiece.key).Nodup :=
    h2.imp fun h e => h.ne (congrArg z.1 e)
  have hS : ((cellParts δ).1.map PlacedPiece.key).toFinset = clusterLegs P :=
    Finset.ext fun a => by rw [List.mem_toFinset, h3]
  rw [← hS, List.prod_toFinset _ hnd, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
  simp only [Function.comp_apply, hcard p hp]

end Jacobi.ThinRing

end
