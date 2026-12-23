import Canon.Diagram.KnotDiagram
import Canon.Lemmas.BorderedKnot.Invariance.Topology.LinkedDiagrams
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LevelPicture
import Canon.Lemmas.FoamCategories.Sl2.SmoothedStrands
import Canon.Lemmas.LinkPoly.CableKnot

/-!
# Linked words are the words of knot diagrams

The rows of a closed word of slabs are a sliced diagram.  The word is linked exactly when the code
of this diagram is a knot diagram.  The empty word is an exception: it has no points at all, so it
is linked, and its diagram has no component.

## Main results

* `Published3.Links.BorderedKnot.isLinked_iff_isKnotDiagram`: linked words and knot diagrams.
* `Published3.Links.BorderedKnot.isLinked_nil`: the empty word.
-/

namespace Published3.Links.BorderedKnot

open _root_.BorderedKnot Diagram Diagram.Sliced Function
open _root_.BorderedKnot.StateSum (IsRowDiagram Entering stepPerm IsEntering levelOf CodeOf)
open Knot.CrowellMurasugi (succPerm arrival arrival_succPerm out_arrival arrival_injective succ)
open LinkPoly.Descent (nextPass nextPass_apply)
open Autonomous.WordCat TangleB
open Kontsevich.CutWalk (slabRow piece)

/-! ### Knot diagrams among the row diagrams -/

section Rows

variable {w : List (List Elementary)} {o : List (List Bool)}

/-- Visits on one cycle lie on one component of the code, and conversely. -/
lemma sameCycle_succPerm_iff {D : PD} (O : D.Orientation) (v v' : D.Crossing × Bool) :
    (succPerm O).SameCycle v v' ↔
      D.componentOf (arrival O v) = D.componentOf (arrival O v') := by
  have hinv : nextPass D = (D.oppPerm * D.edgePerm)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left (Equiv.ext fun d => ?_)
    show D.edge (D.opp (D.opp (D.edge d))) = d
    rw [D.opp_opp, D.edge_edge]
  have hpow : ∀ (k : ℕ) (v), (nextPass D ^ k) (arrival O v) = arrival O ((succPerm O ^ k) v) := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro v
      rw [pow_succ, Equiv.Perm.mul_apply, ← arrival_succPerm, ih, pow_succ, Equiv.Perm.mul_apply]
  have hsame : ∀ d d', (D.oppPerm * D.edgePerm).SameCycle d d' ↔ (nextPass D).SameCycle d d' :=
    fun d d' => by rw [hinv, Equiv.Perm.sameCycle_inv]
  rw [D.componentOf_eq_iff_sameCycle, hsame, hsame]
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    exact .inl ⟨k, by rw [zpow_natCast, hpow]⟩
  · rintro (h | h)
    · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      rw [hpow] at hk
      exact ⟨k, by rw [zpow_natCast]; exact arrival_injective O hk⟩
    · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      rw [hpow] at hk
      have := out_arrival O ((succPerm O ^ k) v)
      rw [hk, O.out_edge, out_arrival] at this
      exact absurd this (by simp)

/-- An oriented row diagram has a strand. -/
lemma nonempty_entering (hd : IsRowDiagram w o) : Nonempty (Entering w o) := by
  obtain ⟨g, hg, -⟩ := hd.exists_entering (i := w.length - 1) (le_refl 1)
    (by rw [(Regions.last_row hd).2.2]; omega)
  exact ⟨⟨g, hg⟩⟩

/-- The strands without crossings of a row diagram give the free circles of its code. -/
lemma loops_toPD (hd : IsRowDiagram w o) : (toPD w).loops = (FoamCat.freeLeaders w).length := by
  generalize hD : toPD w = D
  rw [toPD_eq] at hD
  simp only [dif_pos (And.intro hd.sliced hd.edgeFun_pairing)] at hD
  subst hD
  rfl

/-- An end or the other end of its strand is entered by the oriented diagram. -/
lemma exists_entering_eq (hd : IsRowDiagram w o) {g : ℕ × Bool × ℕ} (hg : IsEnd w g) :
    ∃ h : Entering w o, h.1 = g ∨ h.1 = exit w g := by
  cases ha : along o g
  · exact ⟨⟨exit w g, hg.exit, by rw [hd.along_exit hg, ha]; rfl⟩, .inr rfl⟩
  · exact ⟨⟨g, hg, ha⟩, .inl rfl⟩

/-- Ends entered on one cycle follow each other. -/
lemma exists_iterate_of_sameCycle (hd : IsRowDiagram w o) {g h : Entering w o}
    (hgh : (stepPerm hd ∅).SameCycle g h) : ∃ n, (Sliced.next w)^[n] g.1 = h.1 := by
  obtain ⟨n, rfl⟩ := hgh.exists_nat_pow_eq
  refine ⟨n, ?_⟩
  rw [Equiv.Perm.coe_pow, StateSum.stepPerm_iterate_val]
  congr 2

/-- Ends that follow each other are entered on one cycle. -/
lemma sameCycle_of_iterate (hd : IsRowDiagram w o) {g h : Entering w o} {n : ℕ}
    (hgh : (Sliced.next w)^[n] g.1 = h.1) : (stepPerm hd ∅).SameCycle g h := by
  refine ⟨n, Subtype.ext ?_⟩
  rw [zpow_natCast, Equiv.Perm.coe_pow, StateSum.stepPerm_iterate_val, ← hgh]
  congr 2

/-- The code of an oriented row diagram is a knot diagram exactly when all its strands are one
closed curve. -/
theorem isKnotDiagram_toPD_iff (hd : IsRowDiagram w o) :
    (toPD w).IsKnotDiagram ↔ ∀ g h : Entering w o, (stepPerm hd ∅).SameCycle g h := by
  obtain ⟨O, hO⟩ := hd.exists_orientation
  obtain ⟨C⟩ := hd.nonempty_codeOf O hO
  have hcycle : ∀ v v', (stepPerm hd ∅).SameCycle (C.visitPt hd v) (C.visitPt hd v') ↔
      (toPD w).componentOf (arrival O v) = (toPD w).componentOf (arrival O v') := fun v v' => by
    rw [← sameCycle_succPerm_iff, ← Knot.CrowellMurasugi.succ_empty (σ := succPerm O),
      ← C.sameCycle_iff hd]
    simp [CodeOf.rows]
  have hdart : ∀ d, ∃ v, (toPD w).componentOf (arrival O v) = (toPD w).componentOf d := by
    intro d
    cases hd' : O.out d
    · exact ⟨_, congrArg _ (Knot.CrowellMurasugi.arrival_toVisit O hd')⟩
    · have he : O.out ((toPD w).edge d) = false := by rw [O.out_edge, hd', Bool.not_true]
      exact ⟨_, (congrArg _ (Knot.CrowellMurasugi.arrival_toVisit O he)).trans
        ((toPD w).componentOf_edge d)⟩
  rw [PD.IsKnotDiagram, and_iff_right (toPD w).planar.out]
  constructor
  · intro h1 g h
    rcases (toPD w).numComponents_eq_one_iff.1 h1 with ⟨hn, hl⟩ | ⟨-, hl⟩
    · exact hd.sameCycle_of_leaders ((hd.loops_of_numCrossings hn).2.symm.trans hl).le g h
    · have hvisit : ∀ g : Entering w o, ∃ v, (stepPerm hd ∅).SameCycle g (C.visitPt hd v) := by
        intro g
        obtain ⟨n, hn⟩ := hd.reach_of_leaders (hd.exists_cross_of_loops hl) g.1 g.2
        have hent : IsEntering w o ((Sliced.next w)^[n] g.1) :=
          ⟨g.2.1.iterate_next hd.sliced n, (hd.along_iterate g.2.1 n).trans g.2.2⟩
        obtain ⟨v, hv⟩ := C.exists_visitEnd_eq hd hent hn
        exact ⟨v, sameCycle_of_iterate hd hv.symm⟩
      obtain ⟨v, hv⟩ := hvisit g
      obtain ⟨v', hv'⟩ := hvisit h
      have hc : Fintype.card (toPD w).Component = 1 := by rw [(toPD w).card_component, h1]
      have := Fintype.card_le_one_iff_subsingleton.1 hc.le
      exact hv.trans (((hcycle v v').2 (Subsingleton.elim _ _)).trans hv'.symm)
  · intro hall
    have hw := hd.sliced
    have hlead : ∀ (g : Entering w o) {l}, IsEnd w l →
        FoamCat.Leads w l (FoamCat.dirEnd false g.1) ∨
          FoamCat.Leads w l (FoamCat.dirEnd true g.1) := by
      intro g l hl
      obtain ⟨h, rfl | hh⟩ := exists_entering_eq hd hl
      · exact .inl (exists_iterate_of_sameCycle hd (hall h g))
      · have h1 : FoamCat.Leads w g.1 h.1 := exists_iterate_of_sameCycle hd (hall g h)
        rw [hh] at h1
        exact .inr (.trans ⟨1, rfl⟩ (h1.cross hw g.2.1))
    obtain ⟨g⟩ := nonempty_entering hd
    by_cases hr : StateSum.Reaches w g.1
    · have hl0 : (toPD w).loops = 0 := by
        rw [loops_toPD hd]
        by_contra hne
        have hmem := List.getElem_mem (Nat.pos_of_ne_zero hne)
        obtain ⟨h1, -, h2⟩ := FoamCat.mem_freeLeaders hw hmem
        refine h2 ?_
        rcases hlead g h1 with h | h
        · exact h.meets hr
        · refine h.meets (FoamCat.reaches_of_cross hw (g.2.1.cross hw) ?_)
          rwa [FoamCat.dirEnd, if_pos rfl, g.2.1.cross_cross hw]
      obtain ⟨n, hn⟩ := hr
      obtain ⟨v, -⟩ := C.exists_visitEnd_eq hd
        ⟨g.2.1.iterate_next hw n, (hd.along_iterate g.2.1 n).trans g.2.2⟩ hn
      rw [← PD.card_component, Fintype.card_eq_one_iff]
      refine ⟨(toPD w).componentOf (arrival O v), fun y => ?_⟩
      rcases (toPD w).exists_eq_componentOf_or_loopComponent y with ⟨d, rfl⟩ | ⟨k, -⟩
      · obtain ⟨v', hv'⟩ := hdart d
        rw [← hv', ← hcycle]
        exact hall _ _
      · exact absurd k.isLt (by omega)
    · obtain ⟨i, e, hi⟩ := FoamCat.exists_freeLeader hw g.2.1 hr
      refine (toPD w).numComponents_eq_one_iff.2 (.inl ⟨?_, ?_⟩)
      · by_contra hne
        obtain ⟨v, -⟩ := hdart (⟨0, Nat.pos_of_ne_zero hne⟩, 0)
        obtain ⟨n, hn⟩ := exists_iterate_of_sameCycle hd (hall g (C.visitPt hd v))
        exact hr ⟨n, hn ▸ (C.isEntering_visitEnd hd v).2⟩
      · rw [loops_toPD hd, ← Fintype.card_fin (FoamCat.freeLeaders w).length,
          Fintype.card_eq_one_iff]
        refine ⟨i, fun j => ?_⟩
        rcases hlead g (FoamCat.mem_freeLeaders hw (List.getElem_mem j.2)).1 with h | h
        · exact (FoamCat.freeLeader_unique hw g.2.1 h hi).1
        · exact (FoamCat.freeLeader_unique hw g.2.1 h hi).1

/-- A row diagram whose strands are one closed curve has one leader. -/
lemma length_leaders_eq_one (hd : IsRowDiagram w o)
    (hall : ∀ g h : Entering w o, (stepPerm hd ∅).SameCycle g h) : (leaders w).length = 1 := by
  have hw := hd.sliced
  have hlead : ∀ {a b}, IsEnd w a → IsEnd w b →
      FoamCat.Leads w a b ∨ FoamCat.Leads w a (Sliced.exit w b) := by
    intro a b ha hb
    obtain ⟨h, hh⟩ := exists_entering_eq hd ha
    obtain ⟨k, hk⟩ := exists_entering_eq hd hb
    have h1 : FoamCat.Leads w h.1 k.1 := exists_iterate_of_sameCycle hd (hall h k)
    rcases hh with rfl | hh
    · rcases hk with rfl | hk
      · exact .inl h1
      · exact .inr (hk ▸ h1)
    · rw [hh] at h1
      have h2 : FoamCat.Leads w a (Sliced.cross k.1) :=
        .trans ⟨1, rfl⟩ ((h1.cross hw ha.exit).symm hw (k.2.1.cross hw))
      rcases hk with hk | hk <;> rw [hk] at h2
      · exact .inr (h2.trans ((FoamCat.leads_exit_cross hw hb).symm hw hb.exit))
      · exact .inl (h2.trans (FoamCat.Leads.symm hw hb ⟨1, rfl⟩))
  obtain ⟨h1, -, h2, -⟩ :=
    FoamCat.leadersAux_spec (w := w) ((allEnds w).filter (isMaxEnd w)) [] List.Pairwise.nil
  rw [List.nil_append] at h2
  obtain ⟨g⟩ := nonempty_entering hd
  obtain ⟨l, hl, -⟩ := hd.exists_leader g.1 g.2
  change (leaders w).Pairwise _ at h1
  change leaders w ⊆ _ at h2
  match hlist : leaders w with
  | [] => simp [hlist] at hl
  | [_] => rfl
  | a :: b :: _ =>
    rw [hlist] at h1 h2
    obtain ⟨hb, hmax⟩ := List.mem_filter.1 (h2 (.tail _ (.head _)))
    have ha := StateSum.isEnd_of_mem_leaders (w := w) (g := a) (by simp [hlist])
    have hb := StateSum.isEnd_of_mem_leaders (w := w) (g := b) (by simp [hlist])
    have h3 := List.rel_of_pairwise_cons h1 (.head _)
    simp only [onOrbit, Bool.or_eq_false_iff, decide_eq_false_iff_not,
      ← FoamCat.exit_of_isMaxEnd hb hmax, FoamCat.mem_orbit_iff_leads hw ha] at h3
    exact absurd (hlead ha hb) (by tauto)

end Rows

/-! ### Words of slabs -/

section Slabs

variable {w : List (List Elementary)} {o : List (List Bool)}

/-- The ends of the rows are points of a closed word of slabs. -/
lemma isPoint_slabsOf (hd : IsRowDiagram w o) (hp : IsPath [] (slabsOf w o) [])
    {e : ℕ × Bool × ℕ} (he : IsEnd w e) :
    IsPoint (slabsOf w o) (w.length - levelOf e) e.2.2 := by
  wlog hside : e.2.1 = false generalizing e
  · obtain ⟨h1, h2⟩ := StateSum.levelOf_cross (he.isOuter hd.sliced)
    rw [← h1, ← h2]
    exact this (he.cross hd.sliced) (by simp [Sliced.cross, hside])
  obtain ⟨j, side, a⟩ := e
  obtain rfl : side = false := hside
  have hj : j < w.length := lt_length_of_lt_simpleEnds he
  obtain ⟨hlen, hget⟩ := exists_getElem?_slabsOf hd.one_turn hd.oriented
  obtain ⟨x, hx, hxget⟩ := hget j hj
  have hrow := StateSum.IsOrientation.orientedRow_layer hd.oriented hj
  obtain ⟨y, hy, hsrc, -⟩ := exists_rowSlab (hd.one_turn _ (by
    rw [layer, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact List.getElem_mem _)) hrow
  obtain rfl : x = y := by rw [hx] at hy; simpa using hy
  obtain ⟨hk, hxk⟩ := List.getElem?_eq_some_iff.1 hxget
  rw [← List.take_append_drop (w.length - 1 - j) (slabsOf w o), isPath_append_iff,
    List.drop_eq_getElem_cons hk, hxk] at hp
  obtain ⟨l, h1, h2, -⟩ := hp
  rw [show w.length - levelOf (j, false, a) = w.length - 1 - j by simp [levelOf]; omega]
  refine ⟨l, hk.le, h1, ?_⟩
  rw [h2, hsrc, List.length_map, (length_of_orientedRow hrow).2]
  exact he

/-- **The word of slabs of a row diagram is linked exactly when its code is a knot diagram.** -/
theorem isLinked_slabsOf_iff (hd : IsRowDiagram w o) (hp : IsPath [] (slabsOf w o) []) :
    IsLinked (slabsOf w o) ↔ (toPD w).IsKnotDiagram := by
  rw [isKnotDiagram_toPD_iff hd]
  refine ⟨fun hl g h => ?_, fun hall => MarkedSlicedDiagram.isLinked_slabWord
    ⟨w, o, ⟨hd.sliced, hd.one_turn⟩, hd.oriented, length_leaders_eq_one hd hall⟩⟩
  obtain ⟨hlen, hget⟩ := exists_getElem?_slabsOf hd.one_turn hd.oriented
  set L := w.length with hL
  have hlev : ∀ e, IsEnd w e → levelOf e ≤ L := by
    rintro ⟨j, side, a⟩ he
    have := lt_length_of_lt_simpleEnds he
    cases side <;> simp [levelOf] <;> omega
  have huniq : ∀ h k : Entering w o, levelOf h.1 = levelOf k.1 → h.1.2.2 = k.1.2.2 → h = k := by
    rintro ⟨⟨j, side, a⟩, he, ha⟩ ⟨⟨j', side', a'⟩, he', ha'⟩ h1 h2
    obtain rfl : a = a' := h2
    cases side <;> cases side'
    · obtain rfl : j = j' := by simpa [levelOf] using h1
      rfl
    · obtain rfl : j + 1 = j' := h1
      exact absurd (ha.trans ha'.symm) (by simp [along])
    · obtain rfl : j = j' + 1 := h1
      exact absurd (ha.trans ha'.symm) (by simp [along])
    · obtain rfl : j = j' := h1
      rfl
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → ℕ → Prop, ∀ h : Entering w o,
      Z (L - levelOf h.1) h.1.2.2 ↔ (stepPerm hd ∅).SameCycle g h := by
    refine ⟨fun k i => ∃ h : Entering w o, (stepPerm hd ∅).SameCycle g h ∧
      levelOf h.1 = L - k ∧ h.1.2.2 = i, fun h => ⟨?_, fun hh => ⟨h, hh, ?_, rfl⟩⟩⟩
    · rintro ⟨k, hk, h1, h2⟩
      have := hlev _ h.2.1
      rwa [huniq h k (by omega) h2.symm]
    · have := hlev _ h.2.1
      omega
  have hexit : ∀ e, IsEnd w e →
      (Z (L - levelOf e) e.2.2 ↔ Z (L - levelOf (exit w e)) (exit w e).2.2) := by
    have key : ∀ k : Entering w o,
        (Z (L - levelOf k.1) k.1.2.2 ↔ Z (L - levelOf (exit w k.1)) (exit w k.1).2.2) := by
      intro k
      have hnext : (stepPerm hd ∅ k).1 = Sliced.cross (exit w k.1) := by
        rw [StateSum.stepPerm_val, StateSum.stepEnd, StateSum.flipEnd_of_not _ (by simp)]
        rfl
      obtain ⟨h1, h2⟩ := StateSum.levelOf_cross (k.2.1.exit.isOuter hd.sliced)
      rw [← h1, ← h2, ← hnext, hZ, hZ, Equiv.Perm.sameCycle_apply_right]
    intro e he
    obtain ⟨k, rfl | hk⟩ := exists_entering_eq hd he
    · exact key k
    · have := key k
      rwa [hk, he.exit_exit, iff_comm] at this
  have hres : ∀ k s, (slabsOf w o)[k]? = some s → RespectsSlab Z k s := by
    intro k s hs
    have hk : k < L := hlen ▸ (List.getElem?_eq_some_iff.1 hs).1
    obtain ⟨j, hj, rfl⟩ : ∃ j < L, k = L - 1 - j := ⟨L - 1 - k, by omega, by omega⟩
    obtain ⟨x, hx, hxget⟩ := hget j hj
    obtain rfl : s = x := by rw [hs] at hxget; simpa using hxget
    obtain ⟨q, hs⟩ := hd.shape hj
    have hrow := StateSum.IsOrientation.orientedRow_layer hd.oriented hj
    obtain ⟨hl, hr, hg⟩ := rowSlab_shape hs
      (by rw [(length_of_orientedRow hrow).2, hs.bottom_eq, hs.bottom]) hx
    have hlevel : ∀ (b : Bool) (c : ℕ), L - levelOf (j, b, c) =
        if b then L - 1 - j + 1 else L - 1 - j := by
      intro b c
      cases b
      · exact (by omega : L - (j + 1) = L - 1 - j)
      · exact (by omega : L - j = L - 1 - j + 1)
    have hE : ∀ {side a side' a'}, a < simpleEnds (layer w j) side →
        exit w (j, side, a) = (j, side', a') →
        (Z (if side then L - 1 - j + 1 else L - 1 - j) a ↔
          Z (if side' then L - 1 - j + 1 else L - 1 - j) a') := by
      intro side a side' a' ha he
      have := hexit (j, side, a) ha
      rwa [he, hlevel, hlevel] at this
    have hbot := hs.bottom_eq.trans hs.bottom
    have htop := hs.top
    have hturn := fun side a ha => hE (side := side) (by
      cases side <;> omega) (hs.exit_turn (side := side) (a := a) ha)
    refine ⟨fun i hi => hE (side := false) (side' := true) (by omega)
      (hs.exit_side.1 i (by omega)).2, fun i hi => ?_, ?_⟩
    · have := hE (by omega) (hs.exit_side.2 i (by omega)).2
      rcases hg with ⟨a, ha, he | he⟩ | ⟨a, ha, he⟩ | ⟨a, ha, he⟩ <;>
        simpa [hl, ha, he, Gen.dom, Gen.cod, Elementary.ends] using this
    · rw [← hl] at hturn
      rcases hg with ⟨g, hgen, he | he⟩ | ⟨g, hgen, he⟩ | ⟨g, hgen, he⟩ <;> rw [he] at hturn <;>
        simp only [hgen]
      · exact ⟨hturn false 0 (by decide), hturn false 1 (by decide)⟩
      · exact ⟨hturn false 0 (by decide), hturn false 1 (by decide)⟩
      · exact hturn false 0 (by decide)
      · exact hturn true 0 (by decide)
  rw [← hZ, ← hl Z hres _ _ _ _ (isPoint_slabsOf hd hp g.2.1)
    (isPoint_slabsOf hd hp h.2.1), hZ]

end Slabs

/-- The row of a slab has one piece other than a vertical strand. -/
lemma countP_slabRow (s : Slab RibbonCat.sig) :
    (slabRow s).countP (fun e => e ≠ Elementary.id) = 1 := by
  obtain ⟨L, ⟨p, a, b⟩ | a | a, R⟩ := s
  · cases p <;> simp [slabRow, piece, List.countP_replicate]
  · simp [slabRow, piece, List.countP_replicate]
  · simp [slabRow, piece, List.countP_replicate]

/-- The slab of the row of a slab. -/
lemma rowSlabs_slabRow (s : Slab RibbonCat.sig) :
    rowSlabs (slabRow s) (s.tgt.map not) (s.src.map not) = [s] := by
  have hnot : ∀ l : List Bool, l.map (not ∘ not) = l := fun l => by simp [Function.comp_def]
  obtain ⟨L, g, R⟩ := s
  induction L with
  | nil =>
    rcases g with ⟨p, a, b⟩ | a | a
    · cases p <;> simp [rowSlabs, pieceKind, pieceIndex, List.findIdx_cons, slabRow, slabGen, piece,
        Slab.src, Gen.dom, Elementary.ends, hnot]
    · simp [rowSlabs, pieceKind, pieceIndex, List.findIdx_cons, slabRow, slabGen, piece, Slab.src,
        Slab.tgt, Gen.dom, Gen.cod, Elementary.ends, hnot]
    · simp [rowSlabs, pieceKind, pieceIndex, List.findIdx_cons, slabRow, slabGen, piece, Slab.src,
        Gen.dom, Elementary.ends, hnot]
  | cons x L ih =>
    have h := rowSlabs_id_cons (slabRow ⟨L, g, R⟩) (!x) (!x) ((L ++ (g.cod ++ R)).map not)
      ((L ++ (g.dom ++ R)).map not)
    simp only [Slab.src, Slab.tgt] at ih
    rw [ih] at h
    simpa [slabRow, List.replicate_succ, Slab.src, Slab.tgt, Slab.addLeft] using h

/-- The rows of a word of slabs, with the directions on its lines, give back its slabs. -/
lemma exists_lines {W : List (Slab RibbonCat.sig)} {v : List Bool} :
    ∀ {u : List Bool}, IsPath v W u → ∃ o,
      IsSliced (W.map slabRow).reverse v.length u.length ∧
      IsOrientation (W.map slabRow).reverse (u.map not :: o) ∧
      slabsOf (W.map slabRow).reverse (u.map not :: o) = W := by
  induction W using List.reverseRecOn with
  | nil => exact fun h => ⟨[], congrArg List.length h, trivial, rfl⟩
  | append_singleton W s ih =>
    intro u h
    obtain ⟨b, hW, hs⟩ := isPath_append_iff.1 h
    obtain ⟨rfl, rfl⟩ : b = s.src ∧ s.tgt = u := by simpa [IsPath] using hs
    obtain ⟨o, h1, h2, h3⟩ := ih hW
    have hr := FiniteTypeFoundations.orientedRow_slabRow (s := s) (t := s.tgt.map not)
      (b := s.src.map not) (by simpa [Function.comp_def] using hs)
    have hlen := length_of_orientedRow hr
    simp only [List.length_map] at hlen
    rw [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
    exact ⟨s.src.map not :: o, ⟨hlen.1.symm, hlen.2 ▸ h1⟩, ⟨hr, h2⟩, by
      rw [slabsOf, h3, rowSlabs_slabRow]⟩

/-- The rows of a closed word are an oriented row diagram with its slabs. -/
lemma exists_isRowDiagram {W : List (Slab RibbonCat.sig)} (h : IsPath [] W []) (hW : W ≠ []) :
    ∃ o, IsRowDiagram (W.map slabRow).reverse o ∧ slabsOf (W.map slabRow).reverse o = W := by
  obtain ⟨o, h1, h2, h3⟩ := exists_lines h
  refine ⟨_, ⟨h1, ?_, h2, by simpa using hW⟩, h3⟩
  simp only [List.mem_reverse, List.mem_map, forall_exists_index, and_imp]
  rintro _ s - rfl
  exact countP_slabRow s

/-- **A closed word of slabs is linked exactly when its rows are a knot diagram.** -/
theorem isLinked_iff_isKnotDiagram {W : List (Slab RibbonCat.sig)} (h : IsPath [] W [])
    (hW : W ≠ []) : IsLinked W ↔ (toPD (W.map slabRow).reverse).IsKnotDiagram := by
  obtain ⟨o, hd, ho⟩ := exists_isRowDiagram h hW
  rw [← isLinked_slabsOf_iff hd (by rwa [ho]), ho]

/-- The empty word has no points, so it is linked, but it has no component. -/
theorem isLinked_nil : IsLinked [] ∧ ¬ (toPD []).IsKnotDiagram := by
  refine ⟨fun Z _ k i _ _ ⟨l, hk, hl, hi⟩ => ?_, by rw [toPD_eq]; decide⟩
  obtain rfl : k = 0 := by simpa using hk
  obtain rfl : [] = l := hl
  simp at hi

end Published3.Links.BorderedKnot
