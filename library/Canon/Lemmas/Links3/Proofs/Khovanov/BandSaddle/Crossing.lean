import Canon.Lemmas.Diagram.InsertCrossing
import Canon.Lemmas.Links3.Proofs.Khovanov.BandSaddle.Chains

/-!
# A crossing in place of a band

A saddle of a planar diagram along a band is the passage between the two smoothings of a crossing
which is put in place of the band. This file constructs the official code with that crossing for
every kind of band: a band between two edges pinches them, a band that ends on one edge only is a
curl, and the others are a figure eight.

## Main definitions and results

* `Published3.Links.crossingCode`: a code with one more crossing.
* `Published3.Links.exists_isBandCrossing`: every band of a planar diagram is a crossing.
* `Published3.Links.saddleChains_agreement`: the chain map of a saddle is the official one.
-/

open Diagram Diagram.PD KhovanovB Canon.LinkHomology

namespace Published3.Links

/-- A code with one more crossing, the last, than the code `U` of the proofs: its edges are `E`, it
has `L` circles without crossings, and `ov` tells whether the over strand of the new crossing is on
the odd slots. -/
def crossingCode (U : Canon.UnorientedDiagram)
    (E : Fin (U.numCrossings + 1) × ZMod 4 → Fin (U.numCrossings + 1) × ZMod 4)
    (hne : ∀ d, E d ≠ d) (hE : IsPlanarPairing E) (ov : Bool) (L : ℕ) : PD where
  numCrossings := U.numCrossings + 1
  edge := E
  edge_edge := hE.1
  edge_ne := hne
  isOver := overOfOdd fun c => decide (c ≠ Fin.last U.numCrossings) || ov
  isOver_rot := overOfOdd_rot _
  loops := L
  planar := ⟨hE⟩

section Code

variable {U : Canon.UnorientedDiagram}
  {E : Fin (U.numCrossings + 1) × ZMod 4 → Fin (U.numCrossings + 1) × ZMod 4}
  {hne : ∀ d, E d ≠ d} {hE : IsPlanarPairing E} {ov : Bool} {L : ℕ}

/-- The arcs of the two smoothings of the new crossing, on the places `0` to `3` around it. -/
def smoothArc (b : Bool) (i : ZMod 4) : ZMod 4 := if b = true then 3 - i else 1 - i

/-- The smoothing of the new crossing that `ov` names joins `0` to `3` and `1` to `2`, the other one
joins `0` to `1` and `2` to `3`. -/
theorem smooth_crossingCode_last (s : (crossingCode U E hne hE ov L).State) (i : ZMod 4) :
    (crossingCode U E hne hE ov L).smooth s (Fin.last U.numCrossings, i) =
      (Fin.last U.numCrossings, smoothArc (s (Fin.last U.numCrossings) == ov) i) := by
  have key : ∀ (b ov : Bool) (i : ZMod 4), (if (decide (i = 1 ∨ i = 3) == ov) = b then i + 1
      else i - 1) = smoothArc (b == ov) i := by decide
  have h : (crossingCode U E hne hE ov L).isOver (Fin.last U.numCrossings, i) =
      (decide (i = 1 ∨ i = 3) == ov) := by
    simp [crossingCode, overOfOdd]
  rw [← key]
  unfold smooth
  rw [h]
  exact (apply_ite (Prod.mk (Fin.last U.numCrossings)) _ _ _).symm

/-- An edge away from the new crossing is an edge of both smoothings. -/
theorem resolveEdge_liftDart {b : Bool} {d d' : Fin U.numCrossings × ZMod 4}
    (h : E (liftDart d) = liftDart d') :
    (crossingCode U E hne hE ov L).resolveEdge (Fin.last U.numCrossings) b (liftDart d) =
      liftDart d' :=
  (if_neg (liftDart_fst_ne_last d)).trans
    ((if_pos (h ▸ liftDart_fst_ne_last d' : (E (liftDart d)).1 ≠ _)).trans h)

/-- An edge that leads to the new crossing is continued along the smoothing. -/
theorem resolveEdge_liftDart_of_last {b : Bool} {d d' : Fin U.numCrossings × ZMod 4} {i : ZMod 4}
    (h : E (liftDart d) = (Fin.last U.numCrossings, i))
    (h' : E (Fin.last U.numCrossings, smoothArc (b == ov) i) = liftDart d') :
    (crossingCode U E hne hE ov L).resolveEdge (Fin.last U.numCrossings) b (liftDart d) =
      liftDart d' := by
  have hs : E ((crossingCode U E hne hE ov L).smooth (fun _ => b) (E (liftDart d))) =
      liftDart d' := by
    rw [h]
    exact (congrArg E (smooth_crossingCode_last (fun _ => b) i)).trans h'
  refine (if_neg (liftDart_fst_ne_last d)).trans ((if_neg (not_not.2 ?_)).trans
    ((if_pos ?_).trans hs))
  · exact congrArg Prod.fst h
  · exact (congrArg Prod.fst hs).trans_ne (liftDart_fst_ne_last d')

/-- An edge that leads to the new crossing, and from there back to it, is continued twice. -/
theorem resolveEdge_liftDart_of_last_last {b : Bool} {d d' : Fin U.numCrossings × ZMod 4}
    {i j : ZMod 4} (h : E (liftDart d) = (Fin.last U.numCrossings, i))
    (h' : E (Fin.last U.numCrossings, smoothArc (b == ov) i) = (Fin.last U.numCrossings, j))
    (h'' : E (Fin.last U.numCrossings, smoothArc (b == ov) j) = liftDart d') :
    (crossingCode U E hne hE ov L).resolveEdge (Fin.last U.numCrossings) b (liftDart d) =
      liftDart d' := by
  have hs : E ((crossingCode U E hne hE ov L).smooth (fun _ => b) (E (liftDart d))) =
      (Fin.last U.numCrossings, j) := by
    rw [h]
    exact (congrArg E (smooth_crossingCode_last (fun _ => b) i)).trans h'
  refine (if_neg (liftDart_fst_ne_last d)).trans ((if_neg (not_not.2 ?_)).trans
    ((if_neg (not_not.2 ?_)).trans ?_))
  · exact congrArg Prod.fst h
  · exact congrArg Prod.fst hs
  · exact (congrArg (fun z => E ((crossingCode U E hne hE ov L).smooth (fun _ => b) z)) hs).trans
      ((congrArg E (smooth_crossingCode_last (fun _ => b) j)).trans h'')

/-- The darts of a smoothing of the new crossing come from the darts of `U`. -/
theorem resolveDart_last (b : Bool) (d : Fin U.numCrossings × ZMod 4) :
    (crossingCode U E hne hE ov L).resolveDart (Fin.last U.numCrossings) b d = liftDart d :=
  Prod.ext (Fin.ext ((skip_val _ _).trans (if_pos d.1.2))) rfl

/-- The circle through an end of the new crossing, read in a smoothing of this crossing. -/
theorem throughEquiv_last {b : Bool} {V : Canon.UnorientedDiagram}
    (ρ : CodeReading ((crossingCode U E hne hE ov L).resolve (Fin.last U.numCrossings) b) V)
    {s : (crossingCode U E hne hE ov L).State} (hs : s (Fin.last U.numCrossings) = b)
    {i : ZMod 4} {d : Fin U.numCrossings × ZMod 4}
    (h : E (Fin.last U.numCrossings, i) = liftDart d) :
    ρ.throughEquiv hs ((crossingCode U E hne hE ov L).dartCircle s (Fin.last U.numCrossings, i)) =
      V.circleThrough _ (ρ.slot d) := by
  rw [← ρ.throughEquiv_resolveDart hs d, resolveDart_last, ← h]
  exact congrArg _ ((crossingCode U E hne hE ov L).dartCircle_edge s _).symm

/-- The arcs of a smoothing of the new crossing join darts of one circle. -/
theorem dartCircle_last {s : (crossingCode U E hne hE ov L).State} {b : Bool}
    (hs : s (Fin.last U.numCrossings) = b) (i : ZMod 4) :
    (crossingCode U E hne hE ov L).dartCircle s
        (Fin.last U.numCrossings, smoothArc (b == ov) i) =
      (crossingCode U E hne hE ov L).dartCircle s (Fin.last U.numCrossings, i) := by
  subst hs
  exact (congrArg _ (smooth_crossingCode_last s i).symm).trans
    ((crossingCode U E hne hE ov L).dartCircle_smooth s _)

/-- A circle that closes up at the new crossing passes through its end `2`, unless it is the first
of two such circles. -/
theorem throughEquiv_last_two {b : Bool} {V : Canon.UnorientedDiagram}
    (ρ : CodeReading ((crossingCode U E hne hE ov L).resolve (Fin.last U.numCrossings) b) V)
    {s : (crossingCode U E hne hE ov L).State} (hs : s (Fin.last U.numCrossings) = b)
    {l : Fin ((crossingCode U E hne hE ov L).resolve (Fin.last U.numCrossings) b).loops}
    (hl : ¬ l.1 < L) (h : ¬ (l.1 = L ∧ E (Fin.last U.numCrossings, 0) =
      (Fin.last U.numCrossings, smoothArc (b == ov) 0))) :
    ρ.throughEquiv hs ((crossingCode U E hne hE ov L).dartCircle s (Fin.last U.numCrossings, 2)) =
      .inr (ρ.loop l) := by
  refine (congrArg (ρ.throughEquiv hs) (if_neg ?_).symm).trans (ρ.throughEquiv_closed hs l hl)
  rw [smooth_crossingCode_last]
  exact h

/-- The first of two circles that close up at the new crossing passes through its end `0`. -/
theorem throughEquiv_last_zero {b : Bool} {V : Canon.UnorientedDiagram}
    (ρ : CodeReading ((crossingCode U E hne hE ov L).resolve (Fin.last U.numCrossings) b) V)
    {s : (crossingCode U E hne hE ov L).State} (hs : s (Fin.last U.numCrossings) = b)
    {l : Fin ((crossingCode U E hne hE ov L).resolve (Fin.last U.numCrossings) b).loops}
    (hl : l.1 = L) (h : E (Fin.last U.numCrossings, 0) =
      (Fin.last U.numCrossings, smoothArc (b == ov) 0)) :
    ρ.throughEquiv hs ((crossingCode U E hne hE ov L).dartCircle s (Fin.last U.numCrossings, 0)) =
      .inr (ρ.loop l) := by
  refine (congrArg (ρ.throughEquiv hs) (if_pos ⟨hl, ?_⟩).symm).trans
    (ρ.throughEquiv_closed hs l hl.not_lt)
  rw [smooth_crossingCode_last]
  exact h

/-- A smoothing of the new crossing is read as the code `V` when the crossings of `U` and the
circles without crossings are identified with those of `V` and the edges of the smoothing are the
edges of `V`. -/
theorem exists_reading {b : Bool} {V : Canon.UnorientedDiagram} {N : ℕ}
    (crossing : Fin U.numCrossings ≃ Fin V.numCrossings) (loop : Fin N ≃ Fin V.numFreeCircles)
    (hN : L + (crossingCode U E hne hE ov L).resolveLoops (Fin.last U.numCrossings) b = N)
    {f : Fin U.numCrossings × ZMod 4 → Fin U.numCrossings × ZMod 4}
    (hf : ∀ d, (crossingCode U E hne hE ov L).resolveEdge (Fin.last U.numCrossings) b
      (liftDart d) = liftDart (f d))
    (hV : ∀ d : Fin U.numCrossings × ZMod 4,
      V.edge (crossing d.1, d.2) = (crossing (f d).1, (f d).2)) :
    ∃ ρ : CodeReading ((crossingCode U E hne hE ov L).resolve (Fin.last U.numCrossings) b) V,
      (∀ k : Fin U.numCrossings, ρ.crossing k = crossing k) ∧
      (∀ l : Fin N, ρ.loop (Fin.cast hN.symm l) = loop l) ∧
      ∀ (s : (crossingCode U E hne hE ov L).State) (hs : s (Fin.last U.numCrossings) = b)
        (i : ZMod 4) (d : Fin U.numCrossings × ZMod 4),
        E (Fin.last U.numCrossings, i) = liftDart d →
        ρ.throughEquiv hs
            ((crossingCode U E hne hE ov L).dartCircle s (Fin.last U.numCrossings, i)) =
          V.circleThrough _ (crossing d.1, d.2) := by
  refine ⟨⟨crossing, (finCongr hN).trans loop, fun d => ?_, fun d => ?_⟩, fun _ => rfl,
    fun l => rfl, fun s hs i d h => throughEquiv_last _ hs h⟩
  · have h : ((crossingCode U E hne hE ov L).resolve (Fin.last U.numCrossings) b).edge d = f d :=
      liftDart_injective <| (resolveDart_last b _).symm.trans <|
        (resolveDart_edge _ _ b d).trans <|
          (congrArg (resolveEdge _ _ b) (resolveDart_last b d)).trans (hf d)
    exact (hV d).trans
      (congrArg (fun z : Fin U.numCrossings × ZMod 4 => (crossing z.1, z.2)) h).symm
  · have h : skip (Fin.last U.numCrossings) d.1 ≠ Fin.last U.numCrossings := skip_ne _ _
    have h' : overOfOdd (fun c => decide (c ≠ Fin.last U.numCrossings) || ov)
        (skip (Fin.last U.numCrossings) d.1, d.2) = decide (d.2 = 1 ∨ d.2 = 3) := by
      simp [overOfOdd, h]
    exact h'

/-- No circle closes up at a new crossing whose four ends lead away from it. -/
theorem resolveLoops_eq_zero {w : ZMod 4 → Fin U.numCrossings × ZMod 4}
    (hw : ∀ i, E (Fin.last U.numCrossings, i) = liftDart (w i)) (b : Bool) :
    (crossingCode U E hne hE ov L).resolveLoops (Fin.last U.numCrossings) b = 0 := by
  have h : ∀ i j, E (Fin.last U.numCrossings, i) ≠ (Fin.last U.numCrossings, j) := fun i j hij =>
    liftDart_ne_last _ _ ((hw i).symm.trans hij)
  have h' : (E (Fin.last U.numCrossings, 0)).1 ≠ Fin.last U.numCrossings := fun h' =>
    liftDart_fst_ne_last _ ((congrArg Prod.fst (hw 0)).symm.trans h')
  unfold resolveLoops
  rw [smooth_crossingCode_last, smooth_crossingCode_last]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (if_neg (h _ _)) (if_neg (h _ _)))
    (if_neg fun H => h' H.1)

end Code

/-! ### A band between two edges -/

section Edges

variable (U : Canon.UnorientedDiagram) {p q : Fin U.numCrossings × ZMod 4}

/-- The edges with a crossing between the edge leaving `p` and the edge leaving `q`. -/
theorem insEdge_edges (hpq : p ≠ q) (hpq' : p ≠ U.dartEdge q) :
    (insEdge U.dartEdge p (U.dartEdge q) (Fin.last _, 0) = liftDart p ∧
      insEdge U.dartEdge p (U.dartEdge q) (Fin.last _, 1) = liftDart (U.dartEdge q) ∧
      insEdge U.dartEdge p (U.dartEdge q) (Fin.last _, 2) = liftDart q ∧
      insEdge U.dartEdge p (U.dartEdge q) (Fin.last _, 3) = liftDart (U.dartEdge p)) ∧
    ∀ d, d ≠ p → d ≠ q → d ≠ U.dartEdge p → d ≠ U.dartEdge q →
      insEdge U.dartEdge p (U.dartEdge q) (liftDart d) = liftDart (U.dartEdge d) := by
  have he := U.dartEdge_dartEdge
  have hne : ∀ d, U.dartEdge d ≠ d := U.edge_ne
  obtain ⟨v0, v1, -, -, v3, v2, vd⟩ := insEdge_values he hne hpq'
  refine ⟨⟨v0, v1, ?_, ?_⟩, fun d h1 h2 h3 h4 => ?_⟩
  · rw [v2, he, if_neg hpq.symm]
  · rw [v3, if_neg fun h => hpq (by rw [← he p, h, he])]
  · rw [vd d h1 h4, if_neg fun h => h3 (by rw [← h, he]),
      if_neg fun h => h2 (by rw [← he d, h, he])]

variable {U}

/-- Turns are injective. -/
theorem turn_injective : Function.Injective U.turn := fun a b hab => by
  simpa [Canon.UnorientedDiagram.turn, Prod.ext_iff] using hab

/-- A function that is constant around the faces agrees at the slots of one face. -/
theorem eq_of_mem_face {g : Fin U.numCrossings × ZMod 4 → ℚ}
    (hg : ∀ d, g ((U.dartEdge d).1, (U.dartEdge d).2 + 1) = g d) {x u : Fin U.numCrossings × Fin 4}
    (h : u ∈ Canon.closureUnder (fun y => U.turn (U.edge y)) id x) : g u = g x := by
  have h' := (Canon.mem_closureUnder_iff (turn_injective.comp U.edge.injective)
    Function.injective_id).1 h
  clear h
  induction h' with
  | rel a b hab =>
    rcases hab with rfl | rfl
    exacts [hg a, rfl]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih'.trans ih

/-- **A band in a face leaves room for a crossing.** If a band can run between the edges leaving `x`
and `u` of a planar diagram, then a crossing can be put between them, in one of two positions. -/
theorem isPlanarPairing_of_canBand {D : Canon.LinkDiagram} (hD : D.IsPlanar)
    {x u : Fin D.numCrossings × Fin 4} (hxu : x ≠ D.edge u) (h : D.CanBand x u) :
    IsPlanarPairing (insEdge D.dartEdge x (D.dartEdge u)) ∨
      IsPlanarPairing (insEdge D.dartEdge (D.dartEdge x) (D.dartEdge (D.dartEdge u))) := by
  have he := D.dartEdge_dartEdge
  have hne : ∀ d, D.dartEdge d ≠ d := D.edge_ne
  have hflow := (ofUnoriented D.toUnorientedDiagram hD).isPlanar.exists_flow_potential
  by_cases hc : u ∈ Canon.closureUnder D.edge D.turn x
  · rcases h hc with h | h
    · refine Or.inl (isPlanarPairing_insEdge he hne hxu fun z hz hz' => ?_)
      obtain ⟨g, h1, h2⟩ := hflow z hz hz'
      exact ⟨g, h1, h2, (eq_of_mem_face h1 h).symm.trans (congrArg g (he u).symm)⟩
    · refine Or.inr (isPlanarPairing_insEdge he hne (fun h' => hxu ?_) fun z hz hz' => ?_)
      · exact (he x).symm.trans (h' ▸ he _)
      · obtain ⟨g, h1, h2⟩ := hflow z hz hz'
        exact ⟨g, h1, h2, (eq_of_mem_face h1 h).symm.trans (congrArg g (he (D.edge u)).symm)⟩
  · -- the two edges are in different pieces: shift the potential on one of them
    classical
    refine Or.inl (isPlanarPairing_insEdge he hne hxu fun z hz hz' => ?_)
    obtain ⟨g, h1, h2⟩ := hflow z hz hz'
    have hmem : ∀ y, y ∈ Canon.closureUnder D.edge D.turn x ↔
        Canon.generatedSetoid D.edge D.turn x y := fun y =>
      Canon.mem_closureUnder_iff D.edge.injective turn_injective
    set T := Canon.generatedSetoid D.edge D.turn
    have hT : ∀ d, T x (D.edge d) ↔ T x d := fun d =>
      have h : T d (D.edge d) := .rel _ _ (Or.inl rfl)
      ⟨fun h' => T.trans h' (T.symm h), fun h' => T.trans h' h⟩
    have hT' : ∀ d, T x (D.turn d) ↔ T x d := fun d =>
      have h : T d (D.turn d) := .rel _ _ (Or.inr rfl)
      ⟨fun h' => T.trans h' (T.symm h), fun h' => T.trans h' h⟩
    refine ⟨fun d => g d + if T x d then g u - g x else 0, fun d => ?_, fun d => ?_, ?_⟩
    · exact congrArg₂ (· + ·) (h1 d) (if_congr ((hT' _).trans (hT d)) rfl rfl)
    · have h3 : (if T x (D.edge d) then g u - g x else 0) = if T x d then g u - g x else 0 :=
        if_congr (hT d) rfl rfl
      have h4 : (z d : ℚ) = g d - g (D.edge d) := h2 d
      show (z d : ℚ) = _ - (g (D.edge d) + if T x (D.edge d) then g u - g x else 0)
      rw [h3, h4]
      ring
    · have h5 : ¬ T x u := fun h => hc ((hmem u).2 h)
      have h6 : T x x := T.refl x
      show (g x + if T x x then g u - g x else 0) =
        g (D.edge (D.edge u)) + if T x (D.edge (D.edge u)) then g u - g x else 0
      rw [D.edge_edge, if_neg h5, if_pos h6]
      ring

/-- The edges of the smoothings of a crossing between two edges. -/
theorem resolveEdge_edges {D : Canon.LinkDiagram} {p q : Fin D.numCrossings × ZMod 4}
    (hpq : p ≠ q) (hpq' : p ≠ D.dartEdge q) {hne hE} {L : ℕ} (b : Bool)
    {f : Fin D.numCrossings × ZMod 4 → Fin D.numCrossings × ZMod 4}
    (hp : f p = if b then D.dartEdge q else D.dartEdge p)
    (hq : f q = if b then D.dartEdge p else D.dartEdge q)
    (hp' : f (D.dartEdge p) = if b then q else p) (hq' : f (D.dartEdge q) = if b then p else q)
    (hf : ∀ d, d ≠ p → d ≠ q → d ≠ D.dartEdge p → d ≠ D.dartEdge q → f d = D.dartEdge d)
    (d : Fin D.numCrossings × ZMod 4) :
    (crossingCode D.toUnorientedDiagram (insEdge D.dartEdge p (D.dartEdge q)) hne hE false
      L).resolveEdge (Fin.last _) b (liftDart d) = liftDart (f d) := by
  obtain ⟨⟨h0, h1, h2, h3⟩, h⟩ := insEdge_edges D.toUnorientedDiagram hpq hpq'
  have inv : ∀ {i d}, insEdge D.dartEdge p (D.dartEdge q) (Fin.last _, i) = liftDart d →
      insEdge D.dartEdge p (D.dartEdge q) (liftDart d) = (Fin.last _, i) := fun h => by
    rw [← h, insEdge_insEdge D.dartEdge_dartEdge]
  by_cases e0 : d = p
  · subst e0
    rw [hp]
    cases b
    exacts [resolveEdge_liftDart_of_last (inv h0) h3, resolveEdge_liftDart_of_last (inv h0) h1]
  by_cases e2 : d = q
  · subst e2
    rw [hq]
    cases b
    exacts [resolveEdge_liftDart_of_last (inv h2) h1, resolveEdge_liftDart_of_last (inv h2) h3]
  by_cases e3 : d = D.dartEdge p
  · subst e3
    rw [hp']
    cases b
    exacts [resolveEdge_liftDart_of_last (inv h3) h0, resolveEdge_liftDart_of_last (inv h3) h2]
  by_cases e1 : d = D.dartEdge q
  · subst e1
    rw [hq']
    cases b
    exacts [resolveEdge_liftDart_of_last (inv h1) h2, resolveEdge_liftDart_of_last (inv h1) h0]
  rw [hf d e0 e2 e3 e1]
  exact resolveEdge_liftDart (h d e0 e2 e3 e1)

/-- **A band between two edges** of a planar diagram is a crossing. -/
theorem exists_crossing_betweenEdges {D : Canon.LinkDiagram} (hD : D.IsPlanar)
    {x u : Fin D.numCrossings × Fin 4} (hx : D.isOutgoing x = true) (hu : D.isOutgoing u = true)
    (ne : x ≠ u) (h : D.CanBand x u) :
    ∃ (Q : PD) (c : Q.Crossing) (ρ₀ : CodeReading (Q.resolve c false) D.toUnorientedDiagram)
      (ρ₁ : CodeReading (Q.resolve c true) (D.saddle (.betweenEdges x u hx hu ne h)).1),
      IsBandCrossing (.betweenEdges x u hx hu ne h) c ρ₀ ρ₁ := by
  obtain ⟨s1, s2, s⟩ := Canon.LinkDiagram.edge_saddle_betweenEdges hx hu ne h
  have hout : ∀ {v w}, D.isOutgoing v = true → D.isOutgoing w = true → v ≠ D.edge w :=
    fun {v w} hv hw h => by
      have h' : D.isOutgoing (D.edge w) = !D.isOutgoing w := D.edge_outgoing w
      simp [← h, hv, hw] at h'
  have s3 := (congrArg _ s1).symm.trans
    ((D.saddle (.betweenEdges x u hx hu ne h)).edge_edge x)
  have s4 := (congrArg _ s2).symm.trans
    ((D.saddle (.betweenEdges x u hx hu ne h)).edge_edge u)
  -- the crossing between the edges leaving `p` and `q`
  have key : ∀ p q : Fin D.numCrossings × ZMod 4, p ≠ q → p ≠ D.dartEdge q →
      (p = x ∧ q = u) ∨ (p = D.edge x ∧ q = D.edge u) →
      IsPlanarPairing (insEdge D.dartEdge p (D.dartEdge q)) →
      ∃ (Q : PD) (c : Q.Crossing) (ρ₀ : CodeReading (Q.resolve c false) D.toUnorientedDiagram)
        (ρ₁ : CodeReading (Q.resolve c true) (D.saddle (.betweenEdges x u hx hu ne h)).1),
        IsBandCrossing (.betweenEdges x u hx hu ne h) c ρ₀ ρ₁ := by
    intro p q hpq hpq' hcase hE
    have hne : ∀ d, D.dartEdge d ≠ d := D.edge_ne
    obtain ⟨⟨h0, h1, h2, h3⟩, -⟩ := insEdge_edges D.toUnorientedDiagram hpq hpq'
    have hloops := resolveLoops_eq_zero (U := D.toUnorientedDiagram)
      (E := insEdge D.dartEdge p (D.dartEdge q)) (hne := insEdge_ne hne p _) (hE := hE)
      (ov := false) (L := D.numFreeCircles) (w := ![p, D.dartEdge q, q, D.dartEdge p]) fun i => by
        fin_cases i
        exacts [h0, h1, h2, h3]
    have hf : (D.saddle (.betweenEdges x u hx hu ne h)).edge p = D.dartEdge q ∧
        (D.saddle (.betweenEdges x u hx hu ne h)).edge q = D.dartEdge p ∧
        (D.saddle (.betweenEdges x u hx hu ne h)).edge (D.dartEdge p) = q ∧
        (D.saddle (.betweenEdges x u hx hu ne h)).edge (D.dartEdge q) = p ∧
        ∀ d, d ≠ p → d ≠ q → d ≠ D.dartEdge p → d ≠ D.dartEdge q →
          (D.saddle (.betweenEdges x u hx hu ne h)).edge d = D.dartEdge d := by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨s1, s2, s4, s3, s⟩
      · have e : ∀ y, D.dartEdge (D.edge y) = y := D.edge_edge
        rw [e, e]
        exact ⟨s4, s3, s1, s2, fun d h1 h2 h3 h4 => s d h3 h4 h1 h2⟩
    obtain ⟨ρ₀, c₀, l₀, t₀⟩ := exists_reading (U := D.toUnorientedDiagram) (b := false)
      (V := D.toUnorientedDiagram) (Equiv.refl _) (Equiv.refl _)
      (congrArg (D.numFreeCircles + ·) (hloops false))
      (resolveEdge_edges hpq hpq' false (f := D.dartEdge) rfl rfl (D.edge_edge p) (D.edge_edge q)
        fun _ _ _ _ _ => rfl) fun _ => rfl
    obtain ⟨ρ₁, c₁, l₁, t₁⟩ := exists_reading (U := D.toUnorientedDiagram) (b := true)
      (V := (D.saddle (.betweenEdges x u hx hu ne h)).toUnorientedDiagram)
      (Equiv.refl _) (Equiv.refl _) (congrArg (D.numFreeCircles + ·) (hloops true))
      (resolveEdge_edges hpq hpq' true hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2) fun _ => rfl
    refine ⟨_, _, ρ₀, ρ₁, fun k => (c₁ k).trans (c₀ k).symm,
      fun l => congrArg Sum.inr ((l₀ l).trans (l₁ l).symm), fun s hs => ?_, fun s hs => ?_⟩
    · rw [t₀ s hs 0 p h0, t₀ s hs 2 q h2]
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ⟨D.circleThrough_edge _ x, D.circleThrough_edge _ u⟩
    · rw [t₁ s hs 0 p h0, t₁ s hs 2 q h2]
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · have e := (D.saddle (.betweenEdges x u hx hu ne h)).toUnorientedDiagram.circleThrough_edge
          (ρ₁.state fun k => s (skip (Fin.last D.numCrossings) k))
        exact Or.inr ⟨(congrArg _ s2).symm.trans (e u), (congrArg _ s1).symm.trans (e x)⟩
  rcases isPlanarPairing_of_canBand hD (hout hx hu) h with hE | hE
  · exact key x u ne (hout hx hu) (Or.inl ⟨rfl, rfl⟩) hE
  · exact key (D.edge x) (D.edge u) (fun h => ne (D.edge.injective h))
      (fun h => hout hu hx ((D.edge_edge u).symm.trans h.symm)) (Or.inr ⟨rfl, rfl⟩) hE

end Edges

/-! ### Numberings of the circles without crossings -/

/-- A numbering of the indices other than `j`, continued by `j`. -/
theorem exists_insertLast {k m : ℕ} (j : Fin m) (σ : Fin k ≃ Fin (m - 1)) :
    ∃ τ : Fin (k + 1) ≃ Fin m, (∀ l : Fin k, τ l.castSucc = ((Canon.skipEquiv j).symm (σ l)).1) ∧
      τ (Fin.last k) = j := by
  refine ⟨finSuccEquivLast.trans (((σ.trans (Canon.skipEquiv j).symm).optionCongr).trans
    (Equiv.optionSubtypeNe j)), fun l => ?_, ?_⟩
  · rw [Equiv.trans_apply, finSuccEquivLast_castSucc]
    rfl
  · rw [Equiv.trans_apply, finSuccEquivLast_last]
    rfl

/-- A numbering, continued by one more index. -/
theorem exists_extendLast {k m : ℕ} (σ : Fin k ≃ Fin m) :
    ∃ τ : Fin (k + 1) ≃ Fin (m + 1), (∀ l : Fin k, τ l.castSucc = (σ l).castSucc) ∧
      τ (Fin.last k) = Fin.last m :=
  ⟨finSuccEquivLast.trans (σ.optionCongr.trans finSuccEquivLast.symm), fun l => by simp, by simp⟩

/-! ### A curl on an edge -/

section Curl

variable {U : Canon.UnorientedDiagram} (x : Fin U.numCrossings × ZMod 4)

/-- The edges with a curl on the edge leaving `x`. -/
theorem insEdge_curl :
    (insEdge U.dartEdge x (U.dartEdge x) (Fin.last _, 0) = liftDart x ∧
      insEdge U.dartEdge x (U.dartEdge x) (Fin.last _, 1) = liftDart (U.dartEdge x) ∧
      insEdge U.dartEdge x (U.dartEdge x) (Fin.last _, 2) = (Fin.last _, 3) ∧
      insEdge U.dartEdge x (U.dartEdge x) (Fin.last _, 3) = (Fin.last _, 2)) ∧
    ∀ d, d ≠ x → d ≠ U.dartEdge x →
      insEdge U.dartEdge x (U.dartEdge x) (liftDart d) = liftDart (U.dartEdge d) := by
  have he := U.dartEdge_dartEdge
  have hne : ∀ d, U.dartEdge d ≠ d := U.edge_ne
  obtain ⟨v0, v1, -, -, v3, v2, vd⟩ := insEdge_values he hne (hne x).symm
  refine ⟨⟨v0, v1, v2.trans (if_pos (he x)), v3.trans (if_pos rfl)⟩, fun d h1 h2 => ?_⟩
  rw [vd d h1 h2, if_neg fun h => h2 (by rw [← h, he]), if_neg fun h => h1 (by rw [← he d, h, he])]

/-- A curl can be put on every edge of a planar diagram. -/
theorem isPlanarPairing_curl (hU : U.IsPlanar) :
    IsPlanarPairing (insEdge U.dartEdge x (U.dartEdge x)) :=
  isPlanarPairing_insEdge U.dartEdge_dartEdge U.edge_ne (U.edge_ne x).symm fun z hz hz' =>
    let ⟨g, h1, h2⟩ := (ofUnoriented U hU).isPlanar.exists_flow_potential z hz hz'
    ⟨g, h1, h2, congrArg g (U.dartEdge_dartEdge x).symm⟩

/-- Both smoothings of a curl give back the edges. -/
theorem resolveEdge_curl {hne hE} {ov : Bool} {L : ℕ} (b : Bool)
    (d : Fin U.numCrossings × ZMod 4) :
    (crossingCode U (insEdge U.dartEdge x (U.dartEdge x)) hne hE ov L).resolveEdge (Fin.last _) b
      (liftDart d) = liftDart (U.dartEdge d) := by
  obtain ⟨⟨h0, h1, h2, h3⟩, h⟩ := insEdge_curl x
  have inv : ∀ {i d}, insEdge U.dartEdge x (U.dartEdge x) (Fin.last _, i) = liftDart d →
      insEdge U.dartEdge x (U.dartEdge x) (liftDart d) = (Fin.last _, i) := fun h => by
    rw [← h, insEdge_insEdge U.dartEdge_dartEdge]
  by_cases e0 : d = x
  · subst e0
    cases hb : b == ov
    · exact resolveEdge_liftDart_of_last (inv h0) (by rw [hb]; exact h1)
    · exact resolveEdge_liftDart_of_last_last (inv h0) (by rw [hb]; exact h3) (by rw [hb]; exact h1)
  by_cases e1 : d = U.dartEdge x
  · subst e1
    rw [U.dartEdge_dartEdge]
    cases hb : b == ov
    · exact resolveEdge_liftDart_of_last (inv h1) (by rw [hb]; exact h0)
    · exact resolveEdge_liftDart_of_last_last (inv h1) (by rw [hb]; exact h2) (by rw [hb]; exact h0)
  exact resolveEdge_liftDart (h d e0 e1)

/-- One smoothing of a curl cuts off a circle. -/
theorem resolveLoops_curl {hne hE} {ov : Bool} {L : ℕ} (b : Bool) :
    (crossingCode U (insEdge U.dartEdge x (U.dartEdge x)) hne hE ov L).resolveLoops (Fin.last _) b =
      if b = ov then 0 else 1 := by
  obtain ⟨⟨h0, -, h2, -⟩, -⟩ := insEdge_curl x
  have h0' : ∀ i, insEdge U.dartEdge x (U.dartEdge x) (Fin.last _, 0) ≠ (Fin.last _, i) :=
    fun i h => liftDart_ne_last _ _ (h0.symm.trans h)
  unfold resolveLoops
  rw [smooth_crossingCode_last, smooth_crossingCode_last]
  by_cases hb : b = ov
  · rw [if_pos hb]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (if_neg (h0' _)) (if_neg fun h => ?_))
      (if_neg fun h => liftDart_fst_ne_last x ((congrArg Prod.fst h0).symm.trans h.1))
    have h3 : (3 : ZMod 4) = smoothArc (b == ov) 2 := congrArg Prod.snd (h2.symm.trans h)
    rw [beq_iff_eq.2 hb] at h3
    exact absurd h3 (by decide)
  · rw [if_neg hb]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (if_neg (h0' _)) (if_pos (h2.trans ?_)))
      (if_neg fun h => liftDart_fst_ne_last x ((congrArg Prod.fst h0).symm.trans h.1))
    rw [beq_eq_false_iff_ne.2 hb]
    rfl

/-- **A band from an edge to itself** is a crossing, at which the edge has a curl. -/
theorem exists_crossing_onEdge {D : Canon.LinkDiagram} (hD : D.IsPlanar)
    (x : Fin D.numCrossings × Fin 4) :
    ∃ (Q : PD) (c : Q.Crossing) (ρ₀ : CodeReading (Q.resolve c false) D.toUnorientedDiagram)
      (ρ₁ : CodeReading (Q.resolve c true) (D.saddle (.onEdge x)).1),
      IsBandCrossing (.onEdge x) c ρ₀ ρ₁ := by
  have hne : ∀ d, insEdge D.dartEdge x (D.dartEdge x) d ≠ d := insEdge_ne D.edge_ne x _
  have hE := isPlanarPairing_curl (U := D.toUnorientedDiagram) x hD
  obtain ⟨⟨h0, h1, -, -⟩, -⟩ := insEdge_curl (U := D.toUnorientedDiagram) x
  have hloops := resolveLoops_curl (U := D.toUnorientedDiagram) x (hne := hne) (hE := hE)
    (ov := false) (L := D.numFreeCircles)
  obtain ⟨ρ₀, c₀, l₀, t₀⟩ := exists_reading (U := D.toUnorientedDiagram) (b := false)
    (V := D.toUnorientedDiagram) (Equiv.refl _) (Equiv.refl _)
    (congrArg (D.numFreeCircles + ·) (hloops false)) (resolveEdge_curl x false) fun _ => rfl
  obtain ⟨ρ₁, c₁, l₁, t₁⟩ := exists_reading (U := D.toUnorientedDiagram) (b := true)
    (V := (D.saddle (.onEdge x)).toUnorientedDiagram) (Equiv.refl _)
    (Equiv.refl (Fin (D.numFreeCircles + 1)))
    (congrArg (D.numFreeCircles + ·) (hloops true)) (resolveEdge_curl x true) fun _ => rfl
  refine ⟨_, _, ρ₀, ρ₁, fun k => (c₁ k).trans (c₀ k).symm,
    fun l => congrArg Sum.inr ((congrArg Fin.castSucc (l₀ l)).trans (l₁ l.castSucc).symm),
    fun s hs => Or.inl ⟨t₀ s hs 0 x h0, ?_⟩, fun s hs => Or.inl ⟨t₁ s hs 0 x h0, ?_⟩⟩
  · rw [← dartCircle_last hs 2]
    exact (t₀ s hs 1 _ h1).trans (D.circleThrough_edge _ x)
  · refine (throughEquiv_last_two ρ₁ hs (l := Fin.cast _ (Fin.last D.numFreeCircles))
      (lt_irrefl _) fun h => ?_).trans (congrArg Sum.inr (l₁ _))
    exact liftDart_ne_last _ _ (h0.symm.trans h.2)

/-- **A band between an edge and a circle without crossings** is a crossing, at which the edge has
a curl. -/
theorem exists_crossing_edgeCircle {D : Canon.LinkDiagram} (hD : D.IsPlanar)
    (x : Fin D.numCrossings × Fin 4) (i : Fin D.numFreeCircles) :
    ∃ (Q : PD) (c : Q.Crossing) (ρ₀ : CodeReading (Q.resolve c false) D.toUnorientedDiagram)
      (ρ₁ : CodeReading (Q.resolve c true) (D.saddle (.edgeCircle x i)).1),
      IsBandCrossing (.edgeCircle x i) c ρ₀ ρ₁ := by
  have hne : ∀ d, insEdge D.dartEdge x (D.dartEdge x) d ≠ d := insEdge_ne D.edge_ne x _
  have hE := isPlanarPairing_curl (U := D.toUnorientedDiagram) x hD
  obtain ⟨⟨h0, h1, -, -⟩, -⟩ := insEdge_curl (U := D.toUnorientedDiagram) x
  have hloops := resolveLoops_curl (U := D.toUnorientedDiagram) x (hne := hne) (hE := hE)
    (ov := true) (L := D.numFreeCircles - 1)
  obtain ⟨τ, hτ, hτ'⟩ := exists_insertLast i (Equiv.refl _)
  obtain ⟨ρ₀, c₀, l₀, t₀⟩ := exists_reading (U := D.toUnorientedDiagram) (b := false)
    (V := D.toUnorientedDiagram) (Equiv.refl _) τ
    (congrArg (D.numFreeCircles - 1 + ·) (hloops false)) (resolveEdge_curl x false) fun _ => rfl
  obtain ⟨ρ₁, c₁, l₁, t₁⟩ := exists_reading (U := D.toUnorientedDiagram) (b := true)
    (V := (D.saddle (.edgeCircle x i)).toUnorientedDiagram) (Equiv.refl _)
    (Equiv.refl (Fin (D.numFreeCircles - 1)))
    (congrArg (D.numFreeCircles - 1 + ·) (hloops true)) (resolveEdge_curl x true) fun _ => rfl
  refine ⟨_, _, ρ₀, ρ₁, fun k => (c₁ k).trans (c₀ k).symm,
    fun l => ?_,
    fun s hs => Or.inl ⟨t₀ s hs 0 x h0, ?_⟩, fun s hs => Or.inl ⟨t₁ s hs 0 x h0, ?_⟩⟩
  · have h := (l₀ (Fin.castSucc l)).trans (hτ l)
    refine (congrArg (fun k => Canon.LinkDiagram.SaddleBand.point (.edgeCircle x i)
      (.inr k)) h).trans ((dif_neg ((Canon.skipEquiv i).symm l).2).trans (congrArg Sum.inr ?_))
    exact ((Canon.skipEquiv i).apply_symm_apply l).trans (l₁ l).symm
  · refine (throughEquiv_last_two ρ₀ hs (l := Fin.cast _ (Fin.last (D.numFreeCircles - 1)))
      (lt_irrefl _) fun h => ?_).trans (congrArg Sum.inr ((l₀ _).trans hτ'))
    exact liftDart_ne_last _ _ (h0.symm.trans h.2)
  · rw [← dartCircle_last hs 2]
    exact (t₁ s hs 1 _ h1).trans ((D.saddle (.edgeCircle x i)).1.circleThrough_edge _ x)

end Curl

/-! ### A figure eight -/

section FigureEight

/-- The edges of `U` and of a figure eight next to it, with the new crossing as its crossing. -/
def figureEightEdge (U : Canon.UnorientedDiagram) :
    Fin (U.numCrossings + 1) × ZMod 4 → Fin (U.numCrossings + 1) × ZMod 4 :=
  liftMap U.dartEdge fun i => 1 - i

variable {U : Canon.UnorientedDiagram}

/-- The edges of `U` are kept. -/
theorem figureEightEdge_liftDart (d : Fin U.numCrossings × ZMod 4) :
    figureEightEdge U (liftDart d) = liftDart (U.dartEdge d) :=
  liftMap_liftDart _ _ d

/-- The figure eight. -/
theorem figureEightEdge_last (i : ZMod 4) :
    figureEightEdge U (Fin.last _, i) = (Fin.last _, 1 - i) :=
  liftMap_last _ _ i

/-- The edges with a figure eight join no dart to itself. -/
theorem figureEightEdge_ne (d) : figureEightEdge U d ≠ d := by
  have h : ∀ i : ZMod 4, 1 - i ≠ i := by decide
  rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · rw [figureEightEdge_liftDart]
    exact fun h' => U.edge_ne d (liftDart_injective h')
  · rw [figureEightEdge_last]
    exact last_ne_last (h i)

/-- A figure eight can be drawn next to a planar diagram. -/
theorem isPlanarPairing_figureEight (hU : U.IsPlanar) : IsPlanarPairing (figureEightEdge U) := by
  have hE : ∀ d, figureEightEdge U (figureEightEdge U d) = d := by
    have h : ∀ i : ZMod 4, 1 - (1 - i) = i := by decide
    intro d
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rw [figureEightEdge_liftDart, figureEightEdge_liftDart, U.dartEdge_dartEdge]
    · rw [figureEightEdge_last, figureEightEdge_last, h]
  refine ⟨hE, faceCount_eq_of_smoothed_saddle _ hE figureEightEdge_ne (Fin.last _) ?_ U.dartEdge
    Fin.castSucc (Fin.castSucc_injective _) Fin.castSucc_ne_last
    (fun c' hc' => Fin.exists_castSucc_eq.2 hc') (fun d => ?_) fun z hz hz' => ?_⟩
  · rw [figureEightEdge_last]
    exact last_ne_last (by decide)
  · have h1 := liftDart_ne_last d
    have h2 := liftDart_ne_last (U.dartEdge d)
    exact (detach_of_pair (detach_detach hE _ _) (detach_of_pair hE (figureEightEdge_liftDart d)
      (h1 0) (h2 0) (h1 3) (h2 3)) (h1 2) (h2 2) (h1 1) (h2 1)).symm
  · obtain ⟨g, h1, h2⟩ := (ofUnoriented U hU).isPlanar.exists_flow_potential z hz hz'
    exact ⟨g, h1, h2, fun x _ hx => absurd (hx.trans (figureEightEdge_last 0))
      (liftDart_ne_last x _)⟩

/-- Both smoothings of a figure eight keep the edges. -/
theorem resolveEdge_figureEight {hne hE} {ov : Bool} {L : ℕ} (b : Bool)
    (d : Fin U.numCrossings × ZMod 4) :
    (crossingCode U (figureEightEdge U) hne hE ov L).resolveEdge (Fin.last _) b (liftDart d) =
      liftDart (U.dartEdge d) :=
  resolveEdge_liftDart (figureEightEdge_liftDart d)

/-- One smoothing of a figure eight consists of one circle, the other one of two. -/
theorem resolveLoops_figureEight {hne hE} {ov : Bool} {L : ℕ} (b : Bool) :
    (crossingCode U (figureEightEdge U) hne hE ov L).resolveLoops (Fin.last _) b =
      if b = ov then 1 else 2 := by
  have h : ∀ i, figureEightEdge U (Fin.last _, i) = (Fin.last _, 1 - i) := figureEightEdge_last
  unfold resolveLoops
  rw [smooth_crossingCode_last, smooth_crossingCode_last]
  by_cases hb : b = ov
  · rw [if_pos hb, beq_iff_eq.2 hb]
    have h0 : figureEightEdge U (Fin.last _, 0) ≠ (Fin.last _, smoothArc true 0) := by
      rw [h]
      exact last_ne_last (by decide)
    have h2 : figureEightEdge U (Fin.last _, 2) ≠ (Fin.last _, smoothArc true 2) := by
      rw [h]
      exact last_ne_last (by decide)
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (if_neg h0) (if_neg h2))
      (if_pos ⟨congrArg Prod.fst (h 0), congrArg Prod.fst (h _), h0⟩)
  · rw [if_neg hb, beq_eq_false_iff_ne.2 hb]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (if_pos (h 0)) (if_pos (h 2)))
      (if_neg fun H => H.2.2 (h 0))

/-- The smoothing of a figure eight that consists of one circle. -/
theorem throughEquiv_figureEight_one {hne hE} {b : Bool} {L : ℕ} {V : Canon.UnorientedDiagram}
    (ρ : CodeReading ((crossingCode U (figureEightEdge U) hne hE b L).resolve (Fin.last _) b) V)
    {s : (crossingCode U (figureEightEdge U) hne hE b L).State}
    (hs : s (Fin.last U.numCrossings) = b)
    {l : Fin ((crossingCode U (figureEightEdge U) hne hE b L).resolve (Fin.last U.numCrossings)
      b).loops} {k : Fin V.numFreeCircles} (hk : ρ.loop l = k) (hl : l.1 = L) :
    ρ.throughEquiv hs ((crossingCode U (figureEightEdge U) hne hE b L).dartCircle s
        (Fin.last U.numCrossings, 0)) = .inr k ∧
      ρ.throughEquiv hs ((crossingCode U (figureEightEdge U) hne hE b L).dartCircle s
        (Fin.last U.numCrossings, 2)) = .inr k := by
  subst hk
  have h2 := throughEquiv_last_two ρ hs (l := l) hl.not_lt fun h => by
    have h' : (1 - 0 : ZMod 4) = smoothArc (b == b) 0 :=
      congrArg Prod.snd ((figureEightEdge_last 0).symm.trans h.2)
    rw [beq_self_eq_true] at h'
    exact absurd h' (by decide)
  refine ⟨(congrArg (ρ.throughEquiv hs) ?_).trans h2, h2⟩
  have h := (crossingCode U (figureEightEdge U) hne hE b L).dartCircle_edge s (Fin.last _, 0)
  have h' := dartCircle_last hs 2
  rw [beq_self_eq_true] at h'
  exact h.symm.trans ((congrArg _ (figureEightEdge_last 0)).trans h')

/-- The smoothing of a figure eight that consists of two circles. -/
theorem throughEquiv_figureEight_two {hne hE} {b ov : Bool} (hb : b ≠ ov) {L : ℕ}
    {V : Canon.UnorientedDiagram}
    (ρ : CodeReading ((crossingCode U (figureEightEdge U) hne hE ov L).resolve (Fin.last _) b) V)
    {s : (crossingCode U (figureEightEdge U) hne hE ov L).State}
    (hs : s (Fin.last U.numCrossings) = b)
    {l l' : Fin ((crossingCode U (figureEightEdge U) hne hE ov L).resolve (Fin.last U.numCrossings)
      b).loops} {k k' : Fin V.numFreeCircles} (hk : ρ.loop l = k) (hk' : ρ.loop l' = k')
    (hl : l.1 = L) (hl' : l'.1 = L + 1) :
    ρ.throughEquiv hs ((crossingCode U (figureEightEdge U) hne hE ov L).dartCircle s
        (Fin.last U.numCrossings, 0)) = .inr k ∧
      ρ.throughEquiv hs ((crossingCode U (figureEightEdge U) hne hE ov L).dartCircle s
        (Fin.last U.numCrossings, 2)) = .inr k' := by
  subst hk hk'
  refine ⟨throughEquiv_last_zero ρ hs hl ?_, throughEquiv_last_two ρ hs (by omega) fun h => ?_⟩
  · rw [beq_eq_false_iff_ne.2 hb]
    exact figureEightEdge_last 0
  · omega

/-- **A band from a circle without crossings to itself** is a crossing, that of a figure eight. -/
theorem exists_crossing_onCircle {D : Canon.LinkDiagram} (hD : D.IsPlanar)
    (i : Fin D.numFreeCircles) :
    ∃ (Q : PD) (c : Q.Crossing) (ρ₀ : CodeReading (Q.resolve c false) D.toUnorientedDiagram)
      (ρ₁ : CodeReading (Q.resolve c true) (D.saddle (.onCircle i)).1),
      IsBandCrossing (.onCircle i) c ρ₀ ρ₁ := by
  have hE := isPlanarPairing_figureEight (U := D.toUnorientedDiagram) hD
  have hloops := resolveLoops_figureEight (U := D.toUnorientedDiagram) (hne := figureEightEdge_ne)
    (hE := hE) (ov := false) (L := D.numFreeCircles - 1)
  obtain ⟨σ, hσ, hσ'⟩ := exists_insertLast i (Equiv.refl _)
  obtain ⟨τ, hτ, hτ'⟩ := exists_extendLast σ
  obtain ⟨ρ₀, c₀, l₀, -⟩ := exists_reading (U := D.toUnorientedDiagram) (b := false)
    (V := D.toUnorientedDiagram) (Equiv.refl _) σ
    (congrArg (D.numFreeCircles - 1 + ·) (hloops false)) (resolveEdge_figureEight false)
    fun _ => rfl
  obtain ⟨ρ₁, c₁, l₁, -⟩ := exists_reading (U := D.toUnorientedDiagram) (b := true)
    (V := (D.saddle (.onCircle i)).toUnorientedDiagram) (Equiv.refl _) τ
    (congrArg (D.numFreeCircles - 1 + ·) (hloops true)) (resolveEdge_figureEight true) fun _ => rfl
  refine ⟨_, _, ρ₀, ρ₁, fun k => (c₁ k).trans (c₀ k).symm, fun l => congrArg Sum.inr
      ((congrArg Fin.castSucc (l₀ l.castSucc)).trans ((hτ _).symm.trans (l₁ _).symm)),
    fun s hs => Or.inl ?_, fun s hs => Or.inl ?_⟩
  · exact throughEquiv_figureEight_one ρ₀ hs ((l₀ (Fin.last _)).trans hσ') rfl
  · exact throughEquiv_figureEight_two (by decide) ρ₁ hs ((l₁ (Fin.last _).castSucc).trans
      ((hτ _).trans (congrArg _ hσ'))) ((l₁ (Fin.last _)).trans hτ') rfl rfl

/-- **A band between two circles without crossings** is a crossing, that of a figure eight. -/
theorem exists_crossing_betweenCircles {D : Canon.LinkDiagram} (hD : D.IsPlanar)
    (i j : Fin D.numFreeCircles) (ne : i ≠ j) :
    ∃ (Q : PD) (c : Q.Crossing) (ρ₀ : CodeReading (Q.resolve c false) D.toUnorientedDiagram)
      (ρ₁ : CodeReading (Q.resolve c true) (D.saddle (.betweenCircles i j ne)).1),
      IsBandCrossing (.betweenCircles i j ne) c ρ₀ ρ₁ := by
  have hE := isPlanarPairing_figureEight (U := D.toUnorientedDiagram) hD
  have hloops := resolveLoops_figureEight (U := D.toUnorientedDiagram) (hne := figureEightEdge_ne)
    (hE := hE) (ov := true) (L := D.numFreeCircles - 1 - 1)
  obtain ⟨τ, hτ, hτ'⟩ := exists_insertLast (Canon.skipEquiv j ⟨i, ne⟩) (Equiv.refl _)
  obtain ⟨σ, hσ, hσ'⟩ := exists_insertLast j τ
  obtain ⟨ρ₀, c₀, l₀, -⟩ := exists_reading (U := D.toUnorientedDiagram) (b := false)
    (V := D.toUnorientedDiagram) (Equiv.refl _) σ
    (congrArg (D.numFreeCircles - 1 - 1 + ·) (hloops false)) (resolveEdge_figureEight false)
    fun _ => rfl
  obtain ⟨ρ₁, c₁, l₁, -⟩ := exists_reading (U := D.toUnorientedDiagram) (b := true)
    (V := (D.saddle (.betweenCircles i j ne)).toUnorientedDiagram) (Equiv.refl _) τ
    (congrArg (D.numFreeCircles - 1 - 1 + ·) (hloops true)) (resolveEdge_figureEight true)
    fun _ => rfl
  refine ⟨_, _, ρ₀, ρ₁, fun k => (c₁ k).trans (c₀ k).symm, fun l => ?_,
    fun s hs => Or.inl ?_, fun s hs => Or.inl ?_⟩
  · have h := (l₀ l.castSucc.castSucc).trans (hσ l.castSucc)
    refine (congrArg (fun k => Canon.LinkDiagram.SaddleBand.point (.betweenCircles i j ne)
      (.inr k)) h).trans (congrArg Sum.inr ?_)
    exact (dif_neg ((Canon.skipEquiv j).symm _).2).trans
      (((Canon.skipEquiv j).apply_symm_apply _).trans (l₁ _).symm)
  · exact throughEquiv_figureEight_two (by decide) ρ₀ hs ((l₀ (Fin.last _).castSucc).trans
      ((hσ _).trans (by rw [hτ', Equiv.symm_apply_apply]))) ((l₀ (Fin.last _)).trans hσ') rfl rfl
  · exact throughEquiv_figureEight_one ρ₁ hs ((l₁ (Fin.last _)).trans hτ') rfl

end FigureEight

/-! ### Every band -/

/-- **A band is a crossing.** For every band of a planar diagram `D` there is an official code with
a crossing whose two smoothings are `D` and the diagram after the saddle along the band. -/
theorem exists_isBandCrossing {D : Canon.LinkDiagram} (hD : D.IsPlanar) (b : D.SaddleBand) :
    ∃ (Q : PD) (c : Q.Crossing) (ρ₀ : CodeReading (Q.resolve c false) D.toUnorientedDiagram)
      (ρ₁ : CodeReading (Q.resolve c true) (D.saddle b).toUnorientedDiagram),
      IsBandCrossing b c ρ₀ ρ₁ := by
  cases b with
  | betweenEdges x u hx hu ne h => exact exists_crossing_betweenEdges hD hx hu ne h
  | edgeCircle x i => exact exists_crossing_edgeCircle hD x i
  | onEdge x => exact exists_crossing_onEdge hD x
  | betweenCircles i j ne => exact exists_crossing_betweenCircles hD i j ne
  | onCircle i => exact exists_crossing_onCircle hD i

/-- **The chain map of a saddle is the official one.** For every band `b` of a planar diagram `D`
there is an official code with a crossing `c` whose first smoothing is `D` and whose second
smoothing is the diagram after the saddle along `b`, both read crossing by crossing, and the chain
map of the saddle is that of replacing the first smoothing of `c` by the second one. -/
theorem saddleChains_agreement {D : Canon.LinkDiagram} (hD : D.IsPlanar) (b : D.SaddleBand) :
    ∃ (Q : PD) (c : Q.Crossing) (ρ₀ : CodeReading (Q.resolve c false) D.toUnorientedDiagram)
      (ρ₁ : CodeReading (Q.resolve c true) (D.saddle b).toUnorientedDiagram),
      ∀ {R : Type*} [CommRing R] (h t : R) (v : KhovanovGenerator D.toUnorientedDiagram → R)
        (x : EnhancedState (Q.resolve c true)),
        saddleChains R h t b v (ρ₁.generatorEquiv x) =
          rankTwoSaddleMap h t Q c (fun y => v (ρ₀.generatorEquiv y)) x := by
  obtain ⟨Q, c, ρ₀, ρ₁, H⟩ := exists_isBandCrossing hD b
  exact ⟨Q, c, ρ₀, ρ₁, H.saddleChains_apply⟩

end Published3.Links
