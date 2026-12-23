/-
The local wiring of some crossings of a tangle diagram in frame coordinates.
-/
import Canon.Lemmas.KhovanovRozansky.WiringPotential
import Canon.Lemmas.KhovanovRozansky.Moves.Relabel

/-!
# The local wiring of some crossings in frame coordinates

Let `cs : Fin k → D.Crossing` be crossings of an oriented tangle diagram.  Their darts are named
by `Fin k × ZMod 4` in frame coordinates: `(i, 0)` and `(i, 1)` are the darts at which the
strands leave the crossing `cs i` (upper right and upper left, both strands pointing up) and
`(i, 2)`, `(i, 3)` those at which they arrive (lower left and lower right).  In these
coordinates the code of every crossing is `crossing s (i, 1) (i, 0) (i, 3) (i, 2)` and the arcs
through it are `(i, 2) → (i, 0)` and `(i, 3) → (i, 1)`, so that the local wiring of a move
depends only on the signs of the crossings and on the list `es` of the edges of the move, each
given by the local darts at which it starts and ends.

* `frameDart D o cs`: the dart of the diagram with given frame coordinates.
* `frameCodes sgn es`: the local wiring: the crossings and an arc along every edge of `es`.
* `frameRest D o cs es`: the rest of the dart wiring.
* `perm_dartCodes_frameCodes`, `perm_dartCodesErased_frame`: the dart wiring, and the dart
  wiring with the crossings `cs` pulled straight, are the local wiring, respectively the arcs
  through the crossings and the arcs along `es`, followed by the rest, up to the order.
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {a b : ℕ}

/-- The code of a crossing of sign `s` at the frame coordinates of the `i`-th crossing. -/
def frameCrossing {k : ℕ} (s : Bool) (i : Fin k) : PieceCode (Fin k × ZMod 4) :=
  .crossing s (i, 1) (i, 0) (i, 3) (i, 2)

/-- The two arcs through the `i`-th crossing in frame coordinates. -/
def frameThrough {k : ℕ} (i : Fin k) : List (PieceCode (Fin k × ZMod 4)) :=
  [.arc (i, 2) (i, 0), .arc (i, 3) (i, 1)]

/-- The local wiring of `k` crossings with signs `sgn` and inner edges `es`, in frame
coordinates: the code of every crossing, and an arc along every edge of `es`. -/
def frameCodes {k : ℕ} (sgn : Fin k → Bool)
    (es : List ((Fin k × ZMod 4) × (Fin k × ZMod 4))) : List (PieceCode (Fin k × ZMod 4)) :=
  List.ofFn (fun i => frameCrossing (sgn i) i) ++ es.map fun p => .arc p.1 p.2

/-- The local wiring with every crossing pulled straight: the two arcs through every crossing,
and an arc along every edge of `es`. -/
def frameCodesErased {k : ℕ} (es : List ((Fin k × ZMod 4) × (Fin k × ZMod 4))) :
    List (PieceCode (Fin k × ZMod 4)) :=
  (List.ofFn (frameThrough (k := k))).flatten ++ es.map fun p => .arc p.1 p.2

/-- The dart of a diagram with the frame coordinates `(i, t)`: the dart `t + Raw.outIndex` of the
crossing `cs i`, so that the strands leave at `t = 0, 1` and arrive at `t = 2, 3`. -/
def frameDart (D : TangleB.RawPD a b) (o : D.Orientation) {k : ℕ} (cs : Fin k → D.Crossing)
    (x : Fin k × ZMod 4) : D.Dart :=
  Sum.inl (cs x.1, x.2 + Raw.outIndex o (cs x.1))

/-- For an injective family `cs` of crossings the map `frameDart D o cs` is injective. -/
theorem frameDart_injective (D : TangleB.RawPD a b) (o : D.Orientation) {k : ℕ}
    {cs : Fin k → D.Crossing} (hcs : Function.Injective cs) :
    Function.Injective (frameDart D o cs) := by
  rintro ⟨i, t⟩ ⟨i', t'⟩ h
  have h' := Prod.mk.inj (Sum.inl_injective h)
  obtain rfl : i = i' := hcs h'.1
  exact Prod.ext rfl (add_right_cancel h'.2)

/-- In frame coordinates the strands leave a crossing at the darts `0` and `1`. -/
theorem out_frameDart (D : TangleB.RawPD a b) (o : D.Orientation) {k : ℕ} (cs : Fin k → D.Crossing)
    (i : Fin k) (t : ZMod 4) :
    o.out (frameDart D o cs (i, t)) = decide (t = 0 ∨ t = 1) := by
  have h := out_outIndex o (cs i)
  have h2 : o.out (Sum.inl (D.opp (cs i, Raw.outIndex o (cs i)))) = false := by
    rw [o.out_opp, h.1]; rfl
  have h3 : o.out (Sum.inl (D.opp (cs i, Raw.outIndex o (cs i) + 1))) = false := by
    rw [o.out_opp, h.2]; rfl
  have hcases : ∀ t : ZMod 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
  unfold frameDart
  rcases hcases t with rfl | rfl | rfl | rfl
  · simpa using h.1
  · simpa [add_comm] using h.2
  · have h23 : (2 : ZMod 4) + Raw.outIndex o (cs i) = Raw.outIndex o (cs i) + 2 := add_comm _ _
    have hd : decide ((2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 1) = false := by decide
    rw [hd, h23]
    exact h2
  · have h23 : (3 : ZMod 4) + Raw.outIndex o (cs i) = Raw.outIndex o (cs i) + 1 + 2 := by ring
    have hd : decide ((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 1) = false := by decide
    rw [hd, h23]
    exact h3

/-- The code of the crossing `cs i` is its frame code at the darts of the diagram. -/
theorem map_frameCrossing (D : TangleB.RawPD a b) (o : D.Orientation) {k : ℕ}
    (cs : Fin k → D.Crossing) (i : Fin k) :
    (frameCrossing (Raw.isPositive D o (cs i)) i).map (frameDart D o cs) =
      Raw.crossingCode D o (cs i) := by
  simp only [frameCrossing, PieceCode.map, frameDart, Raw.crossingCode, zero_add,
    add_comm (Raw.outIndex o (cs i))]

/-- The arcs through the crossing `cs i` are its frame arcs at the darts of the diagram. -/
theorem map_frameThrough (D : TangleB.RawPD a b) (o : D.Orientation) {k : ℕ}
    (cs : Fin k → D.Crossing) (i : Fin k) :
    (frameThrough i).map (PieceCode.map (frameDart D o cs)) = Raw.throughCodes D o (cs i) := by
  simp only [frameThrough, List.map_cons, List.map_nil, PieceCode.map, frameDart, Raw.throughCodes,
    zero_add, add_comm (Raw.outIndex o (cs i))]

/-- The part of the dart wiring outside the local wiring: the codes of the crossings that are
not among `cs`, the arcs along the edges that are not in `es`, and the circles. -/
def frameRest (D : TangleB.RawPD a b) (o : D.Orientation) {k : ℕ} (cs : Fin k → D.Crossing)
    (es : List ((Fin k × ZMod 4) × (Fin k × ZMod 4))) : List (PieceCode D.Dart) :=
  ((List.finRange D.numCrossings).filter fun c => ∀ i, cs i ≠ c).map (Raw.crossingCode D o) ++
    ((Raw.allDarts D).filter fun d => o.out d = true ∧ ∀ p ∈ es, frameDart D o cs p.1 ≠ d).map
      (fun d => PieceCode.arc d (D.edge d)) ++
    List.replicate D.loops .circle

section

variable (D : TangleB.RawPD a b) (o : D.Orientation) {k : ℕ} {cs : Fin k → D.Crossing}
  (hcs : Function.Injective cs) {es : List ((Fin k × ZMod 4) × (Fin k × ZMod 4))}
  (hes : ∀ p ∈ es, o.out (frameDart D o cs p.1) = true ∧
    D.edge (frameDart D o cs p.1) = frameDart D o cs p.2)
  (hnd : (es.map Prod.fst).Nodup)

/-- The dart wiring with the crossings of a list pulled straight: the arcs through these
crossings, the codes of the other crossings, the arcs along the edges, the circles. -/
theorem dartCodesErased_eq (l : List D.Crossing) :
    Raw.dartCodesErased D o l =
      ((List.finRange D.numCrossings).flatMap fun c =>
        if c ∈ l then Raw.throughCodes D o c else [Raw.crossingCode D o c]) ++
      Raw.edgeCodes D o ++ List.replicate D.loops .circle :=
  rfl

include hcs in
/-- A list of codes indexed by the crossings of the diagram is, up to the order, the codes of
the crossings `cs` followed by those of the other crossings. -/
theorem perm_map_finRange_frame (code : D.Crossing → PieceCode D.Dart) :
    ((List.finRange D.numCrossings).map code).Perm
      ((List.ofFn fun i => code (cs i)) ++
        ((List.finRange D.numCrossings).filter fun c => ∀ i, cs i ≠ c).map code) := by
  have h1 : (List.ofFn fun i => code (cs i)) = (List.ofFn cs).map code := by
    rw [List.map_ofFn]
    rfl
  have h2 : (List.ofFn cs).Perm
      ((List.finRange D.numCrossings).filter fun c => ¬ ∀ i, cs i ≠ c) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 hcs)
      ((List.nodup_finRange _).filter _)).2 fun c => ?_
    simp [List.mem_ofFn]
  have h3 := List.filter_append_perm (fun c => decide (∀ i, cs i ≠ c))
    (List.finRange D.numCrossings)
  rw [h1]
  refine (h3.symm.map code).trans ?_
  rw [List.map_append]
  refine List.perm_append_comm.trans (List.Perm.append_right _ ?_)
  refine List.Perm.map _ (List.Perm.trans ?_ h2.symm)
  refine List.Perm.of_eq (List.filter_congr fun c _ => ?_)
  rw [decide_not]

include hcs in
/-- The codes of the crossings of the diagram are those of the crossings `cs` and those of the
other crossings. -/
theorem perm_crossingCodes_frame :
    ((List.finRange D.numCrossings).map (Raw.crossingCode D o)).Perm
      ((List.ofFn fun i => frameCrossing (Raw.isPositive D o (cs i)) i).map
          (PieceCode.map (frameDart D o cs)) ++
        ((List.finRange D.numCrossings).filter fun c => ∀ i, cs i ≠ c).map
          (Raw.crossingCode D o)) := by
  have h1 : (List.ofFn fun i => frameCrossing (Raw.isPositive D o (cs i)) i).map
      (PieceCode.map (frameDart D o cs)) = List.ofFn fun i => Raw.crossingCode D o (cs i) := by
    rw [List.map_ofFn]
    congr 1
    funext i
    exact map_frameCrossing D o cs i
  rw [h1]
  exact perm_map_finRange_frame D hcs (Raw.crossingCode D o)

include hcs in
/-- With the crossings `cs` pulled straight: the arcs through them and the codes of the other
crossings. -/
theorem perm_throughCodes_frame {l : List D.Crossing} (hl : ∀ c, c ∈ l ↔ ∃ i, cs i = c) :
    ((List.finRange D.numCrossings).flatMap fun c =>
        if c ∈ l then Raw.throughCodes D o c else [Raw.crossingCode D o c]).Perm
      ((List.ofFn (frameThrough (k := k))).flatten.map (PieceCode.map (frameDart D o cs)) ++
        ((List.finRange D.numCrossings).filter fun c => ∀ i, cs i ≠ c).map
          (Raw.crossingCode D o)) := by
  have h1 : (List.ofFn (frameThrough (k := k))).flatten.map (PieceCode.map (frameDart D o cs))
      = (List.ofFn cs).flatMap (Raw.throughCodes D o) := by
    rw [List.map_flatten, List.map_ofFn, List.flatMap_def, List.map_ofFn]
    congr 2
    funext i
    exact map_frameThrough D o cs i
  have h2 : (List.ofFn cs).Perm
      ((List.finRange D.numCrossings).filter fun c => ¬ ∀ i, cs i ≠ c) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 hcs)
      ((List.nodup_finRange _).filter _)).2 fun c => ?_
    simp [List.mem_ofFn]
  have h3 := List.filter_append_perm (fun c => decide (∀ i, cs i ≠ c))
    (List.finRange D.numCrossings)
  have h4 : ((List.finRange D.numCrossings).filter fun c => decide (∀ i, cs i ≠ c)).flatMap
      (fun c => if c ∈ l then Raw.throughCodes D o c else [Raw.crossingCode D o c])
      = ((List.finRange D.numCrossings).filter fun c => ∀ i, cs i ≠ c).map
        (Raw.crossingCode D o) := by
    have hsing : ∀ l : List D.Crossing,
        (l.flatMap fun c => [Raw.crossingCode D o c]) = l.map (Raw.crossingCode D o) := by
      intro l
      induction l with
      | nil => rfl
      | cons c l ih => simpa using ih
    rw [← hsing]
    refine List.flatMap_congr fun c hc => ?_
    have hc' := (List.mem_filter.1 hc).2
    simp only [decide_eq_true_eq] at hc'
    rw [if_neg]
    rw [hl]
    rintro ⟨i, hi⟩
    exact hc' i hi
  have h5 : ((List.finRange D.numCrossings).filter fun c => !decide (∀ i, cs i ≠ c)).flatMap
      (fun c => if c ∈ l then Raw.throughCodes D o c else [Raw.crossingCode D o c])
      = ((List.finRange D.numCrossings).filter fun c => ¬ ∀ i, cs i ≠ c).flatMap
          (Raw.throughCodes D o) := by
    have hfilter : ((List.finRange D.numCrossings).filter fun c => !decide (∀ i, cs i ≠ c))
        = (List.finRange D.numCrossings).filter fun c => ¬ ∀ i, cs i ≠ c :=
      List.filter_congr fun c _ => by rw [decide_not]
    rw [hfilter]
    refine List.flatMap_congr fun c hc => ?_
    have hc' := (List.mem_filter.1 hc).2
    simp only [decide_eq_true_eq, not_forall, not_not] at hc'
    rw [if_pos]
    rw [hl]
    exact hc'
  rw [h1]
  refine (h3.symm.flatMap_right _).trans ?_
  rw [List.flatMap_append, h4, h5]
  exact List.perm_append_comm.trans (List.Perm.append_right _ (h2.symm.flatMap_right _))

include hcs hes hnd in
/-- The arcs along the edges of the diagram are those along the edges of `es` and those along
the other edges. -/
theorem perm_edgeCodes_frame :
    (Raw.edgeCodes D o).Perm
      ((es.map fun p => PieceCode.arc p.1 p.2).map (PieceCode.map (frameDart D o cs)) ++
        ((Raw.allDarts D).filter fun d => o.out d = true ∧ ∀ p ∈ es, frameDart D o cs p.1 ≠ d).map
          (fun d => PieceCode.arc d (D.edge d))) := by
  have h1 : (es.map fun p => PieceCode.arc p.1 p.2).map (PieceCode.map (frameDart D o cs))
      = ((es.map Prod.fst).map (frameDart D o cs)).map (fun d => PieceCode.arc d (D.edge d)) := by
    rw [List.map_map, List.map_map, List.map_map]
    refine List.map_congr_left fun p hp => ?_
    simp only [Function.comp_apply, PieceCode.map]
    rw [(hes p hp).2]
  have h2 : ((Raw.allDarts D).filter fun d => o.out d).Perm
      ((es.map Prod.fst).map (frameDart D o cs) ++
        (Raw.allDarts D).filter fun d => o.out d = true ∧ ∀ p ∈ es, frameDart D o cs p.1 ≠ d) := by
    refine (List.perm_ext_iff_of_nodup ((nodup_allDarts D).filter _) ?_).2 fun d => ?_
    · refine List.Nodup.append (hnd.map (frameDart_injective D o hcs))
        ((nodup_allDarts D).filter _) ?_
      intro d hd hd'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      have hd'' := (List.mem_filter.1 hd').2
      simp only [decide_eq_true_eq] at hd''
      exact hd''.2 p hp rfl
    · simp only [List.mem_filter, Raw.mem_allDarts, true_and, List.mem_append, List.mem_map,
        decide_eq_true_eq]
      constructor
      · intro hd
        by_cases h : ∃ p ∈ es, frameDart D o cs p.1 = d
        · obtain ⟨p, hp, rfl⟩ := h
          exact Or.inl ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩
        · exact Or.inr ⟨hd, fun p hp hpd => h ⟨p, hp, hpd⟩⟩
      · rintro (⟨x, ⟨p, hp, rfl⟩, rfl⟩ | ⟨hd, -⟩)
        · exact (hes p hp).1
        · exact hd
  rw [h1, ← List.map_append]
  exact h2.map _

include hcs hes hnd in
/-- The dart wiring is, up to the order of its factors, the local wiring of the crossings `cs`
at the darts of the diagram, followed by the rest. -/
theorem perm_dartCodes_frameCodes :
    (Raw.dartCodes D o).Perm
      ((frameCodes (fun i => Raw.isPositive D o (cs i)) es).map
          (PieceCode.map (frameDart D o cs)) ++ frameRest D o cs es) := by
  have hsing : ∀ l : List D.Crossing,
      (l.flatMap fun c =>
        if c ∈ ([] : List D.Crossing) then Raw.throughCodes D o c else [Raw.crossingCode D o c])
        = l.map (Raw.crossingCode D o) := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih => simpa using ih
  unfold Raw.dartCodes
  rw [dartCodesErased_eq, hsing]
  unfold frameCodes frameRest
  rw [List.map_append, ← List.append_assoc]
  refine List.Perm.append_right _ ?_
  refine ((perm_crossingCodes_frame D o hcs).append (perm_edgeCodes_frame D o hcs hes hnd)).trans ?_
  simp only [List.append_assoc]
  exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)

include hcs hes hnd in
/-- The dart wiring with the crossings `cs` pulled straight is, up to the order of its factors,
the arcs through these crossings and along the edges of `es`, at the darts of the diagram,
followed by the rest. -/
theorem perm_dartCodesErased_frame {l : List D.Crossing} (hl : ∀ c, c ∈ l ↔ ∃ i, cs i = c) :
    (Raw.dartCodesErased D o l).Perm
      ((frameCodesErased es).map (PieceCode.map (frameDart D o cs)) ++ frameRest D o cs es) := by
  rw [dartCodesErased_eq]
  unfold frameCodesErased frameRest
  rw [List.map_append, ← List.append_assoc]
  refine List.Perm.append_right _ ?_
  refine ((perm_throughCodes_frame D o hcs hl).append
    (perm_edgeCodes_frame D o hcs hes hnd)).trans ?_
  simp only [List.append_assoc]
  exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)

include hes in
/-- A variable of the rest of the dart wiring that is a dart of the crossings `cs` is neither
the start nor the end of an edge of `es`. -/
theorem forall_vars_frameRest :
    ∀ p ∈ frameRest D o cs es, ∀ d ∈ p.vars, ∀ v, d = frameDart D o cs v →
      ∀ q ∈ es, v ≠ q.1 ∧ v ≠ q.2 := by
  intro p hp d hd v hv q hq
  obtain ⟨hq₁, hq₂⟩ := hes q hq
  unfold frameRest at hp
  rcases List.mem_append.1 hp with hp | hp
  · rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
      have hc' := (List.mem_filter.1 hc).2
      simp only [decide_eq_true_eq] at hc'
      simp only [Raw.crossingCode, PieceCode.vars, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;>
        exact absurd (Prod.mk.inj (Sum.inl_injective hv)).1.symm (hc' v.1)
    · obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.1 hp
      have hd₀' := (List.mem_filter.1 hd₀).2
      simp only [decide_eq_true_eq] at hd₀'
      simp only [PieceCode.vars, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · refine ⟨fun h => hd₀'.2 q hq (by rw [← h, hv]), fun h => ?_⟩
        have h1 : o.out (D.edge (frameDart D o cs q.1)) = true := by
          rw [hq₂, ← h, ← hv]
          exact hd₀'.1
        rw [o.out_edge, hq₁] at h1
        exact Bool.false_ne_true h1
      · refine ⟨fun h => ?_, fun h => hd₀'.2 q hq ?_⟩
        · have h1 : o.out (D.edge d₀) = true := by
            rw [hv, h]
            exact hq₁
          rw [o.out_edge, hd₀'.1] at h1
          exact Bool.false_ne_true h1
        · have h1 : D.edge (frameDart D o cs q.1) = D.edge d₀ := by rw [hq₂, ← h, ← hv]
          have h2 := congrArg D.edge h1
          rwa [D.edge_edge, D.edge_edge] at h2
  · rw [List.eq_of_mem_replicate hp] at hd
    simp [PieceCode.vars] at hd

end

/-- Pulling the crossings straight does not change the potential of the local wiring. -/
theorem wiringPiece_frameCodesErased_fst (n : ℕ) {k : ℕ} (sgn : Fin k → Bool)
    (es : List ((Fin k × ZMod 4) × (Fin k × ZMod 4))) :
    (wiringPiece n (frameCodesErased es)).1 = (wiringPiece n (frameCodes sgn es)).1 := by
  rw [wiringPiece_fst, wiringPiece_fst]
  unfold frameCodesErased frameCodes
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, List.map_flatten,
    List.sum_flatten, List.map_ofFn, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, frameThrough, frameCrossing, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PieceCode.potential, crossingPotential]
  ring

end KhovanovRozansky
