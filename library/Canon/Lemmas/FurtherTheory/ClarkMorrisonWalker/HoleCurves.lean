/-
The boundary curves of a surface inside the hole of an interaction.
-/
import Canon.ClarkMorrisonWalker.MoveThree

/-!
# The boundary curves in the hole of an interaction

The regions of the surface of an interaction are bounded, inside its hole, by curves along the arcs
of the two diagrams there, the arcs of the crossings smoothed along the directions and the sides of
the seams.  A curve from an end of the disk leads to another end below or above, or from below to
above at the same end; the other curves are closed.

## Main definitions

* `FurtherTheory.CurveStep`: one step along these curves.
* `FurtherTheory.TurningCurves`: seams in the hole with the course of the curves.
* `FurtherTheory.HoleCurves`: those whose curves turn back alike below and above.
* `FurtherTheory.TurningCurves.IsMinimal`: as many curves as least Euler characteristic needs.
* `FurtherTheory.TurningCurves.reverse`: the surface upside down.
-/

namespace FurtherTheory

open BarNatan ClarkMorrisonWalker Function Relation Sum

variable {s : List Bool} (L L' : OrientedTangleDiagram s)

/-- The side of a mark on which a dart lies: the direction of the next dart of the crossing. -/
def dartSide : DiskPoint L L' → Bool
  | inl (inl _) => false
  | inl (inr ⟨c, p⟩) => L.start (inr ⟨c, p + 1⟩)
  | inr (inl _) => false
  | inr (inr ⟨c, p⟩) => L'.start (inr ⟨c, p + 1⟩)

/-- The mark is at a crossing that its state smooths against the directions. -/
def IsPresentMark (v : L.State) (w : L'.State) : HoleMark L L' → Prop :=
  Sum.elim (fun x => IsDisorientedIn L v x.1) fun x => IsDisorientedIn L' w x.1

variable {L L'} in
/-- A mark at a dart is present. -/
theorem isPresentMark_of_liesAtDart {v : L.State} {w : L'.State} {n : HoleMark L L'}
    {x : DiskPoint L L'} (hx : LiesAtDart L L' v w n x) : IsPresentMark L L' v w n := by
  rcases n with ⟨c, t⟩ | ⟨c, t⟩
  exacts [hx.1, hx.1]

/-- At a crossing there is a dart with any direction of its own and of the next dart. -/
theorem exists_dart_start {s : List Bool} (K : OrientedTangleDiagram s) (c : Fin K.numCrossings)
    (t b : Bool) : ∃ p : Fin 4, K.start (inr ⟨c, p⟩) = t ∧ K.start (inr ⟨c, p + 1⟩) = b := by
  have key : ∀ f : Fin 4 → Bool, (∀ j, f (j + 2) = !f j) →
      ∀ t b, ∃ p, f p = t ∧ f (p + 1) = b := by
    decide
  exact key (fun j => K.start (inr ⟨c, j⟩)) (K.start_opp c) t b

variable {L L'} in
/-- There is a dart on each side of a mark. -/
theorem exists_liesAtDart_side {v : L.State} {w : L'.State} {n : HoleMark L L'}
    (hn : IsPresentMark L L' v w n) (b : Bool) :
    ∃ x, LiesAtDart L L' v w n x ∧ dartSide L L' x = b := by
  rcases n with ⟨c, t⟩ | ⟨c, t⟩
  · obtain ⟨p, hp, hb⟩ := exists_dart_start L c (!t) b
    exact ⟨inl (inr ⟨c, p⟩), ⟨hn, p, rfl, hp⟩, hb⟩
  · obtain ⟨p, hp, hb⟩ := exists_dart_start L' c (!t) b
    exact ⟨inr (inr ⟨c, p⟩), ⟨hn, p, rfl, hp⟩, hb⟩

/-- A seam enters at the sinks below and the sources above. -/
def markEnters : HoleMark L L' → Bool :=
  Sum.elim (fun x => x.2) fun x => !x.2

/-- One step along the curves that bound the regions in the hole: along an arc of either diagram,
along an arc of a crossing smoothed along the directions, or along a side of a seam. -/
inductive CurveStep (v : L.State) (w : L'.State) (mate : HoleMark L L' → HoleMark L L') :
    DiskPoint L L' → DiskPoint L L' → Prop
  | arc (x) : CurveStep v w mate (inl x) (inl (L.arcs.pair x))
  | arc' (x) : CurveStep v w mate (inr x) (inr (L'.arcs.pair x))
  | smooth (c p) (h : ¬IsDisorientedIn L v c) : CurveStep v w mate (inl (inr ⟨c, p⟩))
      (inl (inr ⟨c, (crossingSmoothing (L.oddOver c) (v c)).pair p⟩))
  | smooth' (c p) (h : ¬IsDisorientedIn L' w c) : CurveStep v w mate (inr (inr ⟨c, p⟩))
      (inr (inr ⟨c, (crossingSmoothing (L'.oddOver c) (w c)).pair p⟩))
  | seam (m x y) (hx : LiesAtDart L L' v w m x) (hy : LiesAtDart L L' v w (mate m) y)
      (h : dartSide L L' x = dartSide L L' y) : CurveStep v w mate x y

/-- Seams `mate` in the hole of an interaction, with the course of the curves that bound the
regions there: the curve from an end turns back to an end, or leads from below to above. -/
structure TurningCurves (v : L.State) (w : L'.State) (mate : HoleMark L L' → HoleMark L L') where
  /-- The seams stay on the strands. -/
  stays : StaysOnStrands L L' v w mate
  mate_mate : ∀ m, IsPresentMark L L' v w m → mate (mate m) = m
  enters_mate : ∀ m, IsPresentMark L L' v w m →
    markEnters L L' (mate m) = !markEnters L L' m
  /-- The end to which the curve from an end leads below; the same end if it leads above. -/
  turn : Fin s.length → Fin s.length
  /-- The end to which the curve from an end leads above; the same end if it leads below. -/
  turn' : Fin s.length → Fin s.length
  turn_turn : Involutive turn
  turn'_turn' : Involutive turn'
  turn_eq_iff : ∀ q, turn q = q ↔ turn' q = q
  eqvGen_of_turn_eq : ∀ q, turn q = q →
    EqvGen (CurveStep L L' v w mate) (inl (inl q)) (inr (inl q))
  eqvGen_of_turn_ne : ∀ q, turn q ≠ q →
    EqvGen (CurveStep L L' v w mate) (inl (inl q)) (inl (inl (turn q))) ∧
      EqvGen (CurveStep L L' v w mate) (inr (inl q)) (inr (inl (turn' q)))
  /-- The number of closed curves. -/
  closed : ℕ
  /-- A point on a closed curve. -/
  base : Fin closed → DiskPoint L L'
  exists_eqvGen : ∀ x, (∃ q, EqvGen (CurveStep L L' v w mate) x (inl (inl q)) ∨
      EqvGen (CurveStep L L' v w mate) x (inr (inl q))) ∨
    ∃ i, EqvGen (CurveStep L L' v w mate) x (base i)
  /-- The end or the closed curve at the region of a point. -/
  region : DiskPoint L L' → Fin s.length ⊕ Fin closed
  region_step : ∀ x y, CurveStep L L' v w mate x y → region x = region y
  region_base : ∀ i, region (base i) = inr i
  region_end : ∀ q, (region (inl (inl q)) = inl q ∨ region (inl (inl q)) = inl (turn q)) ∧
    (region (inr (inl q)) = inl q ∨ region (inr (inl q)) = inl (turn' q))

/-- The curves turn back alike below and above, and each seam in the hole has at least two ends of
curves, or a closed curve. -/
structure HoleCurves (v : L.State) (w : L'.State) (mate : HoleMark L L' → HoleMark L L')
    extends TurningCurves L L' v w mate where
  turn'_eq : turn' = turn
  two_mul_card_le : 2 * (Nat.card {c // IsDisorientedIn L v c} +
    Nat.card {c // IsDisorientedIn L' w c}) ≤ Nat.card {q // turn q = q} + 2 * closed

/-- Joining the pairs of `p` and `q` of the first involution joins the elements of each pair of the
second one. -/
def IsSaddle {n : ℕ} (τ τ' : Fin n → Fin n) : Prop :=
  ∃ p q, ∀ x, τ' x = τ x ∨ (x = p ∨ x = τ p) ∧ (τ' x = q ∨ τ' x = τ q) ∨
    (x = q ∨ x = τ q) ∧ (τ' x = p ∨ τ' x = τ p)

instance {n : ℕ} (τ τ' : Fin n → Fin n) : Decidable (IsSaddle τ τ') :=
  inferInstanceAs (Decidable (∃ _ _, ∀ _, _))

namespace TurningCurves

variable {L L'} {v : L.State} {w : L'.State} {mate : HoleMark L L' → HoleMark L L'}

/-- The curves turn back alike below and above, or in two ways that differ by a saddle; then there
is one more closed curve, or two more ends of curves, than the seams need. -/
def IsMinimal (C : TurningCurves L L' v w mate) : Prop :=
  (∃ C' : HoleCurves L L' v w mate, C'.toTurningCurves = C) ∨
    IsSaddle C.turn C.turn' ∧ IsSaddle C.turn' C.turn ∧
      2 * (Nat.card {c // IsDisorientedIn L v c} + Nat.card {c // IsDisorientedIn L' w c}) + 2 ≤
        Nat.card {q // C.turn q = q} + 2 * C.closed

/-- The seams the other way up. -/
abbrev reverseSeams (mate : HoleMark L L' → HoleMark L L') (n : HoleMark L' L) : HoleMark L' L :=
  (mate n.swap).swap

theorem liesAtDart_swap {n : HoleMark L L'} {x : DiskPoint L L'} (h : LiesAtDart L L' v w n x) :
    LiesAtDart L' L w v n.swap x.swap := by
  rcases n with n | n <;> obtain ⟨h, p, rfl, hp⟩ := h <;> exact ⟨h, p, rfl, hp⟩

theorem isPresentMark_swap {n : HoleMark L L'} (h : IsPresentMark L L' v w n) :
    IsPresentMark L' L w v n.swap := by
  rcases n with n | n <;> exact h

theorem markEnters_swap (n : HoleMark L L') : markEnters L' L n.swap = !markEnters L L' n := by
  rcases n with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> rfl

theorem dartSide_swap (x : DiskPoint L L') : dartSide L' L x.swap = dartSide L L' x := by
  rcases x with (x | x) | (x | x) <;> rfl

theorem strandStep_swap {x y : DiskPoint L L'} (h : StrandStep L L' v w x y) :
    StrandStep L' L w v x.swap y.swap ∨ StrandStep L' L w v y.swap x.swap := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨c, i, rfl, rfl⟩ | ⟨c, i, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
  exacts [.inl (.arc' x), .inl (.arc x), .inl (.smooth' c i), .inl (.smooth c i), .inr (.glue q)]

theorem eqvGen_strandStep_swap {x y : DiskPoint L L'} (h : EqvGen (StrandStep L L' v w) x y) :
    EqvGen (StrandStep L' L w v) x.swap y.swap :=
  Quot.eqvGen_exact (congrArg (Quot.lift (fun x => Quot.mk (StrandStep L' L w v) x.swap)
    fun _ _ h => (strandStep_swap h).elim (Quot.sound ·) fun h => (Quot.sound h).symm)
      (Quot.eqvGen_sound h))

theorem curveStep_swap {x y : DiskPoint L L'} (h : CurveStep L L' v w mate x y) :
    CurveStep L' L w v (reverseSeams mate) x.swap y.swap := by
  cases h with
  | arc x => exact .arc' x
  | arc' x => exact .arc x
  | smooth c p h => exact .smooth' c p h
  | smooth' c p h => exact .smooth c p h
  | seam m x y hx hy h =>
    refine .seam m.swap _ _ (liesAtDart_swap hx) ?_ (by rwa [dartSide_swap, dartSide_swap])
    rw [reverseSeams, Sum.swap_swap]
    exact liesAtDart_swap hy

theorem eqvGen_curveStep_swap {x y : DiskPoint L L'} (h : EqvGen (CurveStep L L' v w mate) x y) :
    EqvGen (CurveStep L' L w v (reverseSeams mate)) x.swap y.swap :=
  Quot.eqvGen_exact (congrArg (Quot.map _ fun _ _ => curveStep_swap) (Quot.eqvGen_sound h))

/-- The surface upside down. -/
def reverse (C : TurningCurves L L' v w mate) : TurningCurves L' L w v (reverseSeams mate) where
  stays n x hx := by
    obtain ⟨y, hy, h⟩ := C.stays n.swap x.swap (liesAtDart_swap hx)
    have := eqvGen_strandStep_swap h
    rw [Sum.swap_swap] at this
    exact ⟨y.swap, liesAtDart_swap hy, this⟩
  mate_mate n hn := by
    rw [reverseSeams, reverseSeams, Sum.swap_swap, C.mate_mate _ (isPresentMark_swap hn),
      Sum.swap_swap]
  enters_mate n hn := by
    rw [reverseSeams, markEnters_swap, C.enters_mate _ (isPresentMark_swap hn), markEnters_swap,
      Bool.not_not]
  turn := C.turn'
  turn' := C.turn
  turn_turn := C.turn'_turn'
  turn'_turn' := C.turn_turn
  turn_eq_iff q := (C.turn_eq_iff q).symm
  eqvGen_of_turn_eq q hq :=
    .symm _ _ (eqvGen_curveStep_swap (C.eqvGen_of_turn_eq q ((C.turn_eq_iff q).2 hq)))
  eqvGen_of_turn_ne q hq :=
    have h := C.eqvGen_of_turn_ne q (mt (C.turn_eq_iff q).1 hq)
    ⟨eqvGen_curveStep_swap h.2, eqvGen_curveStep_swap h.1⟩
  closed := C.closed
  base i := (C.base i).swap
  exists_eqvGen x := by
    have key : ∀ {y}, EqvGen (CurveStep L L' v w mate) x.swap y →
        EqvGen (CurveStep L' L w v (reverseSeams mate)) x y.swap := fun h => by
      have := eqvGen_curveStep_swap h
      rwa [Sum.swap_swap] at this
    rcases C.exists_eqvGen x.swap with ⟨q, h | h⟩ | ⟨i, h⟩
    exacts [.inl ⟨q, .inr (key h)⟩, .inl ⟨q, .inl (key h)⟩, .inr ⟨i, key h⟩]
  region x := C.region x.swap
  region_step x y h := by
    refine C.region_step _ _ ?_
    have := curveStep_swap h
    rwa [show reverseSeams (reverseSeams mate) = mate from
      funext fun n => by rw [reverseSeams, reverseSeams, Sum.swap_swap, Sum.swap_swap]] at this
  region_base i := by rw [Sum.swap_swap, C.region_base]
  region_end q := (C.region_end q).symm

theorem natCard_turn' (C : TurningCurves L L' v w mate) :
    Nat.card {q // C.turn' q = q} = Nat.card {q // C.turn q = q} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun q => (C.turn_eq_iff q).symm)

/-- The surface upside down. -/
def _root_.FurtherTheory.HoleCurves.reverse (C : HoleCurves L L' v w mate) :
    HoleCurves L' L w v (reverseSeams mate) where
  __ := C.toTurningCurves.reverse
  turn'_eq := C.turn'_eq.symm
  two_mul_card_le := by
    rw [add_comm (Nat.card _)]
    exact C.two_mul_card_le.trans_eq (congrArg (· + 2 * C.closed) C.natCard_turn'.symm)

theorem IsMinimal.reverse {C : TurningCurves L L' v w mate} (hC : C.IsMinimal) :
    C.reverse.IsMinimal := by
  rcases hC with ⟨C, rfl⟩ | ⟨h, h', hc⟩
  · exact .inl ⟨C.reverse, rfl⟩
  · refine .inr ⟨h', h, ?_⟩
    rw [add_comm (Nat.card _)]
    exact hc.trans_eq (congrArg (· + 2 * C.closed) C.natCard_turn'.symm)

end TurningCurves

end FurtherTheory
