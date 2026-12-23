import Canon.Diagram.Basic
import Canon.Other.Proofs.Lemmas.Knot.Slots
import Canon.Published3.Diagram.AbstractLinkDiagram

/-!
# Codes of virtual link diagrams and abstract link diagrams

The codes `Canon.UnorientedDiagram` and `Canon.LinkDiagram` number the four slots at a crossing so
that the over strand lies on the odd ones and, with directions, so that the under strand enters at
the slot `0`.  An abstract link diagram numbers the ends at a crossing from any of them and labels
the over strand and the directions.  So the codes are the abstract link diagrams with the standard
numbering, and every abstract link diagram can be renumbered to be one of them.

## Main definitions

* `Published3.Links.AbstractDiagram.ofCode`, `ofOrientedCode`: a code as an abstract link diagram.
* `Published3.Links.AbstractDiagram.SameDiagram`, `SameOrientedDiagram`: two abstract link diagrams
  that differ by the numbers of crossings and ends.

## Main results

* `Published3.Links.AbstractDiagram.unorientedDiagram_agreement`: the unoriented codes.
* `Published3.Links.AbstractDiagram.linkDiagram_agreement`: the oriented codes.
* `Published3.Links.AbstractDiagram.ofOrientedCode_circles`: the diagrams without crossings.
-/

namespace Published3.Links.AbstractDiagram

/-- Two abstract link diagrams are the same up to the numbers of the crossings and of the ends at
each crossing, which may be turned. -/
def SameDiagram (P Q : AbstractLinkDiagram) : Prop :=
  P.loops = Q.loops ∧ ∃ (e : Fin P.numCrossings ≃ Fin Q.numCrossings)
    (r : Fin P.numCrossings → ZMod 4),
    (∀ c i, Q.edge (e c, i + r c) =
      (e (P.edge (c, i)).1, (P.edge (c, i)).2 + r (P.edge (c, i)).1)) ∧
    ∀ c i, Q.isOver (e c, i + r c) = P.isOver (c, i)

/-- A code of an unoriented virtual link diagram as an abstract link diagram: the over strand of a
crossing has the odd ends. -/
def ofCode (D : Canon.UnorientedDiagram) : AbstractLinkDiagram where
  numCrossings := D.numCrossings
  edge x := D.edge x
  edge_edge x := D.edge_edge x
  edge_ne x := D.edge_ne x
  isOver x := decide (x.2 = 1 ∨ x.2 = 3)
  isOver_add_one _ i := by
    have key : ∀ i : ZMod 4, decide (i + 1 = 1 ∨ i + 1 = 3) = !decide (i = 1 ∨ i = 3) := by decide
    exact key i
  loops := D.numFreeCircles

/-- The label of the end `1` determines those of the other ends at a crossing. -/
theorem isOver_eq (P : AbstractLinkDiagram) (c : Fin P.numCrossings) (i : ZMod 4) :
    P.isOver (c, i) = (decide (i = 1 ∨ i = 3) == P.isOver (c, 1)) := by
  have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) →
      ∀ j, f j = (decide (j = 1 ∨ j = 3) == f 1) := by decide
  exact key (fun j => P.isOver (c, j)) (P.isOver_add_one c) i

/-- The turn of the numbers at each crossing that gives the over strand the odd ends. -/
def shift (P : AbstractLinkDiagram) (c : Fin P.numCrossings) : ZMod 4 :=
  if P.isOver (c, 1) then 0 else 1

/-- The ends of an abstract link diagram, numbered so that the over strand has the odd ones. -/
def slotEnd (P : AbstractLinkDiagram) : Equiv.Perm (Fin P.numCrossings × ZMod 4) where
  toFun x := (x.1, x.2 + shift P x.1)
  invFun d := (d.1, d.2 - shift P d.1)
  left_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv _ := Prod.ext rfl (sub_add_cancel _ _)

/-- The code of an abstract link diagram. -/
def toCode (P : AbstractLinkDiagram) : Canon.UnorientedDiagram where
  numCrossings := P.numCrossings
  numFreeCircles := P.loops
  edge := (slotEnd P).trans ((Function.Involutive.toPerm P.edge P.edge_edge).trans (slotEnd P).symm)
  edge_edge x := by
    show (slotEnd P).symm (P.edge (slotEnd P ((slotEnd P).symm (P.edge (slotEnd P x))))) = x
    exact (congrArg (slotEnd P).symm ((congrArg P.edge ((slotEnd P).apply_symm_apply _)).trans
      (P.edge_edge _))).trans ((slotEnd P).symm_apply_apply x)
  edge_ne x h := P.edge_ne (slotEnd P x) ((Equiv.symm_apply_eq (slotEnd P)).1 h)

/-- The arcs of an abstract link diagram are the edges of its code. -/
theorem slotEnd_edge_toCode (P : AbstractLinkDiagram) (x : Fin P.numCrossings × ZMod 4) :
    slotEnd P ((toCode P).edge x) = P.edge (slotEnd P x) :=
  (slotEnd P).apply_symm_apply _

/-- The odd slots are the ends of the over strands. -/
theorem isOver_slotEnd (P : AbstractLinkDiagram) (x : Fin P.numCrossings × ZMod 4) :
    P.isOver (slotEnd P x) = decide (x.2 = 1 ∨ x.2 = 3) := by
  have key : ∀ (b : Bool) (s : ZMod 4),
      (decide (s + (if b then 0 else 1) = 1 ∨ s + (if b then 0 else 1) = 3) == b) =
        decide (s = 1 ∨ s = 3) := by decide
  exact (isOver_eq P _ _).trans (key (P.isOver (x.1, 1)) x.2)

/-- Every abstract link diagram is that of its code, up to the numbers of the ends. -/
theorem sameDiagram_ofCode_toCode (P : AbstractLinkDiagram) : SameDiagram (ofCode (toCode P)) P :=
  ⟨rfl, Equiv.refl _, shift P, fun c i => (slotEnd_edge_toCode P (c, i)).symm,
    fun c i => isOver_slotEnd P (c, i)⟩

/-- If the over strands have the odd ends, the ends keep their numbers. -/
theorem slotEnd_eq_self {P : AbstractLinkDiagram} (h : ∀ c, P.isOver (c, 1) = true)
    (x : Fin P.numCrossings × ZMod 4) : slotEnd P x = x := by
  show (x.1, x.2 + shift P x.1) = x
  rw [shift, if_pos (h x.1), add_zero]

/-- Reading a code as an abstract link diagram and back gives the code. -/
theorem toCode_ofCode (D : Canon.UnorientedDiagram) : toCode (ofCode D) = D := by
  have h : ∀ x, slotEnd (ofCode D) x = x := slotEnd_eq_self fun _ => rfl
  have he : (toCode (ofCode D)).edge = D.edge := Equiv.ext fun x =>
    (h _).symm.trans ((slotEnd_edge_toCode (ofCode D) x).trans (congrArg (ofCode D).edge (h x)))
  obtain ⟨n, k, e, h1, h2⟩ := D
  have key : ∀ (e' : Equiv.Perm (Fin n × Fin 4)) (h1' : ∀ x, e' (e' x) = x) (h2' : ∀ x, e' x ≠ x),
      e' = e → (⟨n, k, e', h1', h2'⟩ : Canon.UnorientedDiagram) = ⟨n, k, e, h1, h2⟩ := by
    rintro _ _ _ rfl
    rfl
  exact key _ _ _ he

/-- An abstract link diagram whose over strands have the odd ends is that of its code. -/
theorem ofCode_toCode {P : AbstractLinkDiagram} (h : ∀ c, P.isOver (c, 1) = true) :
    ofCode (toCode P) = P := by
  have hs : ∀ x, slotEnd P x = x := slotEnd_eq_self h
  have he : (ofCode (toCode P)).edge = P.edge := funext fun x =>
    (hs _).symm.trans ((slotEnd_edge_toCode P x).trans (congrArg P.edge (hs x)))
  have ho : (ofCode (toCode P)).isOver = P.isOver := funext fun x =>
    (isOver_slotEnd P x).symm.trans (congrArg P.isOver (hs x))
  obtain ⟨n, e, h1, h2, o, h3, k⟩ := P
  have key : ∀ (e' : Fin n × ZMod 4 → Fin n × ZMod 4) (h1' : ∀ x, e' (e' x) = x)
      (h2' : ∀ x, e' x ≠ x) (o' : Fin n × ZMod 4 → Bool) (h3' : ∀ c i, o' (c, i + 1) = !o' (c, i)),
      e' = e → o' = o →
        (⟨n, e', h1', h2', o', h3', k⟩ : AbstractLinkDiagram) = ⟨n, e, h1, h2, o, h3, k⟩ := by
    rintro _ _ _ _ _ rfl rfl
    rfl
  exact key _ _ _ _ _ he ho

/-- A turn that keeps the parity is trivial or a half turn. -/
theorem eq_zero_or_two {r : ZMod 4}
    (h : decide ((0 : ZMod 4) + r = 1 ∨ (0 : ZMod 4) + r = 3) = false) :
    r = if decide (r = 2) then 2 else 0 := by
  revert r
  decide

/-- **The unoriented codes are the abstract link diagrams**, with the ends at each crossing numbered
so that the over strand has the odd ones.  Every abstract link diagram can be numbered like this,
and two codes are isomorphic exactly when their abstract link diagrams are the same up to
numbering. -/
theorem unorientedDiagram_agreement :
    Function.Injective ofCode ∧
      (∀ P : AbstractLinkDiagram, P ∈ Set.range ofCode ↔ ∀ c, P.isOver (c, 1) = true) ∧
      (∀ P : AbstractLinkDiagram, ∃ D, SameDiagram (ofCode D) P) ∧
      ∀ D D' : Canon.UnorientedDiagram, D.IsIso D' ↔ SameDiagram (ofCode D) (ofCode D') := by
  refine ⟨Function.LeftInverse.injective toCode_ofCode,
    fun P => ⟨?_, fun h => ⟨_, ofCode_toCode h⟩⟩,
    fun P => ⟨_, sameDiagram_ofCode_toCode P⟩, fun D D' => ⟨?_, ?_⟩⟩
  · rintro ⟨D, rfl⟩ c
    rfl
  · rintro ⟨hl, e, r, he⟩
    refine ⟨hl, e, fun c => if r c then 2 else 0, fun c i => (he (c, i)).symm, fun c i => ?_⟩
    have key : ∀ (b : Bool) (i : ZMod 4),
        decide (i + (if b then 2 else 0) = 1 ∨ i + (if b then 2 else 0) = 3) =
          decide (i = 1 ∨ i = 3) := by decide
    exact key (r c) i
  · rintro ⟨hl, e, r, he, ho⟩
    have hr : ∀ c, r c = if decide (r c = 2) then 2 else 0 := fun c => eq_zero_or_two (ho c 0)
    refine ⟨hl, e, fun c => decide (r c = 2), fun x => ?_⟩
    have h1 := he x.1 x.2
    rw [hr x.1, hr ((ofCode D).edge (x.1, x.2)).1] at h1
    exact h1.symm

/-! ### Oriented diagrams -/

/-- Two oriented abstract link diagrams are the same up to the numbers of the crossings and of the
ends at each crossing, which may be turned. -/
def SameOrientedDiagram (P Q : OrientedAbstractLinkDiagram) : Prop :=
  P.loops = Q.loops ∧ ∃ (e : Fin P.numCrossings ≃ Fin Q.numCrossings)
    (r : Fin P.numCrossings → ZMod 4),
    (∀ c i, Q.edge (e c, i + r c) =
      (e (P.edge (c, i)).1, (P.edge (c, i)).2 + r (P.edge (c, i)).1)) ∧
    (∀ c i, Q.isOver (e c, i + r c) = P.isOver (c, i)) ∧
    ∀ c i, Q.out (e c, i + r c) = P.out (c, i)

/-- A code of an oriented virtual link diagram as an abstract link diagram: the over strand of a
crossing has the odd ends and the under strand arrives at the end `0`. At a positive crossing the
over strand leaves at the end `1`, at a negative one at the end `3`. -/
def ofOrientedCode (D : Canon.LinkDiagram) : OrientedAbstractLinkDiagram where
  toAbstractLinkDiagram := ofCode D.toUnorientedDiagram
  out := D.isOutgoing
  out_edge := D.isOutgoing_edge
  out_add_two c i := D.isOutgoing_opposite (c, i)

/-- The end at which the under strand arrives at a crossing. -/
def entry (P : OrientedAbstractLinkDiagram) (c : Fin P.numCrossings) : ZMod 4 :=
  if P.isOver (c, 1) then (if P.out (c, 0) then 2 else 0) else if P.out (c, 1) then 3 else 1

/-- The ends of an oriented abstract link diagram, numbered from the one at which the under strand
arrives. -/
def slotEndFrom (P : OrientedAbstractLinkDiagram) : Equiv.Perm (Fin P.numCrossings × ZMod 4) where
  toFun x := (x.1, x.2 + entry P x.1)
  invFun d := (d.1, d.2 - entry P d.1)
  left_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv _ := Prod.ext rfl (sub_add_cancel _ _)

/-- The odd slots are the ends of the over strands. -/
theorem isOver_slotEndFrom (P : OrientedAbstractLinkDiagram) (x : Fin P.numCrossings × ZMod 4) :
    P.isOver (slotEndFrom P x) = decide (x.2 = 1 ∨ x.2 = 3) := by
  have key : ∀ (b u v : Bool) (s : ZMod 4),
      (decide (s + (if b then (if u then 2 else 0) else if v then 3 else 1) = 1 ∨
        s + (if b then (if u then 2 else 0) else if v then 3 else 1) = 3) == b) =
        decide (s = 1 ∨ s = 3) := by decide
  exact (isOver_eq P.toAbstractLinkDiagram _ _).trans (key (P.isOver (x.1, 1)) _ _ x.2)

/-- The under strand arrives at its crossing at the chosen end. -/
theorem out_entry (P : OrientedAbstractLinkDiagram) (c : Fin P.numCrossings) :
    P.out (c, entry P c) = false := by
  have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 2) = !f j) → ∀ b : Bool,
      f (if b then (if f 0 then 2 else 0) else if f 1 then 3 else 1) = false := by decide
  exact key (fun j => P.out (c, j)) (P.out_add_two c) (P.isOver (c, 1))

/-- The directions at the slots of a crossing. -/
theorem out_slotEndFrom (P : OrientedAbstractLinkDiagram) (c : Fin P.numCrossings) (i : ZMod 4) :
    P.out (slotEndFrom P (c, i)) = (![false, P.out (slotEndFrom P (c, 1)), true,
      !P.out (slotEndFrom P (c, 1))] : Fin 4 → Bool) i := by
  have key : ∀ f : Fin 4 → Bool, (∀ j, f (j + 2) = !f j) → ∀ k : Fin 4, f k = false →
      ∀ i : Fin 4, f (i + k) = (![false, f (1 + k), true, !f (1 + k)] : Fin 4 → Bool) i := by decide
  exact key (fun j => P.out (c, j)) (P.out_add_two c) (entry P c) (out_entry P c) i

/-- The code of an oriented abstract link diagram. -/
def toOrientedCode (P : OrientedAbstractLinkDiagram) : Canon.LinkDiagram where
  numCrossings := P.numCrossings
  numFreeCircles := P.loops
  edge := (slotEndFrom P).trans
    ((Function.Involutive.toPerm P.edge P.edge_edge).trans (slotEndFrom P).symm)
  edge_edge x := by
    show (slotEndFrom P).symm (P.edge (slotEndFrom P ((slotEndFrom P).symm
      (P.edge (slotEndFrom P x))))) = x
    exact (congrArg (slotEndFrom P).symm
      ((congrArg P.edge ((slotEndFrom P).apply_symm_apply _)).trans (P.edge_edge _))).trans
        ((slotEndFrom P).symm_apply_apply x)
  edge_ne x h := P.edge_ne (slotEndFrom P x) ((Equiv.symm_apply_eq (slotEndFrom P)).1 h)
  isPositive c := P.out (slotEndFrom P (c, 1))
  edge_outgoing x := by
    refine (out_slotEndFrom P _ _).symm.trans
      (Eq.trans ?_ (congrArg (!·) (out_slotEndFrom P x.1 x.2)))
    exact (congrArg P.out ((slotEndFrom P).apply_symm_apply (P.edge (slotEndFrom P x)))).trans
      (P.out_edge _)

/-- The arcs of an oriented abstract link diagram are the edges of its code. -/
theorem slotEndFrom_edge_toOrientedCode (P : OrientedAbstractLinkDiagram)
    (x : Fin P.numCrossings × ZMod 4) :
    slotEndFrom P ((toOrientedCode P).edge x) = P.edge (slotEndFrom P x) :=
  (slotEndFrom P).apply_symm_apply _

/-- Every oriented abstract link diagram is that of its code, up to the numbers of the ends. -/
theorem sameOrientedDiagram_ofOrientedCode_toOrientedCode (P : OrientedAbstractLinkDiagram) :
    SameOrientedDiagram (ofOrientedCode (toOrientedCode P)) P :=
  ⟨rfl, Equiv.refl _, entry P, fun c i => (slotEndFrom_edge_toOrientedCode P (c, i)).symm,
    fun c i => isOver_slotEndFrom P (c, i), out_slotEndFrom P⟩

/-- If the over strands have the odd ends and the under strands arrive at the ends `0`, the ends
keep their numbers. -/
theorem slotEndFrom_eq_self {P : OrientedAbstractLinkDiagram}
    (h : ∀ c, P.isOver (c, 1) = true ∧ P.out (c, 0) = false) (x : Fin P.numCrossings × ZMod 4) :
    slotEndFrom P x = x := by
  show (x.1, x.2 + entry P x.1) = x
  rw [entry, if_pos (h x.1).1, (h x.1).2, if_neg Bool.false_ne_true, add_zero]

/-- Reading a code as an oriented abstract link diagram and back gives the code. -/
theorem toOrientedCode_ofOrientedCode (D : Canon.LinkDiagram) :
    toOrientedCode (ofOrientedCode D) = D := by
  have h : ∀ x, slotEndFrom (ofOrientedCode D) x = x := slotEndFrom_eq_self fun _ => ⟨rfl, rfl⟩
  have he : (toOrientedCode (ofOrientedCode D)).edge = D.edge := Equiv.ext fun x =>
    (h _).symm.trans ((slotEndFrom_edge_toOrientedCode (ofOrientedCode D) x).trans
      (congrArg (ofOrientedCode D).edge (h x)))
  have hp : (toOrientedCode (ofOrientedCode D)).isPositive = D.isPositive := funext fun c =>
    congrArg (ofOrientedCode D).out (h (c, 1))
  obtain ⟨⟨n, k, e, h1, h2⟩, p, h3⟩ := D
  have key : ∀ (e' : Equiv.Perm (Fin n × Fin 4)) (h1' : ∀ x, e' (e' x) = x) (h2' : ∀ x, e' x ≠ x)
      (p' : Fin n → Bool) (h3' : _), e' = e → p' = p →
        (⟨⟨n, k, e', h1', h2'⟩, p', h3'⟩ : Canon.LinkDiagram) = ⟨⟨n, k, e, h1, h2⟩, p, h3⟩ := by
    rintro _ _ _ _ _ rfl rfl
    rfl
  exact key _ _ _ _ _ he hp

/-- An oriented abstract link diagram with the standard numbering is that of its code. -/
theorem ofOrientedCode_toOrientedCode {P : OrientedAbstractLinkDiagram}
    (h : ∀ c, P.isOver (c, 1) = true ∧ P.out (c, 0) = false) :
    ofOrientedCode (toOrientedCode P) = P := by
  have hs : ∀ x, slotEndFrom P x = x := slotEndFrom_eq_self h
  have he : (ofOrientedCode (toOrientedCode P)).edge = P.edge := funext fun x =>
    (hs _).symm.trans ((slotEndFrom_edge_toOrientedCode P x).trans (congrArg P.edge (hs x)))
  have ho : (ofOrientedCode (toOrientedCode P)).isOver = P.isOver := funext fun x =>
    (isOver_slotEndFrom P x).symm.trans (congrArg P.isOver (hs x))
  have hd : (ofOrientedCode (toOrientedCode P)).out = P.out := funext fun x =>
    (out_slotEndFrom P x.1 x.2).symm.trans (congrArg P.out (hs x))
  obtain ⟨⟨n, e, h1, h2, o, h3, k⟩, d, h4, h5⟩ := P
  have key : ∀ (e' : Fin n × ZMod 4 → Fin n × ZMod 4) (h1' : ∀ x, e' (e' x) = x)
      (h2' : ∀ x, e' x ≠ x) (o' : Fin n × ZMod 4 → Bool) (h3' : ∀ c i, o' (c, i + 1) = !o' (c, i))
      (d' : Fin n × ZMod 4 → Bool) (h4' : ∀ x, d' (e' x) = !d' x)
      (h5' : ∀ c i, d' (c, i + 2) = !d' (c, i)), e' = e → o' = o → d' = d →
        (⟨⟨n, e', h1', h2', o', h3', k⟩, d', h4', h5'⟩ : OrientedAbstractLinkDiagram) =
          ⟨⟨n, e, h1, h2, o, h3, k⟩, d, h4, h5⟩ := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl
    rfl
  exact key _ _ _ _ _ _ _ _ he ho hd

/-- **The oriented codes are the oriented abstract link diagrams**, with the ends at each crossing
numbered so that the over strand has the odd ones and the under strand arrives at the end `0`.
Every oriented abstract link diagram can be numbered like this, and two codes are isomorphic exactly
when their abstract link diagrams are the same up to numbering. -/
theorem linkDiagram_agreement :
    Function.Injective ofOrientedCode ∧
      (∀ P : OrientedAbstractLinkDiagram, P ∈ Set.range ofOrientedCode ↔
        ∀ c, P.isOver (c, 1) = true ∧ P.out (c, 0) = false) ∧
      (∀ P : OrientedAbstractLinkDiagram, ∃ D, SameOrientedDiagram (ofOrientedCode D) P) ∧
      ∀ D D' : Canon.LinkDiagram,
        D.IsIso D' ↔ SameOrientedDiagram (ofOrientedCode D) (ofOrientedCode D') := by
  refine ⟨Function.LeftInverse.injective toOrientedCode_ofOrientedCode,
    fun P => ⟨?_, fun h => ⟨_, ofOrientedCode_toOrientedCode h⟩⟩,
    fun P => ⟨_, sameOrientedDiagram_ofOrientedCode_toOrientedCode P⟩, fun D D' => ⟨?_, ?_⟩⟩
  · rintro ⟨D, rfl⟩ c
    exact ⟨rfl, rfl⟩
  · rintro ⟨hl, e, hp, he⟩
    refine ⟨hl, e, fun _ => 0, fun c i => ?_, fun c i => ?_, fun c i => ?_⟩
    · rw [add_zero, add_zero]
      exact (he (c, i)).symm
    · rw [add_zero]
      rfl
    · rw [add_zero]
      show (![false, D'.isPositive (e c), true, !D'.isPositive (e c)] : Fin 4 → Bool) i =
        (![false, D.isPositive c, true, !D.isPositive c] : Fin 4 → Bool) i
      rw [hp c]
  · rintro ⟨hl, e, r, he, ho, hd⟩
    obtain rfl : r = fun _ => 0 := funext fun c => by
      have key : ∀ (p : Bool) (k : Fin 4), decide (0 + k = 1 ∨ 0 + k = 3) = false →
          (![false, p, true, !p] : Fin 4 → Bool) (0 + k) = false → k = 0 := by decide
      exact key (D'.isPositive (e c)) (r c) (ho c 0) (hd c 0)
    simp only [add_zero] at he hd
    exact ⟨hl, e, fun c => hd c 1, fun x => (he x.1 x.2).symm⟩

/-- Diagrams without crossings that have as many circles are equal. -/
theorem eq_of_numCrossings_eq_zero {P Q : OrientedAbstractLinkDiagram} (hP : P.numCrossings = 0)
    (hQ : Q.numCrossings = 0) (h : P.loops = Q.loops) : P = Q := by
  obtain ⟨⟨n, e, h1, h2, o, h3, k⟩, d, h4, h5⟩ := P
  obtain ⟨⟨n', e', h1', h2', o', h3', k'⟩, d', h4', h5'⟩ := Q
  obtain rfl : n = 0 := hP
  obtain rfl : n' = 0 := hQ
  obtain rfl : k = k' := h
  obtain rfl : e = e' := funext fun x => x.1.elim0
  obtain rfl : o = o' := funext fun x => x.1.elim0
  obtain rfl : d = d' := funext fun x => x.1.elim0
  rfl

/-- **The diagrams without crossings agree.** -/
theorem ofOrientedCode_circles (n : ℕ) :
    ofOrientedCode (.circles n) = OrientedAbstractLinkDiagram.circles n :=
  eq_of_numCrossings_eq_zero rfl rfl rfl

end Published3.Links.AbstractDiagram
