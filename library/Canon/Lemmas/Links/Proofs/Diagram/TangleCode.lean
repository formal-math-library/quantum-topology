/-
Oriented tangle diagrams as codes, in two versions.
-/
import Canon.Lemmas.CombinatorialMap.OrbitCount
import Canon.Lemmas.Tangle.Pieces
import Canon.Lemmas.Tangle.CutOpenCounts
import Canon.Lemmas.Tangle.PlanarResolve
import Canon.Other.Proofs.Knot.Tangle.Diagram
import Canon.Other.Proofs.Lemmas.Knot.StateCircles

/-!
# Codes of oriented tangle diagrams, in two versions

`TangleB.PD a b` is the code of a plane tangle diagram with `a` end points on the bottom line and
`b` on the top line; its four darts at a crossing are numbered counterclockwise from any of them,
and its orientations are separate data.  `Canon.VirtualTangleDiagram (a + b)` is the code of an
oriented diagram, possibly virtual, whose end points are numbered round the boundary and whose slot
`0` at every crossing is the incoming end of the lower strand.

## Main definitions

* `Published.Links.TangleCode.toVirtual`: the translation of an oriented code.
* `Published.Links.TangleCode.ofVirtual`, `Published.Links.TangleCode.ofVirtualOrientation`: the
  oriented code of a planar code with numbered end points.

## Main results

* `Published.Links.TangleCode.isPlanar_iff`: the two conditions of planarity agree.
* `Published.Links.TangleCode.isPlanar_toVirtual`, `Published.Links.TangleCode.toVirtual_ofVirtual`:
  the translations of oriented codes are exactly the planar codes.
-/

open CombinatorialMapB Canon

namespace Published.Links.TangleCode

variable {a b : ℕ}

/-! ### Planarity -/

/-- The classes under two permutations are the orbits of the group that they generate. -/
theorem numClassesUnder_eq_numOrbits {α : Type*} [Fintype α] [DecidableEq α]
    (f g : Equiv.Perm α) : numClassesUnder f g = numOrbits ({f, g} : Set (Equiv.Perm α)) := by
  rw [numClassesUnder_eq_card_quotient f.injective g.injective]
  refine (numOrbits_eq_card_of_classifier (Quotient.mk (generatedSetoid f g)) ?_
    Quotient.mk_surjective fun d d' h => ?_).symm
  · rintro h (rfl | rfl) d
    · exact Quotient.sound (.symm _ _ (.rel _ _ (Or.inl rfl)))
    · exact Quotient.sound (.symm _ _ (.rel _ _ (Or.inr rfl)))
  · have h' : Relation.EqvGen (fun x y => f x = y ∨ g x = y) d d' := Quotient.exact h
    induction h' with
    | rel x y hxy =>
      refine Setoid.symm' _ ?_
      rw [MulAction.orbitRel_apply]
      rcases hxy with rfl | rfl
      · exact ⟨⟨f, Subgroup.subset_closure (by simp)⟩, rfl⟩
      · exact ⟨⟨g, Subgroup.subset_closure (by simp)⟩, rfl⟩
    | refl x => exact Setoid.refl' _ _
    | symm x y _ ih => exact Setoid.symm' _ (ih (Quotient.sound ‹_›))
    | trans x y z _ _ ih ih' =>
      exact Setoid.trans' _ (ih (Quotient.sound ‹_›)) (ih' (Quotient.sound ‹_›))

/-- A code without planarity condition has one vertex for each crossing and one more if it has end
points. -/
theorem numOrbits_rotPerm (R : TangleB.RawPD a b) :
    numOrbits ({R.rotPerm} : Set (Equiv.Perm R.Dart)) =
      R.numCrossings + if a + b = 0 then 0 else 1 := by
  let K := {k : Option (Fin R.numCrossings) // k = none → a + b ≠ 0}
  have key := numOrbits_singleton_eq_card_of_classifier R.rotPerm (K := K)
    (fun d => ⟨Sum.elim (fun y => some y.1) (fun _ => none) d, fun h => by
      rcases d with y | p
      · exact absurd h (by simp)
      · exact (TangleB.PD.boundaryEquiv a b p).pos.ne'⟩) ?_ ?_ ?_
  · rw [key]
    split_ifs with h
    · refine (Nat.card_congr (β := Fin R.numCrossings) ?_).trans (by simp)
      exact
        { toFun := fun k => k.1.get (by
            obtain ⟨k | k, hk⟩ := k
            · exact absurd h (hk rfl)
            · rfl)
          invFun := fun c => ⟨some c, by simp⟩
          left_inv := fun k => Subtype.ext (by simp)
          right_inv := fun c => by simp }
    · refine (Nat.card_congr (Equiv.subtypeUnivEquiv fun k _ => h)).trans (by simp)
  · rintro (d | p) <;> rfl
  · rintro ⟨_ | c, hc⟩
    · exact ⟨Sum.inr ((TangleB.PD.boundaryEquiv a b).symm ⟨0, Nat.pos_of_ne_zero (hc rfl)⟩), rfl⟩
    · exact ⟨Sum.inl (c, 0), rfl⟩
  · rintro (⟨c, i⟩ | p) (⟨c', i'⟩ | p') h
    · obtain rfl : c = c' := Option.some_injective _ (congrArg Subtype.val h)
      exact (R.sameCycle_rotPerm_inl c i).symm.trans (R.sameCycle_rotPerm_inl c i')
    · exact absurd (congrArg Subtype.val h) (by simp)
    · exact absurd (congrArg Subtype.val h) (by simp)
    · exact R.sameCycle_rotPerm_inr p p'

/-- **Planarity agrees.**  If the places of a code with numbered end points are the darts of a code
with end points on two lines, edges going to arcs and turns to turns, then the one code is planar
exactly when the other is. -/
theorem isPlanar_iff {D : UnorientedVirtualTangleDiagram (a + b)} {R : TangleB.RawPD a b}
    (hn : D.numCrossings = R.numCrossings)
    (f : (Fin D.numCrossings × Fin 4) ⊕ Fin (a + b) ≃ R.Dart)
    (he : ∀ x, f (D.edge x) = R.edge (f x)) (hr : ∀ x, f (D.turn x) = R.rotPerm (f x)) :
    D.IsPlanar ↔ R.IsPlanar := by
  let τ : Equiv.Perm ((Fin D.numCrossings × Fin 4) ⊕ Fin (a + b)) := f.symm.permCongr R.rotPerm
  have hτ : D.turn = τ := funext fun x => (f.symm_apply_eq.2 (hr x).symm).symm
  have hε : D.edge = f.symm.permCongr R.edgePerm :=
    Equiv.ext fun x => (f.symm_apply_eq.2 (he x).symm).symm
  have h1 : D.numFaces = numOrbits ({R.rotPerm * R.edgePerm} : Set (Equiv.Perm R.Dart)) := by
    have hf : (fun x => D.turn (D.edge x)) = f.symm.permCongr (R.rotPerm * R.edgePerm) := by
      rw [hτ, hε]
      funext x
      simp [τ]
    refine (congrArg₂ numClassesUnder hf rfl).trans
      ((numClassesUnder_eq_numOrbits (f.symm.permCongr (R.rotPerm * R.edgePerm)) 1).trans ?_)
    rw [Set.pair_comm, numOrbits, Subgroup.closure_insert_one, ← numOrbits, ← Set.image_singleton,
      numOrbits_image_permCongr]
  have h2 : numClassesUnder D.edge D.turn =
      numOrbits ({R.rotPerm, R.edgePerm} : Set (Equiv.Perm R.Dart)) := by
    rw [hτ, numClassesUnder_eq_numOrbits, hε, Set.pair_comm, ← Set.image_pair,
      numOrbits_image_permCongr]
  have h3 := card_eq_two_mul_numOrbits (α := R.edgePerm) R.edge_edge R.edge_ne
  have h4 : Fintype.card R.Dart = 4 * D.numCrossings + (a + b) := by
    rw [hn]
    simp [mul_comm]
  rw [R.isPlanar_iff_euler, numOrbits_rotPerm, UnorientedVirtualTangleDiagram.IsPlanar, h1, h2]
  split_ifs <;> omega

/-! ### The translation -/

/-- The rotation of `Fin N` undoes a step back. -/
theorem finRotate_sub_one {N : ℕ} (i : Fin N) (h : (i + (N - 1)) % N < N) :
    finRotate N ⟨(i + (N - 1)) % N, h⟩ = i := by
  cases N with
  | zero => exact i.elim0
  | succ N =>
    refine Fin.ext ?_
    rw [finRotate_apply, Fin.val_add]
    have hi : (i : ℕ) + N + 1 = i + (N + 1) := rfl
    simp [hi, Nat.mod_eq_of_lt i.2]

/-- The places of a code with `n` crossings and `a + b` numbered end points as the darts of a code
with end points on two lines: the slot `s` of the crossing `c` is the dart at position `r c + s`,
and the end points are numbered round the boundary of the strip. -/
def dart (a b : ℕ) {n : ℕ} (r : Fin n → ZMod 4) :
    (Fin n × Fin 4) ⊕ Fin (a + b) ≃ (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b) :=
  Equiv.sumCongr
    { toFun := fun x => (x.1, r x.1 + (ZMod.finEquiv 4) x.2)
      invFun := fun d => (d.1, (ZMod.finEquiv 4).symm (d.2 - r d.1))
      left_inv := fun x => by simp
      right_inv := fun d => by simp }
    (TangleB.PD.boundaryEquiv a b).symm

/-- Turns about the vertices correspond. -/
theorem dart_turn (D : UnorientedVirtualTangleDiagram (a + b)) (r : Fin D.numCrossings → ZMod 4)
    (x : (Fin D.numCrossings × Fin 4) ⊕ Fin (a + b)) :
    dart a b r (D.turn x) = TangleB.PD.rotPerm D.numCrossings a b (dart a b r x) := by
  rcases x with ⟨c, s⟩ | i
  · have h4 : ∀ i : Fin 4, finRotate 4 i = i + 1 := by decide
    refine congrArg (fun j => Sum.inl (c, j)) (Eq.trans ?_ (h4 _).symm)
    exact (congrArg (r c + ·) (map_add (ZMod.finEquiv 4) s 1)).trans (add_assoc _ _ _).symm
  · refine congrArg (fun j => Sum.inr ((TangleB.PD.boundaryEquiv a b).symm j)) ?_
    exact Eq.trans ((Equiv.eq_symm_apply _).2 (finRotate_sub_one i _))
      (congrArg (finRotate (a + b)).symm (Equiv.apply_symm_apply _ i).symm)

section Translation

variable (T : TangleB.PD a b) (o : T.Orientation)

/-- Whether a crossing of an oriented code is positive. -/
def isPositiveAt (c : T.Crossing) : Bool :=
  (o.out (Sum.inl (c, 0)) == o.out (Sum.inl (c, 1))) != T.oddOver c

/-- The position of the dart at which the lower strand runs into a crossing. -/
def underInPos (c : T.Crossing) : ZMod 4 :=
  bif T.oddOver c then (bif o.out (Sum.inl (c, 0)) then 2 else 0)
  else (bif o.out (Sum.inl (c, 1)) then 3 else 1)

/-- The places of the translated code as the darts of the code: the slot `0` of a crossing is the
incoming end of the lower strand. -/
def place : (Fin T.numCrossings × Fin 4) ⊕ Fin (a + b) ≃ T.Dart := dart a b (underInPos T o)

/-- The directions and the positions of the darts `0` and `1` decide all four directions. -/
theorem out_eq (c : T.Crossing) (i : ZMod 4) :
    o.out (Sum.inl (c, i)) = if i = 0 then o.out (Sum.inl (c, 0))
      else if i = 1 then o.out (Sum.inl (c, 1))
      else if i = 2 then !o.out (Sum.inl (c, 0)) else !o.out (Sum.inl (c, 1)) := by
  have h2 : o.out (Sum.inl (c, 2)) = !o.out (Sum.inl (c, 0)) := o.out_opp (c, 0)
  have h3 : o.out (Sum.inl (c, 3)) = !o.out (Sum.inl (c, 1)) := o.out_opp (c, 1)
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases hi with rfl | rfl | rfl | rfl
  · rw [if_pos rfl]
  · rw [if_neg (by decide), if_pos rfl]
  · rw [h2, if_neg (by decide), if_neg (by decide), if_pos rfl]
  · rw [h3, if_neg (by decide), if_neg (by decide), if_neg (by decide)]

/-- The directions at the places of the translated code. -/
theorem out_place (x : (Fin T.numCrossings × Fin 4) ⊕ Fin (a + b)) :
    o.out (place T o x) = Sum.elim
      (fun y : Fin T.numCrossings × Fin 4 =>
        ![false, isPositiveAt T o y.1, true, !isPositiveAt T o y.1] y.2)
      (fun i => o.out (Sum.inr ((TangleB.PD.boundaryEquiv a b).symm i))) x := by
  rcases x with ⟨c, s⟩ | i
  · change o.out (Sum.inl (c, underInPos T o c + (ZMod.finEquiv 4) s)) = _
    rw [out_eq]
    have key : ∀ (b a₀ a₁ : Bool) (t : Fin 4) (i : ZMod 4),
        i = (bif b then (bif a₀ then (2 : ZMod 4) else 0) else (bif a₁ then 3 else 1)) +
          (ZMod.finEquiv 4) t →
        (if i = 0 then a₀ else if i = 1 then a₁ else if i = 2 then !a₀ else !a₁) =
          ![false, (a₀ == a₁) != b, true, !((a₀ == a₁) != b)] t := by decide
    exact key _ _ _ s _ rfl
  · rfl

/-- An oriented code with end points on two lines as a code with a sign at every crossing and a
direction at every numbered end point. -/
def toVirtual : VirtualTangleDiagram (a + b) where
  numCrossings := T.numCrossings
  numFreeCircles := T.loops
  edge := (place T o).trans (T.edgePerm.trans (place T o).symm)
  edge_edge x := show (place T o).symm
      (T.edge (place T o ((place T o).symm (T.edge (place T o x))))) = x by
    rw [Equiv.apply_symm_apply, T.edge_edge, Equiv.symm_apply_apply]
  edge_ne x h := T.edge_ne (place T o x) ((place T o).symm_apply_eq.1 h)
  isPositive := isPositiveAt T o
  isInward i := o.out (Sum.inr ((TangleB.PD.boundaryEquiv a b).symm i))
  edge_outgoing x := by
    rw [← out_place, ← out_place]
    show o.out (place T o ((place T o).symm (T.edge (place T o x)))) = _
    rw [Equiv.apply_symm_apply, o.out_edge]

/-- The edges of the translated code are the arcs of the code. -/
theorem place_edge (x : (Fin T.numCrossings × Fin 4) ⊕ Fin (a + b)) :
    place T o ((toVirtual T o).edge x) = T.edge (place T o x) :=
  (place T o).apply_symm_apply _

/-- The translated code is planar. -/
theorem isPlanar_toVirtual : (toVirtual T o).IsPlanar :=
  (isPlanar_iff (R := T.toRaw) rfl (place T o) (place_edge T o) (dart_turn _ _)).2 T.isPlanar_toRaw

end Translation

section Back

variable (D : VirtualTangleDiagram (a + b))

/-- The code with end points on two lines of a code with numbered end points, without regard to
planarity. -/
def ofVirtualRaw : TangleB.RawPD a b where
  numCrossings := D.numCrossings
  edge d := dart a b 0 (D.edge ((dart a b 0).symm d))
  edge_edge d := by rw [Equiv.symm_apply_apply, D.edge_edge, Equiv.apply_symm_apply]
  edge_ne d h := D.edge_ne ((dart a b 0).symm d) ((dart a b 0).eq_symm_apply.2 h)
  oddOver _ := true
  loops := D.numFreeCircles

variable {D} (h : D.IsPlanar)

include h in
/-- The code with end points on two lines of a planar code is planar. -/
theorem isPlanar_ofVirtualRaw : (ofVirtualRaw D).IsPlanar :=
  (isPlanar_iff (R := ofVirtualRaw D) rfl (dart a b 0)
    (fun x => congrArg (fun y => dart a b 0 (D.edge y)) ((dart a b 0).symm_apply_apply x).symm)
    (dart_turn _ _)).1 h

/-- A planar code with numbered end points as a code with end points on two lines. -/
def ofVirtual : TangleB.PD a b := (ofVirtualRaw D).toPD (isPlanar_ofVirtualRaw h)

/-- The directions of a planar code with numbered end points; the circles without crossings get
one fixed direction. -/
def ofVirtualOrientation : (ofVirtual h).Orientation where
  out d := Sum.elim (fun y : Fin D.numCrossings × Fin 4 =>
    ![false, D.isPositive y.1, true, !D.isPositive y.1] y.2) D.isInward ((dart a b 0).symm d)
  out_edge d := by
    refine Eq.trans ?_ (D.edge_outgoing ((dart a b 0).symm d))
    exact congrArg (Sum.elim _ _) ((dart a b 0).symm_apply_apply _)
  out_opp x := by
    have key : ∀ (p : Bool) (i : ZMod 4),
        (![false, p, true, !p] : Fin 4 → Bool) ((ZMod.finEquiv 4).symm (i + 2 - 0)) =
          !(![false, p, true, !p] : Fin 4 → Bool) ((ZMod.finEquiv 4).symm (i - 0)) := by decide
    exact key _ x.2
  loopDir _ := true

/-- Every planar code with numbered end points is the translation of an oriented code with end
points on two lines. -/
theorem toVirtual_ofVirtual : toVirtual (ofVirtual h) (ofVirtualOrientation h) = D := by
  have he : (toVirtual (ofVirtual h) (ofVirtualOrientation h)).edge = D.edge :=
    Equiv.ext fun x => ((dart a b 0).symm_apply_apply _).trans
      (congrArg D.edge ((dart a b 0).symm_apply_apply x))
  have hp : (toVirtual (ofVirtual h) (ofVirtualOrientation h)).isPositive = D.isPositive :=
    funext fun c => by
      have key : ∀ p : Bool, (((![false, p, true, !p] : Fin 4 → Bool)
          ((ZMod.finEquiv 4).symm (0 - 0)) == (![false, p, true, !p] : Fin 4 → Bool)
            ((ZMod.finEquiv 4).symm (1 - 0))) != true) = p := by decide
      exact key _
  have hq : (toVirtual (ofVirtual h) (ofVirtualOrientation h)).isInward = D.isInward :=
    funext fun i => congrArg D.isInward (Equiv.apply_symm_apply _ i)
  have key : ∀ (n k : ℕ) (e e' : Equiv.Perm ((Fin n × Fin 4) ⊕ Fin (a + b))) (h₁ h₁' h₂ h₂')
      (p p' : Fin n → Bool) (q q' : Fin (a + b) → Bool) (h₃ h₃'), e = e' → p = p' → q = q' →
      (⟨⟨n, k, e, h₁, h₂⟩, p, q, h₃⟩ : VirtualTangleDiagram (a + b)) =
        ⟨⟨n, k, e', h₁', h₂'⟩, p', q', h₃'⟩ := by
    rintro n k e _ h₁ h₁' h₂ h₂' p _ q _ h₃ h₃' rfl rfl rfl
    rfl
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ he hp hq

end Back

end Published.Links.TangleCode
