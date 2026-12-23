/-
Images of marked codes under turns of the disc.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Value
import Canon.Lemmas.Diagram.ResolveCommute
import Canon.Lemmas.Diagram.ResolveOriented

/-!
# Images of marked codes under turns of the disc

A turning of a marked code onto another matches the crossings, keeps or reflects the cyclic order
at each of them, with over and under exchanged away from the circle in the second case, keeps or
reverses the strands other than the circle, and carries the marked crossings to marked crossings.
Turnings compose and can be inverted.  They are compatible with switches, smoothings and
prescribed over strands, and two images of one code under turnings of one kind act as one
functional on outsides.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.Turning`: turnings, with their map of darts
  `LinkPoly.Mutation.MarkedCode.Turning.dart`.
* `LinkPoly.Mutation.MarkedCode.Turning.switchAt`, `LinkPoly.Mutation.MarkedCode.Turning.smoothAt`,
  `LinkPoly.Mutation.MarkedCode.Turning.setOver`, `LinkPoly.Mutation.MarkedCode.Turning.glue`: the
  induced turnings.

## Main statements

* `LinkPoly.Mutation.MarkedCode.Turning.value_eq`: two images of one code have one value against
  every outside.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent

/-- The place at a crossing after a turn: counted backwards if the plane is reflected. -/
def turnPlace (m : Bool) (i : ZMod 4) : ZMod 4 :=
  if m then -i else i

/-- The place after two turns. -/
theorem turnPlace_turnPlace (m m' : Bool) (i : ZMod 4) :
    turnPlace m' (turnPlace m i) = turnPlace (m ^^ m') i := by
  cases m <;> cases m' <;> simp [turnPlace]

/-- The turn of a sum of places. -/
theorem turnPlace_add (m : Bool) (i j : ZMod 4) :
    turnPlace m (i + j) = turnPlace m i + turnPlace m j := by
  cases m <;> simp [turnPlace, add_comm]

/-- Turning a place twice. -/
@[simp]
theorem turnPlace_self (m : Bool) (i : ZMod 4) : turnPlace m (turnPlace m i) = i := by
  cases m <;> simp [turnPlace]

/-- The turn of the place `0`. -/
@[simp]
theorem turnPlace_zero (m : Bool) : turnPlace m 0 = 0 := by
  cases m <;> simp [turnPlace]

namespace MarkedCode

variable {N : ℕ} [NeZero N]

/-- A turning of the marked code `T` onto `T'`: the plane is reflected if `m`, the strands other
than the circle are reversed if `v`, and the marked crossing `p` of `T'` comes from the marked
crossing `π p` of `T`. -/
structure Turning (T T' : MarkedCode N) (m v : Bool) (π : ZMod N → ZMod N) where
  /-- The crossing from a crossing. -/
  cross : T.code.Crossing ≃ T'.code.Crossing
  /-- The rotation of the places at a crossing. -/
  shift : T.code.Crossing → ZMod 4
  /-- The marked crossings correspond. -/
  cross_mark : ∀ p, cross (T.mark (π p)) = T'.mark p
  /-- The inward darts of marked crossings stay inward. -/
  shift_mark : ∀ p, shift (T.mark p) = 0
  /-- Arcs go to arcs. -/
  edge_eq : ∀ d, T'.code.edge (cross d.1, turnPlace m d.2 + shift d.1) =
    (cross (T.code.edge d).1, turnPlace m (T.code.edge d).2 + shift (T.code.edge d).1)
  /-- Crossings keep their sides. -/
  inner_eq : ∀ c, ¬ T.IsMarked c → T'.inner (cross c) = T.inner c
  /-- A reflection exchanges over and under away from the circle. -/
  isOver_eq : ∀ d, T'.code.isOver (cross d.1, turnPlace m d.2 + shift d.1) =
    (T.code.isOver d != (m && decide (¬ T.IsMarked d.1)))
  /-- The directions. -/
  out_eq : ∀ d, T'.ori.out (cross d.1, turnPlace m d.2 + shift d.1) =
    (T.ori.out d != (if T.region d = none then m else v))
  /-- The circles without crossings. -/
  loops_eq : T'.code.loops = T.code.loops

namespace Turning

variable {T T' T'' : MarkedCode N} {m v m' v' : Bool} {π π' : ZMod N → ZMod N}

section Maps

variable (h : Turning T T' m v π)

/-- The map of darts of a turning. -/
def dart : T.code.Dart ≃ T'.code.Dart where
  toFun d := (h.cross d.1, turnPlace m d.2 + h.shift d.1)
  invFun d := (h.cross.symm d.1, turnPlace m (d.2 - h.shift (h.cross.symm d.1)))
  left_inv d := by simp
  right_inv d := by simp

/-- The crossing of the image of a dart. -/
@[simp]
theorem dart_fst (d : T.code.Dart) : (h.dart d).1 = h.cross d.1 :=
  rfl

/-- Arcs go to arcs. -/
theorem edge_dart (d : T.code.Dart) : T'.code.edge (h.dart d) = h.dart (T.code.edge d) :=
  h.edge_eq d

/-- Passages go to passages. -/
theorem opp_dart (d : T.code.Dart) : T'.code.opp (h.dart d) = h.dart (T.code.opp d) := by
  refine Prod.ext rfl ?_
  show turnPlace m d.2 + h.shift d.1 + 2 = turnPlace m (d.2 + 2) + h.shift d.1
  rw [turnPlace_add, show turnPlace m 2 = 2 by cases m <;> rfl]
  abel

/-- The image of a dart at a marked crossing. -/
theorem dart_mark (p : ZMod N) (i : ZMod 4) :
    h.dart (T.mark (π p), i) = (T'.mark p, turnPlace m i) :=
  Prod.ext (h.cross_mark p)
    (show turnPlace m i + h.shift (T.mark (π p)) = _ by rw [h.shift_mark, add_zero])

/-- The inward dart of a marked crossing. -/
theorem dart_mark_zero (p : ZMod N) : h.dart (T.mark (π p), 0) = (T'.mark p, 0) := by
  rw [h.dart_mark, turnPlace_zero]

include h in
/-- Different marks come from different marks. -/
theorem injective_map : Function.Injective π := fun p q e =>
  T'.mark_injective (by rw [← h.cross_mark, ← h.cross_mark, e])

include h in
/-- Every mark is met. -/
theorem surjective_map : Function.Surjective π :=
  Finite.injective_iff_surjective.1 h.injective_map

/-- Marked crossings correspond. -/
theorem isMarked_cross (c : T.code.Crossing) : T'.IsMarked (h.cross c) ↔ T.IsMarked c := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨π p, h.cross.injective ((h.cross_mark p).trans hp)⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨p, rfl⟩ := h.surjective_map q
    exact ⟨p, (h.cross_mark p).symm⟩

/-- The sides correspond. -/
theorem onSide_cross (b : Bool) (c : T.code.Crossing) :
    T'.OnSide b (h.cross c) ↔ T.OnSide b c := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ¬ T.IsMarked c := fun e => h1 ((h.isMarked_cross c).2 e)
    exact ⟨h1', by rw [← h2, h.inner_eq c h1']⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun e => h1 ((h.isMarked_cross c).1 e), by rw [h.inner_eq c h1, h2]⟩

/-- Regions correspond. -/
theorem region_dart (d : T.code.Dart) : T'.region (h.dart d) = T.region d := by
  obtain ⟨c, i⟩ := d
  by_cases hm : T.IsMarked c
  · obtain ⟨q, rfl⟩ := hm
    obtain ⟨p, rfl⟩ := h.surjective_map q
    rw [h.dart_mark, T'.region_mark, T.region_mark]
    have key : ∀ (m : Bool) (i : ZMod 4),
        (if turnPlace m i = 0 then some true else if turnPlace m i = 2 then some false else none) =
          (if i = 0 then some true else if i = 2 then some false else none : Option Bool) := by
      decide
    exact key m i
  · rw [T.region_of_not_isMarked (d := (c, i)) hm,
      T'.region_of_not_isMarked (d := h.dart (c, i)) (fun e => hm ((h.isMarked_cross c).1 e))]
    exact congrArg some (h.inner_eq c hm)

include h in
/-- The directions at the marked crossings. -/
theorem dir_eq (p : ZMod N) : T'.dir p = (T.dir (π p) != v) := by
  have e := h.out_eq (T.mark (π p), 0)
  rw [T.region_mark] at e
  have ed := h.dart_mark_zero p
  simp only [dart, Equiv.coe_fn_mk] at ed
  rw [ed] at e
  exact e.trans rfl

/-- The image of the turned place. -/
theorem place_eq (c : T.code.Crossing) (j : ZMod 4) :
    (h.cross c, j) = (h.cross c, turnPlace m (turnPlace m (j - h.shift c)) + h.shift c) := by
  rw [turnPlace_self, sub_add_cancel]

/-- Turnings keep the signs of the crossings away from the circle. -/
theorem sign_cross {c : T.code.Crossing} (hc : ¬ T.IsMarked c) :
    T'.code.sign T'.ori (h.cross c) = T.code.sign T.ori c := by
  have hr : ∀ i, T.region (c, i) ≠ none := fun i => by
    rw [T.region_of_not_isMarked (d := (c, i)) hc]; simp
  have ho : ∀ j, T'.ori.out (h.cross c, j) =
      (T.ori.out (c, turnPlace m (j - h.shift c)) != v) := fun j => by
    rw [h.place_eq c j, h.out_eq (c, _), if_neg (hr _)]
  have hv : T'.code.oddOver (h.cross c) =
      (T.code.isOver (c, turnPlace m (1 - h.shift c)) != m) := by
    show T'.code.isOver (h.cross c, 1) = _
    rw [h.place_eq c 1, h.isOver_eq (c, _)]
    simp [hc]
  have hoT : ∀ i, T.ori.out (c, i) =
      if i = 0 then T.ori.out (c, 0) else if i = 1 then T.ori.out (c, 1)
      else if i = 2 then !T.ori.out (c, 0) else !T.ori.out (c, 1) := fun i => by
    have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases key i with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · exact T.ori.out_opp (c, 0)
    · exact T.ori.out_opp (c, 1)
  have key : ∀ (a b o m v : Bool) (r : ZMod 4),
      let f : ZMod 4 → Bool := fun i =>
        if i = 0 then a else if i = 1 then b else if i = 2 then !a else !b
      (((f (turnPlace m (0 - r)) != v) == (f (turnPlace m (1 - r)) != v)) !=
          ((decide (turnPlace m (1 - r) = 1 ∨ turnPlace m (1 - r) = 3) == o) != m)) =
        ((a == b) != o) := by decide
  have := key (T.ori.out (c, 0)) (T.ori.out (c, 1)) (T.code.oddOver c) m v (h.shift c)
  simp only at this
  unfold PD.sign
  rw [ho 0, ho 1, hv, T.code.isOver_eq c, hoT (turnPlace m (0 - h.shift c)),
    hoT (turnPlace m (1 - h.shift c)), this]

/-- Turnings keep the smoothings that respect the directions. -/
theorem orientedState_cross {c : T.code.Crossing} (hc : ¬ T.IsMarked c) :
    T'.code.orientedState T'.ori (h.cross c) = T.code.orientedState T.ori c := by
  have key : ∀ p q p' q' : Bool, (if (p' != q') = true then (1 : ℤ) else -1) =
      (if (p != q) = true then (1 : ℤ) else -1) → (p' == q') = (p == q) := by decide
  rw [PD.orientedState_apply, PD.orientedState_apply]
  exact key _ _ _ _ (h.sign_cross hc)

/-- Turnings carry smoothings of crossings away from the circle to smoothings. -/
theorem smooth_dart (b : Bool) {d : T.code.Dart} (hd : ¬ T.IsMarked d.1) :
    T'.code.smooth (fun _ => b) (h.dart d) = h.dart (T.code.smooth (fun _ => b) d) := by
  have ho : T'.code.isOver (h.dart d) = (T.code.isOver d != m) := by
    show T'.code.isOver (h.cross d.1, _) = _
    rw [h.isOver_eq d]
    simp [hd]
  unfold PD.smooth
  rw [ho]
  have key : ∀ (o b m : Bool) (i r : ZMod 4),
      (if (o != m) = b then turnPlace m i + r + 1 else turnPlace m i + r - 1) =
        turnPlace m (if o = b then i + 1 else i - 1) + r := by decide
  have := key (T.code.isOver d) b m d.2 (h.shift d.1)
  split_ifs at this ⊢ <;> exact Prod.ext rfl this

/-- The composite of two turnings. -/
def trans (h' : Turning T' T'' m' v' π') :
    Turning T T'' (m ^^ m') (v ^^ v') (fun p => π (π' p)) where
  cross := h.cross.trans h'.cross
  shift c := turnPlace m' (h.shift c) + h'.shift (h.cross c)
  cross_mark p := by simp [h.cross_mark, h'.cross_mark]
  shift_mark q := by
    obtain ⟨p, rfl⟩ := h.surjective_map q
    simp [h.shift_mark, h.cross_mark, h'.shift_mark]
  edge_eq d := by
    have e := h'.edge_dart (h.dart d)
    rw [h.edge_dart] at e
    simpa [dart, turnPlace_add, turnPlace_turnPlace, add_assoc] using e
  inner_eq c hc := by
    show T''.inner (h'.cross (h.cross c)) = T.inner c
    rw [h'.inner_eq _ (fun e => hc ((h.isMarked_cross c).1 e)), h.inner_eq c hc]
  isOver_eq d := by
    have e := h'.isOver_eq (h.dart d)
    simp only [dart, Equiv.coe_fn_mk, h.isOver_eq d, turnPlace_add, turnPlace_turnPlace,
      h.isMarked_cross, add_assoc] at e
    refine e.trans ?_
    cases T.code.isOver d <;> cases m <;> cases m' <;> cases decide (¬ T.IsMarked d.1) <;> rfl
  out_eq d := by
    have e := h'.out_eq (h.dart d)
    rw [h.region_dart d] at e
    simp only [dart, Equiv.coe_fn_mk, h.out_eq d, turnPlace_add, turnPlace_turnPlace,
      add_assoc] at e
    refine e.trans ?_
    by_cases hn : T.region d = none <;> simp only [hn, if_true, if_false] <;>
      cases T.ori.out d <;> cases m <;> cases m' <;> cases v <;> cases v' <;> rfl
  loops_eq := h'.loops_eq.trans h.loops_eq

/-- The inverse turning, for an inverse `π'` of the map of the marks. -/
def symm (hπ : ∀ p, π (π' p) = p) : Turning T' T m v π' where
  cross := h.cross.symm
  shift c := -turnPlace m (h.shift (h.cross.symm c))
  cross_mark p := by rw [Equiv.symm_apply_eq, ← h.cross_mark, hπ]
  shift_mark p := by
    rw [← h.cross_mark, Equiv.symm_apply_apply, h.shift_mark, turnPlace_zero, neg_zero]
  edge_eq d := by
    obtain ⟨x, rfl⟩ := h.dart.surjective d
    rw [h.edge_dart]
    simp [dart, turnPlace_add]
  inner_eq c hc := by
    obtain ⟨x, rfl⟩ := h.cross.surjective c
    rw [Equiv.symm_apply_apply]
    exact (h.inner_eq x fun e => hc ((h.isMarked_cross x).2 e)).symm
  isOver_eq d := by
    obtain ⟨x, rfl⟩ := h.dart.surjective d
    simp only [dart_fst, h.isMarked_cross]
    rw [show T'.code.isOver (h.dart x) =
      (T.code.isOver x != (m && decide (¬ T.IsMarked x.1))) from h.isOver_eq x]
    simp [dart, turnPlace_add]
  out_eq d := by
    obtain ⟨x, rfl⟩ := h.dart.surjective d
    rw [show T'.ori.out (h.dart x) = (T.ori.out x != (if T.region x = none then m else v)) from
      h.out_eq x, h.region_dart x]
    simp [dart, turnPlace_add]
  loops_eq := h.loops_eq.symm

/-- The same turning under other names of its parameters. -/
def copy (hm : m = m') (hv : v = v') (hπ : π = π') :
    Turning T T' m' v' π' where
  cross := h.cross
  shift := h.shift
  cross_mark := hπ ▸ h.cross_mark
  shift_mark := h.shift_mark
  edge_eq := hm ▸ h.edge_eq
  inner_eq := h.inner_eq
  isOver_eq := hm ▸ h.isOver_eq
  out_eq := hm ▸ hv ▸ h.out_eq
  loops_eq := h.loops_eq

/-- The turning of switched codes. -/
def switchAt (c : T.code.Crossing) (hc : ¬ T.IsMarked c)
    (hc' : ¬ T'.IsMarked (h.cross c)) :
    Turning (T.switchAt c hc) (T'.switchAt (h.cross c) hc') m v π where
  cross := h.cross
  shift := h.shift
  cross_mark := h.cross_mark
  shift_mark := h.shift_mark
  edge_eq := h.edge_eq
  inner_eq := h.inner_eq
  isOver_eq d := by
    show (if h.cross d.1 = h.cross c then
        !T'.code.isOver (h.cross d.1, turnPlace m d.2 + h.shift d.1)
      else T'.code.isOver (h.cross d.1, turnPlace m d.2 + h.shift d.1)) =
      ((if d.1 = c then !T.code.isOver d else T.code.isOver d) !=
        (m && decide (¬ T.IsMarked d.1)))
    rw [h.isOver_eq d]
    by_cases hd : d.1 = c
    · rw [if_pos (congrArg h.cross hd), if_pos hd]
      cases T.code.isOver d <;> cases (m && decide (¬ T.IsMarked d.1)) <;> rfl
    · rw [if_neg (fun e => hd (h.cross.injective e)), if_neg hd]
  out_eq := h.out_eq
  loops_eq := h.loops_eq

/-- The over strands that correspond to prescribed ones under a turning. -/
def overImage (o : T.code.Crossing → Bool) (x : T'.code.Crossing) : Bool :=
  o (h.cross.symm x) !=
    (m != decide (h.shift (h.cross.symm x) = 1 ∨ h.shift (h.cross.symm x) = 3))

/-- The turning of codes with prescribed over strands. -/
def setOver (b : Bool) (o : T.code.Crossing → Bool) :
    Turning (T.setOver b o) (T'.setOver b (h.overImage o)) m v π where
  cross := h.cross
  shift := h.shift
  cross_mark := h.cross_mark
  shift_mark := h.shift_mark
  edge_eq := h.edge_eq
  inner_eq := h.inner_eq
  isOver_eq d := by
    show T'.overOf b (h.overImage o) (h.cross d.1, turnPlace m d.2 + h.shift d.1) =
      (T.overOf b o d != (m && decide (¬ T.IsMarked d.1)))
    unfold overOf overImage
    by_cases hd : T.OnSide b d.1
    · rw [if_pos ((h.onSide_cross b d.1).2 hd), if_pos hd, Equiv.symm_apply_apply]
      have key : ∀ (o m : Bool) (i r : ZMod 4),
          (decide (turnPlace m i + r = 1 ∨ turnPlace m i + r = 3) ==
              (o != (m != decide (r = 1 ∨ r = 3)))) =
            ((decide (i = 1 ∨ i = 3) == o) != m) := by decide
      rw [key (o d.1) m d.2 (h.shift d.1)]
      simp [hd.1]
    · rw [if_neg (fun e => hd ((h.onSide_cross b d.1).1 e)), if_neg hd]
      exact h.isOver_eq d
  out_eq := h.out_eq
  loops_eq := h.loops_eq

/-- The image of a dart of a smoothing. -/
theorem resolveDart_skipEquiv (c : T.code.Crossing) (b b' : Bool)
    (x : (T.code.resolve c b).Dart) :
    T'.code.resolveDart (h.cross c) b'
        (PD.skipEquiv h.cross c x.1, turnPlace m x.2 + h.shift (PD.skip c x.1)) =
      h.dart (T.code.resolveDart c b x) :=
  Prod.ext (PD.skip_skipEquiv h.cross c x.1) rfl

/-- A turning carries the arcs of a smoothing to those of the smoothing of the image. -/
theorem resolveEdge_dart {c : T.code.Crossing} (hc : ¬ T.IsMarked c) (b : Bool)
    {d : T.code.Dart} (hd : d.1 ≠ c) :
    T'.code.resolveEdge (h.cross c) b (h.dart d) = h.dart (T.code.resolveEdge c b d) := by
  obtain ⟨_, e⟩ := resolveEdge_map (D := T.code) (D' := T'.code) (R := fun _ => True)
    (fun d _ => h.dart d) (c := c) (c' := h.cross c) (b := b) (fun _ _ => trivial)
    (fun d _ => (h.edge_dart d).symm) (fun _ _ => trivial)
    (fun d _ => h.cross.apply_eq_iff_eq)
    (fun d hd => (h.smooth_dart b (by rw [hd]; exact hc)).symm) d trivial hd
  exact e.symm

/-- A turning keeps the number of circles closed up by a smoothing. -/
theorem resolveLoops_cross {c : T.code.Crossing} (hc : ¬ T.IsMarked c) (b : Bool) :
    T'.code.resolveLoops (h.cross c) b = T.code.resolveLoops c b := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := T.code.smooth_zero_two_ne (fun _ => b) c
  have hs := fun i => h.smooth_dart b (d := (c, i)) hc
  rw [T.code.resolveLoops_eq c b (c, 0) (c, 2) rfl rfl n2.symm n4.symm,
    T'.code.resolveLoops_eq (h.cross c) b (h.dart (c, 0)) (h.dart (c, 2)) rfl rfl
      (fun e => n2.symm (h.dart.injective e))
      (by rw [hs]; exact fun e => n4.symm (h.dart.injective e))]
  simp only [hs, h.edge_dart, h.dart.injective.eq_iff]

/-- The turning of smoothed codes. -/
def smoothAt (c : T.code.Crossing) (hc : ¬ T.IsMarked c)
    (hc' : ¬ T'.IsMarked (h.cross c)) :
    Turning (T.smoothAt c hc) (T'.smoothAt (h.cross c) hc') m v π where
  cross := PD.skipEquiv h.cross c
  shift x := h.shift (PD.skip c x)
  cross_mark p := PD.skip_injective (h.cross c) <| by
    refine (PD.skip_skipEquiv h.cross c _).trans ?_
    exact ((congrArg h.cross (PD.skip_unskip c (T.mark (π p)) fun e => hc ⟨_, e⟩)).trans
      (h.cross_mark p)).trans
      (PD.skip_unskip (h.cross c) (T'.mark p) fun e => hc' ⟨_, e⟩).symm
  shift_mark p := (congrArg h.shift (PD.skip_unskip c (T.mark p) fun e => hc ⟨p, e⟩)).trans
    (h.shift_mark p)
  edge_eq x := by
    refine T'.code.resolveDart_injective (h.cross c) (T'.code.orientedState T'.ori (h.cross c)) ?_
    refine (T'.code.resolveDart_edge _ _ _).trans ?_
    refine (congrArg (T'.code.resolveEdge (h.cross c) _)
      (h.resolveDart_skipEquiv c (T.code.orientedState T.ori c) _ x)).trans ?_
    refine Eq.trans ?_ (h.resolveDart_skipEquiv c (T.code.orientedState T.ori c) _ _).symm
    refine Eq.trans ?_ (congrArg h.dart (T.code.resolveDart_edge _ _ x)).symm
    rw [h.orientedState_cross hc]
    exact h.resolveEdge_dart hc _ (PD.skip_ne c x.1)
  inner_eq x hx := by
    show T'.inner (PD.skip (h.cross c) (PD.skipEquiv h.cross c x)) = T.inner (PD.skip c x)
    refine (congrArg T'.inner (PD.skip_skipEquiv h.cross c x)).trans ?_
    exact h.inner_eq _ fun e => hx ((T.isMarked_smoothAt_iff hc x).2 e)
  isOver_eq x := by
    show T'.code.isOver (T'.code.resolveDart (h.cross c)
        (T'.code.orientedState T'.ori (h.cross c)) (PD.skipEquiv h.cross c x.1, _)) = _
    rw [h.resolveDart_skipEquiv c (T.code.orientedState T.ori c)]
    refine (h.isOver_eq _).trans ?_
    simp only [T.isMarked_smoothAt_iff hc]
    rfl
  out_eq x := by
    refine (out_smoothed T'.diagram (h.cross c) _).trans ?_
    refine (congrArg T'.ori.out
      (h.resolveDart_skipEquiv c (T.code.orientedState T.ori c) _ x)).trans ?_
    refine (h.out_eq _).trans ?_
    rw [T.region_smoothAt hc x]
    exact congrArg (· != _) (out_smoothed T.diagram c x).symm
  loops_eq := by
    show T'.code.loops + T'.code.resolveLoops (h.cross c) _ = T.code.loops + T.code.resolveLoops c _
    rw [h.orientedState_cross hc, h.resolveLoops_cross hc, h.loops_eq]

end Maps

/-! ### Turnings of glued codes -/

section Glue

variable {U U' : MarkedCode N}

/-- The crossings of one glued code in another. -/
noncomputable def glueCrossingMap (h : Turning T T' m v π) (h' : Turning U U' m v π) :
    GlueCrossing T U ≃ GlueCrossing T' U' :=
  Equiv.sumCongr (h.cross.subtypeEquiv fun c => (h.onSide_cross true c).symm)
    (Equiv.sumCongr (Equiv.ofBijective π ⟨h.injective_map, h.surjective_map⟩).symm
      (h'.cross.subtypeEquiv fun c => (h'.onSide_cross false c).symm))

/-- The rotations at the crossings of the glued code. -/
def glueShift (h : Turning T T' m v π) (h' : Turning U U' m v π) : GlueCrossing T U → ZMod 4 :=
  Sum.elim (fun c => h.shift c.1) (Sum.elim (fun _ => 0) fun c => h'.shift c.1)

/-- The darts of one glued code in another. -/
def glueMap (h : Turning T T' m v π) (h' : Turning U U' m v π) :
    GlueDart T U → GlueDart T' U' :=
  Sum.map (fun d => ⟨h.dart d.1, by rw [h.region_dart]; exact d.2⟩)
    fun d => ⟨h'.dart d.1, by rw [h'.region_dart]; exact d.2⟩

/-- The map of glued darts on a crossing and a place. -/
theorem glueSplit_glueMap (h : Turning T T' m v π) (h' : Turning U U' m v π)
    (y : GlueCrossing T U) (i : ZMod 4) :
    glueSplit T' U' (glueCrossingMap h h' y, turnPlace m i + glueShift h h' y) =
      glueMap h h' (glueSplit T U (y, i)) := by
  rcases y with c | q | c
  · rfl
  · obtain ⟨p, rfl⟩ := h.surjective_map q
    have hy : glueCrossingMap h h' (.inr (.inl (π p))) = .inr (.inl p) :=
      congrArg (fun x => Sum.inr (Sum.inl x))
        ((Equiv.ofBijective π ⟨h.injective_map, h.surjective_map⟩).symm_apply_apply p)
    rw [hy]
    have h2 : turnPlace m i = 2 ↔ i = 2 := by
      have key : ∀ (m : Bool) (i : ZMod 4), turnPlace m i = 2 ↔ i = 2 := by decide
      exact key m i
    by_cases hi : i = 2
    · simp only [glueShift, glueMap, Sum.elim_inr, Sum.elim_inl, add_zero, glueSplit,
        dif_pos (h2.2 hi), dif_pos hi, Sum.map_inr, h'.dart_mark, show turnPlace m 2 = 2 by
          cases m <;> rfl]
    · simp only [glueShift, glueMap, Sum.elim_inr, Sum.elim_inl, add_zero, glueSplit,
        dif_neg (fun e => hi (h2.1 e)), dif_neg hi, Sum.map_inl, h.dart_mark]
  · rfl

/-- The regions of the inner darts of a glued code. -/
theorem region_glueInner (hU : T.Matches U) (d : T.code.Dart) (hd : T.region d ≠ some false) :
    (T.glue U hU).region (glueInner T U d hd) = T.region d := by
  rcases T.inner_cases hd with hs | ⟨p, -, hp⟩
  · rw [glueInner_of_onSide T U hs, T.region_of_onSide hs]
    refine (if_neg ?_).trans (congrArg some ?_)
    · rintro ⟨q, hq⟩
      exact Sum.inr_ne_inl ((glueNumber T U).symm.injective hq)
    · simp [MarkedCode.glue, glueSide]
  · obtain ⟨c, i⟩ := d
    obtain ⟨rfl, -⟩ := Prod.mk.inj hp
    rw [glueInner_mark, T.region_mark]
    exact if_pos ⟨p, rfl⟩

/-- The regions of the outer darts of a glued code. -/
theorem region_glueOuter (hU : T.Matches U) (d : U.code.Dart) (hd : U.region d = some false) :
    (T.glue U hU).region (glueOuter T U d hd) = some false := by
  rcases U.outer_cases hd with hs | ⟨p, rfl⟩
  · rw [glueOuter_of_onSide T U hs]
    refine (if_neg ?_).trans (congrArg some ?_)
    · rintro ⟨q, hq⟩
      simpa using (glueNumber T U).symm.injective hq
    · simp [MarkedCode.glue, glueSide]
  · rw [glueOuter_mark]
    exact (if_pos ⟨p, rfl⟩).trans rfl

/-- **Glued codes of turned insides and outsides are turned.** -/
noncomputable def glue (h : Turning T T' m v π) (h' : Turning U U' m v π) (hU : T.Matches U)
    (hU' : T'.Matches U') : Turning (T.glue U hU) (T'.glue U' hU') m v π where
  cross := (glueNumber T U).trans ((glueCrossingMap h h').trans (glueNumber T' U').symm)
  shift y := glueShift h h' (glueNumber T U y)
  cross_mark p := by
    show (glueNumber T' U').symm (glueCrossingMap h h' (glueNumber T U
      ((glueNumber T U).symm (.inr (.inl (π p)))))) = (glueNumber T' U').symm (.inr (.inl p))
    rw [Equiv.apply_symm_apply]
    exact congrArg (fun x => (glueNumber T' U').symm (.inr (.inl x)))
      ((Equiv.ofBijective π ⟨h.injective_map, h.surjective_map⟩).symm_apply_apply p)
  shift_mark p := by
    show glueShift h h' (glueNumber T U ((glueNumber T U).symm (.inr (.inl p)))) = 0
    rw [Equiv.apply_symm_apply]
    rfl
  edge_eq d := by
    have hE : ∀ x : Fin (Fintype.card (GlueCrossing T U)) × ZMod 4,
        glueEquiv T' U' ((glueNumber T' U').symm (glueCrossingMap h h' (glueNumber T U x.1)),
          turnPlace m x.2 + glueShift h h' (glueNumber T U x.1)) =
        glueMap h h' (glueEquiv T U x) := fun x => by
      show glueSplit T' U' (glueNumber T' U' ((glueNumber T' U').symm _), _) = _
      rw [Equiv.apply_symm_apply]
      exact glueSplit_glueMap h h' _ _
    refine (glueEquiv T' U').injective ((glueEquiv_glueEdge _).trans ?_)
    refine ((congrArg (glueArc T' U') (hE d)).trans ?_).trans (hE _).symm
    refine Eq.trans ?_ (congrArg (glueMap h h') (glueEquiv_glueEdge d)).symm
    rcases glueEquiv T U d with x | x
    · exact congrArg Sum.inl (Subtype.ext (h.edge_dart x.1))
    · exact congrArg Sum.inr (Subtype.ext (h'.edge_dart x.1))
  inner_eq y _ := by
    show glueSide T' U' (glueNumber T' U' ((glueNumber T' U').symm _)) = glueSide T U _
    rw [Equiv.apply_symm_apply]
    rcases glueNumber T U y with c | p | c <;> rfl
  isOver_eq d := by
    obtain ⟨y, i⟩ := d
    obtain ⟨y, rfl⟩ := (glueNumber T U).symm.surjective y
    show glueOver T' U' (glueSplit T' U' (glueNumber T' U' ((glueNumber T' U').symm
      (glueCrossingMap h h' (glueNumber T U ((glueNumber T U).symm y)))),
      turnPlace m i + glueShift h h' (glueNumber T U ((glueNumber T U).symm y)))) =
      (glueOver T U (glueSplit T U (glueNumber T U ((glueNumber T U).symm y), i)) != _)
    simp only [Equiv.apply_symm_apply, glueSplit_glueMap]
    have hm : (T.glue U hU).IsMarked ((glueNumber T U).symm y) ↔ ∃ p, y = .inr (.inl p) :=
      exists_congr fun p => ((glueNumber T U).symm.apply_eq_iff_eq).trans eq_comm
    simp only [hm]
    rcases y with c | p | c
    · refine (h.isOver_eq (c.1, i)).trans ?_
      simp [c.2.1, glueOver, glueSplit]
    · by_cases hi : i = 2
      · simp only [glueSplit, dif_pos hi, glueMap, Sum.map_inr, glueOver]
        refine (h'.isOver_eq _).trans ?_
        simp [U.isMarked_mark p]
      · simp only [glueSplit, dif_neg hi, glueMap, Sum.map_inl, glueOver]
        refine (h.isOver_eq _).trans ?_
        simp [T.isMarked_mark p]
    · refine (h'.isOver_eq (c.1, i)).trans ?_
      simp [c.2.1, glueOver, glueSplit]
  out_eq d := by
    show glueOut T' U' (glueSplit T' U' (glueNumber T' U' ((glueNumber T' U').symm _), _)) =
      (glueOut T U (glueEquiv T U d) != _)
    rw [Equiv.apply_symm_apply]
    refine (congrArg (glueOut T' U') (glueSplit_glueMap h h' _ _)).trans ?_
    show glueOut T' U' (glueMap h h' (glueEquiv T U d)) = _
    rcases glue_cases T U d with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [region_glueInner]
      simp only [glueInner, Equiv.apply_symm_apply, glueMap, Sum.map_inl, glueOut]
      exact h.out_eq x
    · rw [region_glueOuter]
      simp only [glueOuter, Equiv.apply_symm_apply, glueMap, Sum.map_inr, glueOut]
      refine (h'.out_eq x).trans ?_
      rw [hx]
  loops_eq := congrArg₂ (· + ·) h.loops_eq h'.loops_eq

/-- A turning that keeps the plane, the directions and the marks relabels the diagram. -/
theorem isoCarrying (h : Turning T T' false false id) :
    PD.IsoCarrying T.code T'.code T.ori.out T'.ori.out := by
  refine ⟨h.loops_eq.symm, h.cross, h.shift, fun c i => h.edge_eq (c, i), fun c i => ?_,
    fun c i => ?_⟩
  · exact (h.isOver_eq (c, i)).trans (by simp)
  · exact (h.out_eq (c, i)).trans (by simp)

end Glue

/-- The identity turning. -/
def refl (T : MarkedCode N) : Turning T T false false id where
  cross := Equiv.refl _
  shift _ := 0
  cross_mark _ := rfl
  shift_mark _ := rfl
  edge_eq d := by simp [turnPlace]
  inner_eq _ _ := rfl
  isOver_eq d := by simp [turnPlace]
  out_eq d := by simp [turnPlace]
  loops_eq := rfl

/-! ### The value of the images -/

section Value

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R} {U : MarkedCode N}

/-- A turning that keeps the plane, the directions and the marks keeps the value. -/
theorem value_eq_id (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (h : Turning T T' false false id)
    (U : MarkedCode N) : value a z δ T U = value a z δ T' U := by
  have hd : ∀ p, T'.dir p = T.dir p := fun p => by simpa using h.dir_eq p
  by_cases hU : T.Matches U
  · have hU' : T'.Matches U := fun p => (hd p).trans (hU p)
    rw [MarkedCode.value_eq hU, MarkedCode.value_eq hU']
    exact homflyValue_congr hδ (h.glue (refl U) hU hU').isoCarrying
  · have hU' : ¬ T'.Matches U := fun hU' => hU fun p => (hd p).symm.trans (hU' p)
    simp only [Matches] at hU hU'
    rw [value, value, dif_neg hU, dif_neg hU']

/-- **Two images of one code under turnings of one kind have one value.** -/
theorem value_eq (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) {A B : MarkedCode N}
    (h : Turning T A m v π) (h' : Turning T B m v π) (U : MarkedCode N) :
    value a z δ A U = value a z δ B U := by
  let e := Equiv.ofBijective π ⟨h.injective_map, h.surjective_map⟩
  exact value_eq_id hδ (((h.symm (π' := e.symm) fun p => e.apply_symm_apply p).trans h').copy
    (Bool.xor_self m) (Bool.xor_self v) (funext fun p => e.symm_apply_apply p)) U

end Value

end Turning

end MarkedCode

end Mutation

end LinkPoly
