/-
A crossing put just inside the circle of a marked code between two neighbouring strands.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Relabel
import Canon.Lemmas.Diagram.InsertCrossing

/-!
# Twists at two neighbouring marks

Let the strands at the consecutive marks `p` and `p + 1` of a marked code have the same direction.
Their inward darts run along one face with the arc of the circle between the marks, so a crossing
can be put between them just inside the circle.  The code so twisted has the same directions at
the marks and one more crossing inside, the last one; its sign depends on the over strand only,
the other over strand is its switch and the code itself is its smoothing.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.CanTwist`: two consecutive marks with one direction.
* `LinkPoly.Mutation.MarkedCode.twist`: the twisted code.
* `LinkPoly.Mutation.MarkedCode.twistDart`: where an arc of the code ends in the twisted code.

## Main statements

* `LinkPoly.Mutation.MarkedCode.switchAt_twist_last`: the switched twist.
* `LinkPoly.Mutation.MarkedCode.relabels_smoothAt_twist_last`: the smoothed twist.
* `LinkPoly.Mutation.MarkedCode.value_twist_skein`: the skein relation at a twist.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent

namespace MarkedCode

variable {N : ℕ} [NeZero N]

/-- The marks `p` and `p + 1` are two marks with one direction. -/
structure CanTwist (T : MarkedCode N) (p : ZMod N) : Prop where
  /-- They are two marks. -/
  ne : p + 1 ≠ p
  /-- They have one direction. -/
  dir_eq : T.dir (p + 1) = T.dir p

variable (T : MarkedCode N) (p : ZMod N) (ov : Bool)

/-- The inward darts of two consecutive marks run along one face. -/
theorem face_mark (g : T.code.Dart → ℚ) (hg : ∀ d, g (T.code.rot (T.code.edge d)) = g d) :
    g (T.mark p, 0) = g (T.code.edge (T.mark (p + 1), 0)) := by
  have h1 := hg (T.mark (p + 1), 1)
  rw [T.edge_circle', add_sub_cancel_right] at h1
  have h2 := hg (T.code.edge (T.mark (p + 1), 0))
  rw [T.code.edge_edge] at h2
  exact h1.trans h2

variable {T p}

/-- The inward darts at two marks that can be twisted are different. -/
theorem CanTwist.dart_ne (hT : T.CanTwist p) : (T.mark p, (0 : ZMod 4)) ≠ (T.mark (p + 1), 0) :=
  fun e => hT.ne (T.mark_injective (congrArg Prod.fst e)).symm

/-- The two strands at marks that can be twisted are no single arc. -/
theorem CanTwist.edge_ne (hT : T.CanTwist p) :
    T.code.edge (T.mark p, 0) ≠ (T.mark (p + 1), 0) ∧
      T.code.edge (T.mark (p + 1), 0) ≠ (T.mark p, 0) := by
  have h : ∀ x y : T.code.Dart, T.ori.out x = T.ori.out y → T.code.edge x ≠ y := fun x y e e' => by
    rw [← e', T.ori.out_edge] at e
    cases T.ori.out x <;> simp at e
  exact ⟨h _ _ hT.dir_eq.symm, h _ _ hT.dir_eq⟩

variable (T p) in
/-- The code with a crossing put just inside the circle between the strands at `p` and `p + 1`,
the strand through its darts `1` and `3` over exactly if `ov` is true. -/
abbrev twistCode (hT : T.CanTwist p) : PD :=
  T.code.insertCrossing (T.mark p, 0) (T.mark (p + 1), 0) ov hT.dart_ne (T.face_mark p)

variable (T p) in
/-- The end in the twisted code of an arc that ended at `d`. -/
def twistDart (d : T.code.Dart) : Fin (T.code.numCrossings + 1) × ZMod 4 :=
  if d = (T.mark p, 0) then (Fin.last _, 3)
  else if d = (T.mark (p + 1), 0) then (Fin.last _, 2) else liftDart d

/-- The arcs of the twisted code at the darts of the code. -/
theorem twistCode_edge_liftDart (hT : T.CanTwist p) {d : T.code.Dart} (hdx : d ≠ (T.mark p, 0))
    (hdy : d ≠ (T.mark (p + 1), 0)) :
    (T.twistCode p ov hT).edge (liftDart d) = T.twistDart p (T.code.edge d) :=
  T.code.insertCrossing_edge_liftDart _ _ _ _ _ hdx hdy

/-- The arc at the dart `3` of the twist. -/
theorem twistCode_edge_three (hT : T.CanTwist p) : (T.twistCode p ov hT).edge (Fin.last _, 3) =
    liftDart (T.code.edge (T.mark p, 0)) := by
  exact (T.code.insertCrossing_edge_last_three _ _ _ _ _).trans (if_neg hT.edge_ne.1)

/-- The arc at the dart `2` of the twist. -/
theorem twistCode_edge_two (hT : T.CanTwist p) : (T.twistCode p ov hT).edge (Fin.last _, 2) =
    liftDart (T.code.edge (T.mark (p + 1), 0)) := by
  exact (T.code.insertCrossing_edge_last_two _ _ _ _ _).trans (if_neg hT.edge_ne.2)

/-- The arc at the dart `0` of the twist. -/
theorem twistCode_edge_zero (hT : T.CanTwist p) :
    (T.twistCode p ov hT).edge (Fin.last _, 0) = liftDart (T.mark p, 0) :=
  T.code.insertCrossing_edge_last_zero _ _ _ _ _

/-- The arc at the dart `1` of the twist. -/
theorem twistCode_edge_one (hT : T.CanTwist p) :
    (T.twistCode p ov hT).edge (Fin.last _, 1) = liftDart (T.mark (p + 1), 0) :=
  T.code.insertCrossing_edge_last_one _ _ _ _ _

/-- The arc at the mark `p`. -/
theorem twistCode_edge_left (hT : T.CanTwist p) :
    (T.twistCode p ov hT).edge (liftDart (T.mark p, 0)) = (Fin.last _, 0) :=
  T.code.insertCrossing_edge_left _ _ _ _ _

/-- The arc at the mark `p + 1`. -/
theorem twistCode_edge_right (hT : T.CanTwist p) :
    (T.twistCode p ov hT).edge (liftDart (T.mark (p + 1), 0)) = (Fin.last _, 1) :=
  T.code.insertCrossing_edge_right _ _ _ _ _

/-- The over strands at the darts of the code. -/
theorem twistCode_isOver_liftDart (hT : T.CanTwist p) (d : T.code.Dart) :
    (T.twistCode p ov hT).isOver (liftDart d) = T.code.isOver d :=
  T.code.insertCrossing_isOver_liftDart _ _ _ _ _ d

/-- The over strand at the twist. -/
theorem twistCode_isOver_last (hT : T.CanTwist p) (i : ZMod 4) :
    (T.twistCode p ov hT).isOver (Fin.last _, i) = (decide (i = 1 ∨ i = 3) == ov) :=
  T.code.insertCrossing_isOver_last _ _ _ _ _ i

/-- The former partners of the twisted darts are no twisted darts. -/
theorem CanTwist.twistDart_edge (hT : T.CanTwist p) :
    T.twistDart p (T.code.edge (T.mark p, 0)) = liftDart (T.code.edge (T.mark p, 0)) ∧
      T.twistDart p (T.code.edge (T.mark (p + 1), 0)) =
        liftDart (T.code.edge (T.mark (p + 1), 0)) :=
  ⟨(if_neg (T.code.edge_ne _)).trans (if_neg hT.edge_ne.1),
    (if_neg hT.edge_ne.2).trans (if_neg (T.code.edge_ne _))⟩

variable (T p) in
/-- The directions of the twisted code. -/
def twistOut (d : Fin (T.code.numCrossings + 1) × ZMod 4) : Bool :=
  Fin.lastCases (motive := fun _ => Bool) (if d.2 = 2 ∨ d.2 = 3 then T.dir p else !T.dir p)
    (fun c => T.ori.out (c, d.2)) d.1

/-- The directions at the darts of the code. -/
@[simp]
theorem twistOut_liftDart (d : T.code.Dart) : T.twistOut p (liftDart d) = T.ori.out d := by
  simp [twistOut, liftDart]

/-- The directions at the twist. -/
@[simp]
theorem twistOut_last (i : ZMod 4) :
    T.twistOut p (Fin.last _, i) = if i = 2 ∨ i = 3 then T.dir p else !T.dir p := by
  simp [twistOut]

/-- The directions at the end of an arc in the twisted code. -/
theorem twistOut_twistDart (hT : T.CanTwist p) (d : T.code.Dart) :
    T.twistOut p (T.twistDart p d) = T.ori.out d := by
  unfold twistDart
  split_ifs with h1 h2
  · subst h1
    simp [dir]
  · subst h2
    rw [twistOut_last, if_pos (Or.inl rfl), ← hT.dir_eq]
    rfl
  · exact twistOut_liftDart d

variable (T p) in
/-- The side of a crossing of the twisted code. -/
def twistInner (c : Fin (T.code.numCrossings + 1)) : Bool :=
  Fin.lastCases (motive := fun _ => Bool) true T.inner c

/-- A marked crossing of the twisted code is one of the code. -/
theorem exists_mark_castSucc_iff (c : T.code.Crossing) :
    (∃ q, (T.mark q).castSucc = c.castSucc) ↔ T.IsMarked c :=
  exists_congr fun _ => Fin.castSucc_inj

/-- The regions of the darts of the code. -/
theorem regionOf_liftDart (hT : T.CanTwist p) (d : T.code.Dart) :
    regionOf (D := T.twistCode p ov hT) (fun q => (T.mark q).castSucc) T.twistInner (liftDart d) =
      T.region d := by
  by_cases hm : T.IsMarked d.1
  · exact (if_pos ((exists_mark_castSucc_iff d.1).2 hm)).trans (if_pos hm).symm
  · refine (if_neg fun h => hm ((exists_mark_castSucc_iff d.1).1 h)).trans ?_
    rw [T.region_of_not_isMarked hm]
    simp [twistInner, liftDart]

/-- The twist lies inside. -/
theorem regionOf_last (hT : T.CanTwist p) (i : ZMod 4) :
    regionOf (D := T.twistCode p ov hT) (fun q => (T.mark q).castSucc) T.twistInner
      (Fin.last _, i) = some true :=
  (if_neg fun ⟨q, hq⟩ => (T.mark q).castSucc_ne_last hq).trans (by simp [twistInner])

variable (T p) in
/-- **The twisted code.** -/
@[reducible]
def twist (hT : T.CanTwist p) : MarkedCode N where
  code := T.twistCode p ov hT
  ori :=
    { out := T.twistOut p
      out_edge := fun d => by
        have hx : T.ori.out (T.mark p, 0) = T.dir p := rfl
        have hy : T.ori.out (T.mark (p + 1), 0) = T.dir p := hT.dir_eq
        rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
        · by_cases hdx : d = (T.mark p, 0)
          · subst hdx
            rw [twistCode_edge_left ov hT, twistOut_last, twistOut_liftDart, hx]
            rfl
          by_cases hdy : d = (T.mark (p + 1), 0)
          · subst hdy
            rw [twistCode_edge_right ov hT, twistOut_last, twistOut_liftDart, hy]
            rfl
          rw [twistCode_edge_liftDart ov hT hdx hdy, twistOut_twistDart hT, twistOut_liftDart,
            T.ori.out_edge]
        · have key : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
          rcases key i with rfl | rfl | rfl | rfl
          · rw [twistCode_edge_zero ov hT, twistOut_last, twistOut_liftDart, hx]
            exact (Bool.not_not _).symm
          · rw [twistCode_edge_one ov hT, twistOut_last, twistOut_liftDart, hy]
            exact (Bool.not_not _).symm
          · rw [twistCode_edge_two ov hT, twistOut_last, twistOut_liftDart, T.ori.out_edge, hy]
            rfl
          · rw [twistCode_edge_three ov hT, twistOut_last, twistOut_liftDart, T.ori.out_edge, hx]
            rfl
      out_opp := fun d => by
        rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
        · show T.twistOut p (liftDart (T.code.opp d)) = _
          rw [twistOut_liftDart, twistOut_liftDart, T.ori.out_opp]
        · show T.twistOut p (Fin.last _, i + 2) = _
          rw [twistOut_last, twistOut_last]
          generalize T.dir p = b
          revert i b
          decide
      loopDir := T.ori.loopDir }
  mark q := (T.mark q).castSucc
  inner := T.twistInner
  mark_injective _ _ e := T.mark_injective (Fin.castSucc_injective _ e)
  edge_circle q := by
    show (T.twistCode p ov hT).edge (liftDart (T.mark q, 3)) = liftDart (T.mark (q + 1), 1)
    rw [twistCode_edge_liftDart ov hT (by simp +decide) (by simp +decide), T.edge_circle]
    exact (if_neg (by simp +decide)).trans (if_neg (by simp +decide))
  edge_region d := by
    have r0 : ∀ q, T.region (T.mark q, 0) = some true := fun q => by rw [T.region_mark]; rfl
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rw [regionOf_liftDart ov hT]
      by_cases hdx : d = (T.mark p, 0)
      · subst hdx
        rw [twistCode_edge_left ov hT, regionOf_last ov hT, r0]
      by_cases hdy : d = (T.mark (p + 1), 0)
      · subst hdy
        rw [twistCode_edge_right ov hT, regionOf_last ov hT, r0]
      rw [twistCode_edge_liftDart ov hT hdx hdy, ← T.region_edge d, twistDart]
      split_ifs with h1 h2
      · rw [regionOf_last ov hT, h1, r0]
      · rw [regionOf_last ov hT, h2, r0]
      · exact regionOf_liftDart ov hT _
    · rw [regionOf_last ov hT]
      have key : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
      rcases key i with rfl | rfl | rfl | rfl
      · rw [twistCode_edge_zero ov hT, regionOf_liftDart ov hT, r0]
      · rw [twistCode_edge_one ov hT, regionOf_liftDart ov hT, r0]
      · rw [twistCode_edge_two ov hT, regionOf_liftDart ov hT, T.region_edge, r0]
      · rw [twistCode_edge_three ov hT, regionOf_liftDart ov hT, T.region_edge, r0]
  circle_over q := (T.code.insertCrossing_isOver_liftDart _ _ _ _ _ (T.mark q, 1)).trans
    (T.circle_over q)
  circle_out q := (twistOut_liftDart (T.mark q, 3)).trans (T.circle_out q)

variable (hT : T.CanTwist p)

/-- The crossing of a twist. -/
abbrev twistCrossing : (T.twist p ov hT).code.Crossing :=
  Fin.last T.code.numCrossings

/-- A twist keeps the directions at the marks. -/
theorem dir_twist (q : ZMod N) : (T.twist p ov hT).dir q = T.dir q :=
  twistOut_liftDart (T.mark q, 0)

/-- A twist keeps the match. -/
theorem matches_twist_iff {U : MarkedCode N} : (T.twist p ov hT).Matches U ↔ T.Matches U :=
  forall_congr' fun q => by rw [dir_twist]

/-- Marks that can be twisted stay so. -/
theorem CanTwist.twist {q : ZMod N} (hq : T.CanTwist q) : (T.twist p ov hT).CanTwist q :=
  ⟨hq.ne, by rw [dir_twist, dir_twist, hq.dir_eq]⟩

/-- The regions of the darts of the code in the twisted code. -/
theorem region_twist_liftDart (d : T.code.Dart) :
    (T.twist p ov hT).region (liftDart d) = T.region d :=
  regionOf_liftDart ov hT d

/-- The region of the darts at the twist. -/
theorem region_twist_last (i : ZMod 4) :
    (T.twist p ov hT).region (twistCrossing ov hT, i) = some true :=
  regionOf_last ov hT i

/-- The twist is a crossing inside. -/
theorem onSide_twistCrossing : (T.twist p ov hT).OnSide true (twistCrossing ov hT) :=
  ⟨fun ⟨q, hq⟩ => (T.mark q).castSucc_ne_last hq, by simp [twistInner]⟩

/-- The crossings of the code keep their sides. -/
theorem onSide_twist_castSucc (b : Bool) (c : T.code.Crossing) :
    (T.twist p ov hT).OnSide b c.castSucc ↔ T.OnSide b c := by
  refine and_congr (not_congr (exists_mark_castSucc_iff c)) ?_
  simp [twistInner]

/-- The sign of a twist. -/
theorem sign_twistCrossing :
    (T.twist p ov hT).code.sign (T.twist p ov hT).ori (twistCrossing ov hT) =
      if ov then -1 else 1 := by
  show (if (T.twistOut p (Fin.last _, 0) == T.twistOut p (Fin.last _, 1)) !=
    (T.twistCode p ov hT).isOver (Fin.last _, 1) then (1 : ℤ) else -1) = _
  rw [twistOut_last, twistOut_last, twistCode_isOver_last]
  cases ov <;> cases T.dir p <;> rfl

/-- **The switched twist.** -/
theorem switchAt_twist_last :
    (T.twist p ov hT).switchAt (twistCrossing ov hT) (onSide_twistCrossing ov hT).1 =
      T.twist p (!ov) hT := by
  refine ((T.twist p ov hT).withOver_congr (f := fun d => if d.1 = twistCrossing ov hT then
    !(T.twist p ov hT).code.isOver d else (T.twist p ov hT).code.isOver d)
    (g := (T.twist p (!ov) hT).code.isOver) (funext fun d => ?_)
    ((T.twist p ov hT).switchAt _ (onSide_twistCrossing ov hT).1).code.isOver_rot
    ((T.twist p ov hT).switchAt _ (onSide_twistCrossing ov hT).1).circle_over
    (T.twist p (!ov) hT).code.isOver_rot (T.twist p (!ov) hT).circle_over).trans rfl
  rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · rw [if_neg (liftDart_fst_ne_last d)]
    exact (twistCode_isOver_liftDart ov hT d).trans (twistCode_isOver_liftDart (!ov) hT d).symm
  · rw [if_pos rfl]
    refine (congrArg Bool.not (twistCode_isOver_last ov hT i)).trans ?_
    refine Eq.trans ?_ (twistCode_isOver_last (!ov) hT i).symm
    cases ov <;> cases decide (i = 1 ∨ i = 3) <;> rfl

/-- The smoothing of a twist that respects the directions. -/
theorem orientedState_twistCrossing :
    (T.twist p ov hT).code.orientedState (T.twist p ov hT).ori (twistCrossing ov hT) = ov := by
  rw [PD.orientedState_apply]
  show ((T.twistOut p (Fin.last _, 0) == T.twistOut p (Fin.last _, 1)) ==
    (T.twistCode p ov hT).isOver (Fin.last _, 1)) = ov
  rw [twistOut_last, twistOut_last, twistCode_isOver_last]
  cases ov <;> cases T.dir p <;> rfl

/-- The crossings of the smoothed twist. -/
noncomputable def smoothTwistEquiv :
    ((T.twist p ov hT).smoothAt (twistCrossing ov hT) (onSide_twistCrossing ov hT).1).code.Crossing
      ≃ T.code.Crossing :=
  finCongr (Nat.add_sub_cancel T.code.numCrossings 1)

/-- **The smoothed twist is the code.** -/
theorem relabels_smoothAt_twist_last :
    Relabels ((T.twist p ov hT).smoothAt (twistCrossing ov hT) (onSide_twistCrossing ov hT).1) T
      (smoothTwistEquiv ov hT) := by
  obtain ⟨hl, he, hov⟩ := T.code.insertCrossing_resolve_last (T.mark p, 0) (T.mark (p + 1), 0) ov
    hT.dart_ne (T.face_mark p)
  let D := T.twistCode p ov hT
  let e : Fin (T.code.numCrossings + 1 - 1) ≃ T.code.Crossing :=
    finCongr (Nat.add_sub_cancel T.code.numCrossings 1)
  have key : ∀ b, b = ov → D.loops + D.resolveLoops (Fin.last _) b = T.code.loops ∧
      (∀ d, T.code.edge (Prod.map e id d) =
        Prod.map e id ((D.resolve (Fin.last _) b).edge d)) ∧
      ∀ d, T.code.isOver (Prod.map e id d) = (D.resolve (Fin.last _) b).isOver d := by
    rintro b rfl
    refine ⟨hl, fun d => ?_, fun d => ?_⟩
    · have h := he d.1 d.2
      simp only [add_zero] at h
      exact h
    · have h := hov d.1 d.2
      simp only [add_zero] at h
      exact h
  obtain ⟨k1, k2, k3⟩ := key _ (orientedState_twistCrossing ov hT)
  have hskip : ∀ c, PD.skip (twistCrossing ov hT) c = (smoothTwistEquiv ov hT c).castSucc :=
    fun c => Fin.ext ((PD.skip_val _ _).trans (if_pos c.2))
  refine ⟨k1, k2, k3, fun d => ?_, fun q => ?_, fun c => ?_⟩
  · refine ((out_smoothed (T.twist p ov hT).diagram (twistCrossing ov hT) d).trans ?_).symm
    show T.twistOut p (PD.skip _ d.1, d.2) = _
    exact (congrArg (fun w => T.twistOut p (w, d.2)) (hskip d.1)).trans (twistOut_liftDart _)
  · refine Fin.castSucc_injective _ ((hskip _).symm.trans ?_)
    exact PD.skip_unskip (twistCrossing ov hT) (T.mark q).castSucc (T.mark q).castSucc_ne_last
  · show _ = T.twistInner (PD.skip _ c)
    exact ((congrArg T.twistInner (hskip c)).trans (by simp [twistInner])).symm

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- **The skein relation at a twist.** -/
theorem value_twist_skein (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (U : MarkedCode N) :
    value a z δ (T.twist p ov hT) U =
      coeffSwitch a (if ov then -1 else 1) * value a z δ (T.twist p (!ov) hT) U +
        coeffSmooth a z (if ov then -1 else 1) * value a z δ T U := by
  rw [← sign_twistCrossing ov hT, ← switchAt_twist_last ov hT,
    ← (relabels_smoothAt_twist_last ov hT).value_eq hδ U]
  exact value_skein_left hδ (onSide_twistCrossing ov hT)

/-- A negative twist by a positive one. -/
theorem value_negTwist (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (U : MarkedCode N) :
    value a z δ (T.twist p true hT) U =
      ((a ^ 2 : Rˣ) : R) * value a z δ (T.twist p false hT) U -
        (a : R) * z * value a z δ T U := by
  rw [value_twist_skein true hT hδ U]
  simp only [coeffSwitch, coeffSmooth, if_true, Bool.not_true]
  norm_num
  ring

end MarkedCode

end Mutation

end LinkPoly
