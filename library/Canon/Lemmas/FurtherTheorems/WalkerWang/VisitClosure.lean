/-
Visits of plaquette curves, closed up at their vertex.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Double.Steps
import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits
import Canon.Lemmas.FurtherTheorems.WalkerWang.MirrorArc
import Canon.Lemmas.FurtherTheorems.WalkerWang.OrderedSystem

/-!
# Closing up the visits of curves

What a string does while it visits a vertex depends on this visit alone. To apply results on closed
curves to some visits of curves that may be long or run along an edge several times, one closes the
visits up: the graph is doubled with all edges cut, so that every dart is joined to its mirror
image, and each visit goes back through its own mirror image. The result is a plaquette system with
one curve for each visit.

## Main definitions

* `FurtherTheorems.WalkerWang.OnVisit`: the chords along which a visit runs.
* `FurtherTheorems.WalkerWang.ClosurePoint`: the points of the closed up visits.
* `FurtherTheorems.WalkerWang.closure`: the closed up visits.

## Main results

* `FurtherTheorems.WalkerWang.iterate_closureNext_front`: a closed up visit starts with the visit.
-/

namespace FurtherTheorems.WalkerWang

open CombinatorialMapB FusionTheory LatticeConjectures HigherFusion.WalkerWang

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F}

section Visit

variable {Q : Type*} {K : PlaquetteCurves Γ Q}

/-- The visit that starts at `x` runs along the chord at `y`. -/
def OnVisit (x y : Γ.SidePoint K.mid K.corner) : Prop :=
  ∃ k < K.visitLength x, K.next^[k] x = y ∨ K.next^[k] x = K.chord y

variable {x y : Γ.SidePoint K.mid K.corner}

/-- A visit runs along a chord in any direction. -/
theorem OnVisit.chord (h : OnVisit x y) : OnVisit x (K.chord y) :=
  h.imp fun _ h => ⟨h.1, h.2.symm.imp_right fun e => by rw [e, K.chord_chord]⟩

/-- Up to the exit of a visit the chords end on corners. -/
theorem chord_corner {k : ℕ} (hk : k + 1 < K.visitLength x) :
    (K.chord (K.next^[k] x)).2.1 = true := by
  have h := K.side_iterate_of_lt k.succ_pos hk
  rwa [Function.iterate_succ_apply', PlaquetteCurves.next, joinPoint_side] at h

/-- A visit goes on in the other hexagon from a corner. -/
theorem OnVisit.join (hx : x.2.1 = false) (h : OnVisit x y) (hy : y.2.1 = true) :
    OnVisit x (joinPoint y) := by
  obtain ⟨k, hk, rfl | h⟩ := h
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by
      have : k ≠ 0 := by
        rintro rfl
        rw [Function.iterate_zero, id, hx] at hy
        exact Bool.noConfusion hy
      omega⟩
    refine ⟨j, by omega, Or.inr ?_⟩
    rw [Function.iterate_succ_apply', PlaquetteCurves.next, joinPoint_joinPoint, K.chord_chord]
  · have he : K.next^[k + 1] x = joinPoint y := by
      rw [Function.iterate_succ_apply', PlaquetteCurves.next, h, K.chord_chord]
    refine ⟨k + 1, lt_of_le_of_ne hk fun hn => ?_, Or.inl he⟩
    have h' := (K.visitLength_spec hx).2
    rw [PlaquetteCurves.nextEntry, ← hn, he, joinPoint_side, hy] at h'
    exact Bool.noConfusion h'

/-- A visit meets the middle of an edge at its entry and its exit only. -/
theorem OnVisit.eq_or_eq (h : OnVisit x y) (hy : y.2.1 = false) : y = x ∨ y = K.exitPoint x := by
  obtain ⟨k, hk, rfl | h⟩ := h
  · rcases Nat.eq_zero_or_pos k with rfl | h0
    · exact Or.inl rfl
    · rw [K.side_iterate_of_lt h0 hk] at hy
      exact Bool.noConfusion hy
  · have hy' : y = K.chord (K.next^[k] x) := by rw [h, K.chord_chord]
    rcases Nat.lt_or_ge (k + 1) (K.visitLength x) with hlt | hge
    · rw [hy', chord_corner hlt] at hy
      exact Bool.noConfusion hy
    · exact Or.inr (by rw [hy', PlaquetteCurves.exitPoint, show K.visitLength x - 1 = k by omega])

/-- A visit stays at its vertex. -/
theorem OnVisit.vert_eq (h : OnVisit x y) : Γ.vert y.1 = Γ.vert x.1 := by
  obtain ⟨k, hk, h⟩ := h
  rw [← K.vert_iterate_of_lt hk]
  rcases h with h | h
  · rw [h]
  · rw [h, K.chord_vert]

end Visit

section Closure

variable {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- The side on which a point of the graph (`false`) or its mirror image (`true`) lies in the
doubled graph. -/
def doubleSide (y : Γ.SidePoint mid corner × Bool) : (D × Bool) × Bool × Bool :=
  ((bif y.2 then mirrorDart y.1 else y.1.1, y.2), y.1.2.1, y.1.2.2.1)

/-- The height of a point or its mirror image on its side: in the mirror the order is reversed. -/
def doubleHeight (y : Γ.SidePoint mid corner × Bool) : ℤ :=
  bif y.2 then -(y.1.2.2.2 : ℤ) else y.1.2.2.2

omit [DecidableEq D] in
/-- A point is determined by its side and its height there. -/
theorem doubleSide_ext {y z : Γ.SidePoint mid corner × Bool} (h : doubleSide y = doubleSide z)
    (h' : doubleHeight y = doubleHeight z) : y = z := by
  obtain ⟨y, s⟩ := y
  obtain ⟨z, t⟩ := z
  obtain rfl : s = t := congrArg (fun a => a.1.2) h
  have hc : y.2.1 = z.2.1 := congrArg (fun a => a.2.1) h
  have ht : y.2.2.1 = z.2.2.1 := congrArg (fun a => a.2.2) h
  have hd : (bif s then mirrorDart y else y.1) = bif s then mirrorDart z else z.1 :=
    congrArg (fun a => a.1.1) h
  have hi : (bif s then -(y.2.2.2 : ℤ) else y.2.2.2) = bif s then -(z.2.2.2 : ℤ) else z.2.2.2 := h'
  congr 1
  refine FusionVertex.sidePoint_ext ?_ hc ht ?_
  · cases s
    · exact hd
    · simp only [cond_true, mirrorDart, hc] at hd
      cases hz : z.2.1 <;> rw [hz] at hd
      · exact hd
      · exact Γ.rot.injective hd
  · cases s <;> simpa using hi

omit [DecidableEq D] in
/-- Across a corner the index of a point stays. -/
theorem index_joinPoint_of_corner :
    ∀ {y : Γ.SidePoint mid corner}, y.2.1 = true → ((joinPoint y).2.2.2 : ℕ) = y.2.2.2
  | ⟨_, true, _, _⟩, _ => rfl
  | ⟨_, false, _, _⟩, h => by simp at h

section Doubled

variable [DecidableEq V] (b : {dir : E → D // Γ.IsBranching dir}) (hΓ : Γ.IsTrivalent)

/-- In the doubled graph with all edges cut every dart is joined to its mirror image. -/
theorem doubled_flip (d : D) (s : Bool) : (doubled b ∅ hΓ).flip (d, s) = (d, !s) :=
  (doubleFlip_apply b ∅ d s).trans (if_neg fun h => Finset.notMem_empty _ h.1)

/-- The vertex of a point in the doubled graph. -/
theorem doubled_vert_doubleSide (y : Γ.SidePoint mid corner × Bool) :
    (doubled b ∅ hΓ).vert (doubleSide y).1 = (Γ.vert y.1.1, y.2) := by
  obtain ⟨y, s⟩ := y
  refine Prod.ext ?_ rfl
  change Γ.vert (bif s then mirrorDart y else y.1) = Γ.vert y.1
  cases s
  · rfl
  · rw [cond_true, mirrorDart]
    cases y.2.1
    · rfl
    · exact Γ.vert_rot_apply _

/-- The way round a hexagon from one point to another is the old one. -/
theorem doubled_arc_front (y z : Γ.SidePoint mid corner) :
    arc (doubled b ∅ hΓ) doubleSide doubleHeight (y, false) (z, false) =
      toLex (legsPassed y z, toLex (z.2.1, (z.2.2.2 : ℤ))) := by
  simp only [arc, doubleSide, doubleHeight, cond_false, legsPassed,
    show ∀ d, (doubled b ∅ hΓ).rot (d, false) = (Γ.rot d, false) from fun _ => rfl,
    Prod.mk.injEq, and_true, Prod.Lex.toLex_lt_toLex, Nat.cast_lt]

/-- The order round a hexagon is the old one. -/
theorem doubled_arc_front_lt_iff (y z w : Γ.SidePoint mid corner) :
    arc (doubled b ∅ hΓ) doubleSide doubleHeight (y, false) (z, false) <
      arc (doubled b ∅ hΓ) doubleSide doubleHeight (y, false) (w, false) ↔
        arcPosition y z < arcPosition y w := by
  rw [doubled_arc_front, doubled_arc_front, arcPosition, arcPosition]
  simp only [Prod.Lex.toLex_lt_toLex, Nat.cast_lt]

/-- The way round a hexagon of the mirror. -/
theorem doubled_arc_mirror (y z : Γ.SidePoint mid corner) :
    arc (doubled b ∅ hΓ) doubleSide doubleHeight (y, true) (z, true) = mirrorArc y z := by
  simp only [arc, doubleSide, doubleHeight, cond_true, mirrorArc,
      show ∀ d, (doubled b ∅ hΓ).rot (d, true) = (Γ.rot.symm d, true) from fun _ => rfl,
      Prod.mk.injEq, and_true]
  congr

end Doubled

variable {Q I : Type*} {K : PlaquetteCurves Γ Q} (x : I → Γ.SidePoint K.mid K.corner)

/-- The points of the visits that start at the points `x`, and their mirror images. -/
abbrev ClosurePoint : Type u := {y : Γ.SidePoint K.mid K.corner × Bool // ∃ i, OnVisit (x i) y.1}

variable {x}

/-- The other end of a chord, in the same copy. -/
def ClosurePoint.chord (y : ClosurePoint x) : ClosurePoint x :=
  ⟨(K.chord y.1.1, y.1.2), y.2.imp fun _ h => h.chord⟩

/-- The same point from the other side: a point on the middle of an edge is joined to its mirror
image. -/
def ClosurePoint.join (hx : ∀ i, (x i).2.1 = false) (y : ClosurePoint x) : ClosurePoint x :=
  if h : y.1.1.2.1 = true then ⟨(joinPoint y.1.1, y.1.2), y.2.imp fun i hi => hi.join (hx i) h⟩
  else ⟨(y.1.1, !y.1.2), y.2⟩

/-- The passage along a chord and to the other side, in the two copies. -/
def closureNext (K : PlaquetteCurves Γ Q) (y : Γ.SidePoint K.mid K.corner × Bool) :
    Γ.SidePoint K.mid K.corner × Bool :=
  if (K.chord y.1).2.1 = true then (K.next y.1, y.2) else (K.chord y.1, !y.2)

/-- The passage to the next point of a closed up visit. -/
theorem coe_join_chord (hx : ∀ i, (x i).2.1 = false) (y : ClosurePoint x) :
    (y.chord.join hx).1 = closureNext K y.1 := by
  by_cases h : (K.chord y.1.1).2.1 = true
  · exact (congrArg Subtype.val (dif_pos h)).trans (if_pos h).symm
  · exact (congrArg Subtype.val (dif_neg h)).trans (if_neg h).symm

section Orbit

variable {x : Γ.SidePoint K.mid K.corner} (hx : x.2.1 = false)

/-- A closed up visit follows the visit. -/
theorem closureNext_front {k : ℕ} (hk : k + 1 < K.visitLength x) :
    closureNext K (K.next^[k] x, false) = (K.next^[k + 1] x, false) := by
  rw [closureNext, if_pos (chord_corner hk), Function.iterate_succ_apply']

include hx in
/-- At the exit a closed up visit goes over to the mirror. -/
theorem closureNext_exit :
    closureNext K (K.next^[K.visitLength x - 1] x, false) = (K.exitPoint x, true) := by
  have h := K.exitPoint_side hx
  rw [PlaquetteCurves.exitPoint] at h
  rw [closureNext, if_neg (by simp [h])]
  rfl

/-- In the mirror a closed up visit goes back. -/
theorem closureNext_mirror {k : ℕ} (hk : k + 1 < K.visitLength x) :
    closureNext K (K.chord (K.next^[k + 1] x), true) = (K.chord (K.next^[k] x), true) := by
  rw [closureNext, K.chord_chord, if_pos (K.side_iterate_of_lt k.succ_pos hk), PlaquetteCurves.next,
    K.chord_chord, Function.iterate_succ_apply', PlaquetteCurves.next, joinPoint_joinPoint]

include hx in
/-- A closed up visit comes back to its entry. -/
theorem closureNext_back : closureNext K (K.chord x, true) = (x, false) := by
  rw [closureNext, K.chord_chord, if_neg (by simp [hx])]
  rfl

include hx in
/-- The points of a closed up visit. -/
theorem exists_of_iterate_closureNext (m : ℕ) : ∃ k < K.visitLength x,
    (closureNext K)^[m] (x, false) = (K.next^[k] x, false) ∨
      (closureNext K)^[m] (x, false) = (K.chord (K.next^[k] x), true) := by
  have h0 := (K.visitLength_spec hx).1
  induction m with
  | zero => exact ⟨0, h0, Or.inl rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨k, hk, h | h⟩ := ih
    · rw [h]
      rcases Nat.lt_or_ge (k + 1) (K.visitLength x) with hlt | hge
      · exact ⟨k + 1, hlt, Or.inl (closureNext_front hlt)⟩
      · obtain rfl : k = K.visitLength x - 1 := by omega
        exact ⟨_, hk, Or.inr (closureNext_exit hx)⟩
    · rw [h]
      cases k with
      | zero => exact ⟨0, h0, Or.inl (closureNext_back hx)⟩
      | succ k => exact ⟨k, by omega, Or.inr (closureNext_mirror hk)⟩

include hx in
/-- A closed up visit meets the middle of an edge at the entry and at the mirror image of the exit
only. -/
theorem eq_or_eq_of_iterate_closureNext (m : ℕ)
    (h : ((closureNext K)^[m] (x, false)).1.2.1 = false) :
    (closureNext K)^[m] (x, false) = (x, false) ∨
      (closureNext K)^[m] (x, false) = (K.exitPoint x, true) := by
  obtain ⟨k, hk, h' | h'⟩ := exists_of_iterate_closureNext hx m
  · rw [h'] at h ⊢
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · exact Or.inl rfl
    · rw [K.side_iterate_of_lt h0 hk] at h
      exact Bool.noConfusion h
  · rw [h'] at h ⊢
    rcases Nat.lt_or_ge (k + 1) (K.visitLength x) with hlt | hge
    · rw [chord_corner hlt] at h
      exact Bool.noConfusion h
    · refine Or.inr ?_
      rw [PlaquetteCurves.exitPoint, show K.visitLength x - 1 = k by omega]

/-- The first points of a closed up visit are those of the visit. -/
theorem iterate_closureNext_front : ∀ {k : ℕ}, k < K.visitLength x →
    (closureNext K)^[k] (x, false) = (K.next^[k] x, false)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [Function.iterate_succ_apply', iterate_closureNext_front (by omega), closureNext_front hk]

include hx in
/-- A closed up visit runs through the whole mirror image. -/
theorem exists_iterate_closureNext_mirror {k : ℕ} (hk : k < K.visitLength x) :
    ∃ m, (closureNext K)^[m] (x, false) = (K.chord (K.next^[k] x), true) := by
  have key : ∀ j k, j + k + 1 = K.visitLength x →
      ∃ m, (closureNext K)^[m] (x, false) = (K.chord (K.next^[k] x), true) := by
    intro j
    induction j with
    | zero =>
      intro k hk
      obtain rfl : k = K.visitLength x - 1 := by omega
      refine ⟨K.visitLength x - 1 + 1, ?_⟩
      rw [Function.iterate_succ_apply', iterate_closureNext_front (by omega), closureNext_exit hx]
      rfl
    | succ j ih =>
      intro k hk
      obtain ⟨m, hm⟩ := ih (k + 1) (by omega)
      exact ⟨m + 1, by rw [Function.iterate_succ_apply', hm, closureNext_mirror (by omega)]⟩
  exact key (K.visitLength x - 1 - k) k (by omega)

end Orbit

/-- The later points of a closed up visit. -/
theorem iterate_join_chord (hx : ∀ i, (x i).2.1 = false) (y : ClosurePoint x) (m : ℕ) :
    ((fun y : ClosurePoint x => (y.chord).join hx)^[m] y).1 = (closureNext K)^[m] y.1 :=
  Function.Semiconj.iterate_right (f := Subtype.val) (fun y => coe_join_chord hx y) m y

/-- The other side of a point on a corner. -/
theorem ClosurePoint.join_of_corner {hx : ∀ i, (x i).2.1 = false} {y : ClosurePoint x}
    (h : y.1.1.2.1 = true) : (y.join hx).1 = (joinPoint y.1.1, y.1.2) :=
  congrArg Subtype.val (dif_pos h)

/-- The other side of a point on the middle of an edge. -/
theorem ClosurePoint.join_of_mid {hx : ∀ i, (x i).2.1 = false} {y : ClosurePoint x}
    (h : y.1.1.2.1 = false) : (y.join hx).1 = (y.1.1, !y.1.2) :=
  congrArg Subtype.val (dif_neg (by simp [h]))

variable [DecidableEq V] (b : {dir : E → D // Γ.IsBranching dir})

/-- The visits that start at the points `x i`, closed up through their mirror images. The visits do
not turn back (`hz`), and no two of them run along one chord (`hd`). -/
noncomputable def closure (hx : ∀ i, (x i).2.1 = false)
    (hz : ∀ i, (K.exitPoint (x i)).1 ≠ (x i).1)
    (hd : ∀ i j y, OnVisit (x i) y → OnVisit (x j) y → i = j) :
    OrderedSystem (doubled b ∅ K.trivalent) (ClosurePoint x) I where
  trivalent := doubled_isTrivalent K.trivalent
  side y := doubleSide y.1
  height y := doubleHeight y.1
  join := ClosurePoint.join hx
  chord := ClosurePoint.chord
  start i := ⟨(x i, false), i, 0, (K.visitLength_spec (hx i)).1, Or.inl rfl⟩
  ext h h' := Subtype.ext (doubleSide_ext h h')
  join_join y := by
    refine Subtype.ext ?_
    cases h : y.1.1.2.1
    · have h' := ClosurePoint.join_of_mid (hx := hx) h
      rw [ClosurePoint.join_of_mid (by rw [h', h]), h', Bool.not_not]
    · have h' := ClosurePoint.join_of_corner (hx := hx) h
      rw [ClosurePoint.join_of_corner (by rw [h', joinPoint_side, h]), h', joinPoint_joinPoint]
  side_join y := by
    cases h : y.1.1.2.1
    · rw [ClosurePoint.join_of_mid h]
      simp [doubleSide, mirrorDart, h, doubled_flip]
    · obtain ⟨h₁, h₂, h₃⟩ := joinPoint_corner h
      rw [ClosurePoint.join_of_corner h]
      simp [doubleSide, mirrorDart, h, h₁, h₂, h₃]
  height_join {y z} hs hlt := by
    have hc : y.1.1.2.1 = z.1.1.2.1 := congrArg (fun a => a.2.1) hs
    have ht : y.1.2 = z.1.2 := congrArg (fun a => a.1.2) hs
    change bif y.1.1.2.1 then _ else _
    cases h : y.1.1.2.1
    · rw [ClosurePoint.join_of_mid h, ClosurePoint.join_of_mid (hc ▸ h)]
      revert hlt
      simp only [doubleHeight, ← ht, cond_false]
      cases y.1.2 <;> simp
    · rw [ClosurePoint.join_of_corner h, ClosurePoint.join_of_corner (hc ▸ h)]
      revert hlt
      simp only [doubleHeight, ← ht, cond_true, index_joinPoint_of_corner h,
        index_joinPoint_of_corner (hc ▸ h)]
      exact id
  chord_chord y := Subtype.ext (Prod.ext (K.chord_chord _) rfl)
  chord_ne y h := K.chord_ne _ (congrArg (fun y => y.1.1) h)
  chord_vert y := by
    rw [doubled_vert_doubleSide, doubled_vert_doubleSide]
    exact Prod.ext (K.chord_vert _) rfl
  chord_sheet y := K.chord_sheet _
  noncrossing y z hv ht hne hlt := by
    rw [doubled_vert_doubleSide, doubled_vert_doubleSide] at hv
    obtain ⟨⟨y, s⟩, hy⟩ := y
    obtain ⟨⟨z, s'⟩, hz'⟩ := z
    obtain rfl : s' = s := congrArg Prod.snd hv
    replace hv : Γ.vert z.1 = Γ.vert y.1 := congrArg Prod.fst hv
    have ht : z.2.2.1 = y.2.2.1 := ht
    replace hne : z ≠ y := fun h => hne (Subtype.ext (Prod.ext h rfl))
    cases s'
    · exact (doubled_arc_front_lt_iff b K.trivalent _ _ _).2
        (K.noncrossing y z hv ht hne ((doubled_arc_front_lt_iff b K.trivalent _ _ _).1 hlt))
    · change arc (doubled b ∅ K.trivalent) doubleSide doubleHeight (y, true) (z, true) <
        arc (doubled b ∅ K.trivalent) doubleSide doubleHeight (y, true) (K.chord y, true) at hlt
      change arc (doubled b ∅ K.trivalent) doubleSide doubleHeight (y, true) (K.chord z, true) <
        arc (doubled b ∅ K.trivalent) doubleSide doubleHeight (y, true) (K.chord y, true)
      rw [doubled_arc_mirror, doubled_arc_mirror] at hlt ⊢
      have hzc : z ≠ K.chord y := fun h => hlt.ne (by rw [h])
      have hcz : K.chord z ≠ y := fun h => hzc (by rw [← h, K.chord_chord])
      rw [mirrorArc_lt_iff K.trivalent hv (K.chord_vert y) ht (K.chord_sheet y) hne hzc
        (K.chord_ne y)] at hlt
      rw [mirrorArc_lt_iff K.trivalent ((K.chord_vert z).trans hv) (K.chord_vert y)
        ((K.chord_sheet z).trans ht) (K.chord_sheet y) hcz (K.chord.injective.ne hne)
        (K.chord_ne y)]
      have h := K.noncrossing (K.chord y) z (hv.trans (K.chord_vert y).symm)
        (ht.trans (K.chord_sheet y).symm) hzc
      rw [K.chord_chord] at h
      exact h hlt
  start_mid := hx
  once i m n hy hz' he := by
    have key := iterate_join_chord hx
      ⟨(x i, false), i, 0, (K.visitLength_spec (hx i)).1, Or.inl rfl⟩
    refine Subtype.ext ?_
    dsimp only at key he
    rw [key, key] at he ⊢
    have hne : (doubled b ∅ K.trivalent).edge (doubleSide (x i, false)).1 ≠
        (doubled b ∅ K.trivalent).edge (doubleSide (K.exitPoint (x i), true)).1 := by
      have h₁ : (doubleSide (x i, false)).1 = ((x i).1, false) := rfl
      have h₂ : (doubleSide (K.exitPoint (x i), true)).1 = ((K.exitPoint (x i)).1, true) := by
        simp [doubleSide, mirrorDart, K.exitPoint_side (hx i)]
      rw [h₁, h₂, ne_eq, (doubled b ∅ K.trivalent).edge_eq_iff, doubled_flip]
      simp [hz i]
    rcases eq_or_eq_of_iterate_closureNext (hx i) m ((congrArg (·.1.2.1) (key m)).symm.trans hy)
      with h | h <;>
    rcases eq_or_eq_of_iterate_closureNext (hx i) n ((congrArg (·.1.2.1) (key n)).symm.trans hz')
      with h' | h' <;> rw [h, h'] at he ⊢
    · exact absurd he hne
    · exact absurd he.symm hne
  cover y := by
    have key := fun i => iterate_join_chord hx
      ⟨(x i, false), i, 0, (K.visitLength_spec (hx i)).1, Or.inl rfl⟩
    obtain ⟨⟨y, s⟩, i, k, hk, h⟩ := y
    refine ⟨i, ?_, ?_⟩
    · have : ∃ n, (closureNext K)^[n] (x i, false) = (y, s) ∨
          (closureNext K)^[n] (x i, false) = (K.chord y, s) := by
        cases s
        · refine ⟨k, ?_⟩
          rw [iterate_closureNext_front hk]
          exact h.imp (fun h => by rw [h]) fun h => by rw [h]
        · obtain ⟨n, hn⟩ := exists_iterate_closureNext_mirror (hx i) hk
          refine ⟨n, ?_⟩
          rw [hn]
          exact h.symm.imp (fun h => by rw [h, K.chord_chord]) fun h => by rw [h]
      obtain ⟨n, hn⟩ := this
      exact ⟨n, hn.imp (fun h => Subtype.ext ((key i n).trans h))
        fun h => Subtype.ext ((key i n).trans h)⟩
    · rintro j ⟨n, hn⟩
      refine hd j i y ?_ ⟨k, hk, h⟩
      have hv : OnVisit (x j) ((closureNext K)^[n] (x j, false)).1 := by
        obtain ⟨l, hl, h' | h'⟩ := exists_of_iterate_closureNext (hx j) n <;> rw [h']
        · exact ⟨l, hl, Or.inl rfl⟩
        · exact ⟨l, hl, Or.inr (K.chord_chord _).symm⟩
      rw [← key j n] at hv
      rcases hn with hn | hn
      · exact (congrArg (fun y => OnVisit (x j) y.1.1) hn).mp hv
      · have h' := ((congrArg (fun y => OnVisit (x j) y.1.1) hn).mp hv).chord
        exact (congrArg (OnVisit (x j)) (K.chord_chord y)).mp h'

end Closure

end FurtherTheorems.WalkerWang
