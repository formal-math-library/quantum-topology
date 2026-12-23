/-
The visits of a loop at a fusion vertex.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.FusionMirror
import Canon.Lemmas.FusionTheory.WalkerWang.FusionWalk
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingLocal
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingSlots

/-!
# The visit of a loop at a fusion vertex

At a fusion vertex a visit is, run backwards and mirrored, a visit at a splitting vertex. Its
matrix is the transposed matrix of that walk for the dual string, between the bent junctions,
times the twist of the string for a root at the exit and its conjugate for a leg at the entry:
one factor where the loop runs along the branching.

## Main definitions

* `FusionTheory.FusionVertex.visitTwist`: the twist of a visit.

## Main results

* `FusionTheory.FusionVertex.exists_mirrorVisit`: the mirrored chords of a visit.
* `FusionTheory.FusionVertex.exists_visit_visitMatrix_eq`: the matrix of a visit.
* `FusionTheory.FusionVertex.noCross_mirror`: mirrored chords do not cross.
-/

namespace FusionTheory

open CombinatorialMapB Matrix SplittingVertex

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E]
  {T : FusionTheory M} (B : T.Braiding)

namespace FusionVertex

/-- The twist of a chord at its start: the middle of the root. -/
noncomputable def startTwist (s : M) (o : Bool) (x : Stop) : ℂ :=
  if x.corner = false ∧ x.leg = .root then turnPhase B o s else 1

/-- The twist of a chord at its end: the middle of a leg. -/
noncomputable def endTwist (s : M) (o : Bool) (x : Stop) : ℂ :=
  if x.corner = false ∧ x.leg ≠ .root then star (turnPhase B o s) else 1

omit [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E] in
/-- The twist between a chord and its mirror comes from its two ends. -/
theorem prod_stepScalar_steps (s : M) (c : Chord) :
    (c.steps.map (stepScalar B s)).prod =
      startTwist B s c.over c.src * endTwist B s c.over c.tgt := by
  obtain ⟨o, ⟨l, k, i⟩, ⟨l', k', i'⟩, h⟩ := c
  unfold Chord.steps Stop.legsPassed startTwist endTwist
  cases l <;> cases l' <;> cases k <;> cases k' <;>
    first
    | (simp at h; done)
    | (simp only [reduceCtorEq, if_false, if_true, Leg.next, true_and, false_and, ne_eq]
       try split_ifs
       all_goals simp [stepScalar, Leg.next, List.range_succ] at *
       all_goals simp_all [Prod.Lex.toLex_le_toLex, Bool.lt_iff])

variable (Γ : CombinatorialMapB D V E F) (b : {dir : E → D // Γ.IsBranching dir}) {P : Type*}
  (L : Γ.PlaquetteSystem P)

/-- The twist of a visit at a fusion vertex. -/
noncomputable def visitTwist (s : M) (x : Γ.SidePoint L.mid L.corner) : ℂ :=
  (bif exitAlong Γ b L x then turnPhase B (L.exitPoint x).2.2.1 s else 1) *
    (bif entryAlong Γ b L x then star (turnPhase B x.2.2.1 s) else 1)

variable {Γ b L}

omit [Fintype M] [DecidableEq M] [DecidableEq V] [DecidableEq E] in
/-- The two points across a corner have one mirror. -/
theorem mirrorStop_joinPoint (r : D) :
    ∀ {y : Γ.SidePoint L.mid L.corner}, y.2.1 = true →
      mirrorStop Γ r (joinPoint y) = mirrorStop Γ r y ∧ arrival Γ (joinPoint y) = arrival Γ y
  | ⟨_, true, _, _⟩, _ => ⟨rfl, rfl⟩
  | ⟨_, false, _, _⟩, h => by simp at h

variable (hΓ : Γ.IsTrivalent) {r : D} (hr : Γ.IsRoot b.1 r) (ho : b.1 (Γ.edge r) = r)
include hΓ

omit [Fintype M] [DecidableEq M] [DecidableEq V] [DecidableEq E] in
/-- At the vertex a dart is given by its leg. -/
theorem dart_leg {d : D} (hd : Γ.vert d = Γ.vert r) : dart Γ r (leg Γ r d) = d := by
  have n1 := hΓ.rot_ne r
  have n2 := hΓ.rot_rot_ne r
  have n3 := hΓ.rot_rot_ne_rot r
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd with rfl | rfl | rfl <;> simp [leg, dart, n1, n2, n3]

omit [Fintype M] [DecidableEq M] [DecidableEq V] [DecidableEq E] in
/-- The mirror of a chord of a visit joins no middle to itself. -/
theorem mirror_apart {y z : Γ.SidePoint L.mid L.corner} (hy : Γ.vert y.1 = Γ.vert r)
    (hz : Γ.vert z.1 = Γ.vert r) (h : y.2.1 = false → z.2.1 = false → z.1 ≠ y.1)
    (e : (mirrorStop Γ r z).leg = (mirrorStop Γ r y).leg) :
    ((mirrorStop Γ r z).corner || (mirrorStop Γ r y).corner) = true := by
  rcases hc : y.2.1 <;> rcases hc' : z.2.1 <;> simp [mirrorStop, hc, hc'] at e ⊢
  exact h hc hc' (by rw [← dart_leg hΓ hz, e, dart_leg hΓ hy])

include hr ho

omit [DecidableEq V] [DecidableEq E] in
/-- The mirrored chords of the first chords of a visit. -/
theorem exists_mirrorVisit_of_corners {x : Γ.SidePoint L.mid L.corner} (hx0 : x.2.1 = false)
    (hxv : Γ.vert x.1 = Γ.vert r) : ∀ n : ℕ,
    (∀ i < n, (L.chord (L.next^[i] x)).2.1 = true) →
    (n = 0 → (L.chord x).2.1 = false → (L.chord x).1 ≠ x.1) →
    ∃ v : Visit (mirrorStop Γ r (L.chord (L.next^[n] x))) (mirrorStop Γ r x),
      v.chords.map (fun c => (c.over, c.src, c.tgt)) = ((List.iterate L.next x (n + 1)).map
        fun y => (y.2.2.1, mirrorStop Γ r (L.chord y), mirrorStop Γ r y)).reverse ∧
      ((List.iterate L.next x (n + 1)).flatMap fun y => chordSteps Γ b L y (L.chord y)) ++
          arrival Γ (L.chord (L.next^[n] x)) = (v.walk.steps.map (mirrorStep Γ r)).reverse ∧
      ∀ s, walkScalar B s v.walk =
        startTwist B s (L.next^[n] x).2.2.1 (mirrorStop Γ r (L.chord (L.next^[n] x))) *
          endTwist B s x.2.2.1 (mirrorStop Γ r x)
  | 0, _, hs => by
    have hyv : Γ.vert (L.chord x).1 = Γ.vert r := (L.chord_vert x).trans hxv
    have ha := mirror_apart hΓ (L := L) hxv hyv fun _ h => hs rfl h
    refine ⟨.cons ⟨x.2.2.1, _, _, ha⟩ (.nil _), rfl, ?_, fun s => ?_⟩
    · have h := chordSteps_append_arrival hΓ hr ho hxv hyv ha
      rw [show arrival Γ x = [] by simp [arrival, hx0], List.nil_append] at h
      simpa [Visit.steps_walk, Visit.chords, List.iterate] using h
    · simp [walkScalar, Visit.steps_walk, Visit.chords, prod_stepScalar_steps]
  | n + 1, hc, _ => by
    obtain ⟨v, h1, h2, h3⟩ := exists_mirrorVisit_of_corners hx0 hxv n
      (fun i hi => hc i (by omega))
      (fun hn h => absurd (h.symm.trans (by subst hn; exact hc 0 Nat.one_pos)) (by simp))
    have hlast : (L.chord (L.next^[n] x)).2.1 = true := hc n n.lt_succ_self
    have hvi : ∀ i, i ≤ n + 1 → Γ.vert (L.next^[i] x).1 = Γ.vert r := by
      intro i
      induction i with
      | zero => exact fun _ => hxv
      | succ i ih =>
        intro hi
        rw [Function.iterate_succ_apply', PlaquetteSystem.next,
          joinPoint_dart_of_corner (hc i (by omega)), L.chord_vert, ih (by omega)]
    obtain ⟨e, ea⟩ := mirrorStop_joinPoint (L := L) r hlast
    have hy : L.next^[n + 1] x = joinPoint (L.chord (L.next^[n] x)) := by
      rw [Function.iterate_succ_apply']
      rfl
    have hy0 : (L.next^[n + 1] x).2.1 = true := by rw [hy, joinPoint_side, hlast]
    rw [← hy] at e ea
    have ha := mirror_apart hΓ (L := L) (hvi _ le_rfl) ((L.chord_vert _).trans (hvi _ le_rfl))
      fun h => absurd (hy0.symm.trans h) (by simp)
    have hstep := chordSteps_append_arrival hΓ hr ho (hvi _ le_rfl)
      ((L.chord_vert _).trans (hvi _ le_rfl)) ha
    rw [ea] at hstep
    have hcorn : (mirrorStop Γ r (L.chord (L.next^[n] x))).corner = true := hlast
    generalize mirrorStop Γ r (L.chord (L.next^[n] x)) = z at v h1 h2 h3 e hcorn
    subst e
    refine ⟨.cons ⟨(L.next^[n + 1] x).2.2.1, _, _, ha⟩ v, ?_, ?_, fun s => ?_⟩
    · rw [List.iterate_add L.next x (n + 1) 1, List.map_append, List.reverse_append, Visit.chords,
        List.map_cons, h1]
      rfl
    · rw [List.iterate_add L.next x (n + 1) 1, List.flatMap_append, List.append_assoc]
      rw [show List.iterate L.next (L.next^[n + 1] x) 1 = [L.next^[n + 1] x] from rfl,
        List.flatMap_singleton, hstep, ← List.append_assoc, h2, Visit.steps_walk,
        Visit.steps_walk, Visit.chords,
        List.flatMap_cons, List.map_append, List.reverse_append]
    · have hp := h3 s
      simp only [walkScalar, Visit.steps_walk, Visit.chords, List.flatMap_cons, List.map_append,
        List.prod_append] at hp ⊢
      rw [hp, prod_stepScalar_steps]
      simp only [startTwist, endTwist, hcorn, reduceCtorEq, false_and, if_false, mul_one, one_mul]

variable {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p) (hx0 : x.2.1 = false)
  (hxv : Γ.vert x.1 = Γ.vert r)
include hx hx0 hxv

omit [DecidableEq V] [DecidableEq E] hx in
/-- The sense of the loop at a leg: along where it comes in by a leg or goes out by the root. -/
theorem along_eq : entryAlong Γ b L x = decide (leg Γ r x.1 ≠ .root) ∧
    exitAlong Γ b L x = decide (leg Γ r (L.exitPoint x).1 = .root) := by
  have o1 : ¬ b.1 (Γ.edge (Γ.rot r)) = Γ.rot r := hr.1.1 ho
  have o2 : ¬ b.1 (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) := hr.2.1 ho
  have n1 := hΓ.rot_ne r
  have n2 := hΓ.rot_rot_ne r
  have n3 := hΓ.rot_rot_ne_rot r
  have key : ∀ d, Γ.vert d = Γ.vert r → (b.1 (Γ.edge d) = d ↔ leg Γ r d = .root) := by
    intro d hd
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd with rfl | rfl | rfl <;>
      simp [leg, ho, o1, o2, n1, n2, n3]
  exact ⟨by simp [entryAlong, key _ hxv],
    by simp [exitAlong, key _ ((L.vert_exitPoint hx0).trans hxv)]⟩

omit [DecidableEq V] [DecidableEq E] in
/-- A visit at a fusion vertex is the mirror of chords at a splitting vertex, run backwards. -/
theorem exists_mirrorVisit :
    ∃ v : Visit (mirrorStop Γ r (L.exitPoint x)) (mirrorStop Γ r x),
      v.chords.map (fun c => (c.over, c.src, c.tgt)) = ((L.visitPoints x).map
        fun y => (y.2.2.1, mirrorStop Γ r (L.chord y), mirrorStop Γ r y)).reverse ∧
      visitSteps Γ b L x = (v.walk.steps.map (mirrorStep Γ r)).reverse ∧
      ∀ s, walkScalar B s v.walk = visitTwist B Γ b L s x := by
  obtain ⟨h0, -⟩ := L.visitLength_spec hx0
  have hne := L.dart_ne_exitPoint_dart hx hx hx0 hx0
  obtain ⟨v, h1, h2, h3⟩ := exists_mirrorVisit_of_corners B hΓ hr ho (L := L) hx0 hxv
    (L.visitLength x - 1)
    (fun i hi => by
      have h := L.side_iterate_of_lt (x := x) i.succ_pos (by omega)
      rwa [Function.iterate_succ_apply', PlaquetteSystem.next, joinPoint_side] at h)
    (fun h _ e => hne (by rw [PlaquetteSystem.exitPoint, h]; exact e.symm))
  rw [Nat.sub_add_cancel h0] at h1 h2
  have he : arrival Γ (L.exitPoint x) = [] := by rw [arrival, L.exitPoint_side hx0]; rfl
  have h2' : visitSteps Γ b L x = (v.walk.steps.map (mirrorStep Γ r)).reverse := by
    refine Eq.trans ?_ h2
    exact ((congrArg (_ ++ ·) he).trans (List.append_nil _)).symm
  refine ⟨v, h1, h2', fun s => (h3 s).trans ?_⟩
  have hz : L.chord (L.next^[L.visitLength x - 1] x) = L.exitPoint x := rfl
  obtain ⟨ea, ez⟩ := along_eq hΓ hr ho hx0 hxv
  rw [visitTwist, ea, ez, ← L.chord_sheet (L.next^[L.visitLength x - 1] x), hz]
  simp [startTwist, endTwist, mirrorStop, hx0, L.exitPoint_side hx0, ite_not, Bool.cond_decide]

omit [DecidableEq V] [DecidableEq E] in
/-- **The matrix of a visit at a fusion vertex** is, between bent junctions, the transposed matrix
of the mirrored walk of the dual string, times its twist. -/
theorem exists_visit_visitMatrix_eq :
    ∃ v : Visit ⟨leg Γ r (L.exitPoint x).1, false, (L.exitPoint x).2.2.2.rev⟩
        ⟨leg Γ r x.1, false, x.2.2.2.rev⟩,
      v.chords.map (fun c => (c.over, c.src, c.tgt)) = ((L.visitPoints x).map
          fun y => (y.2.2.1, mirrorStop Γ r (L.chord y), mirrorStop Γ r y)).reverse ∧
        ∀ {s s' : M} (q : T.V s' s T.one), T.visitMatrix B Γ b L s x =
          visitTwist B Γ b L s x •
            (bendMatrix q (leg Γ r (L.exitPoint x).1, true) * (v.midWalk.matrix B s')ᵀ *
              (bendMatrix q (leg Γ r x.1, true))ᴴ) := by
  obtain ⟨v, h1, h2, h3⟩ := exists_mirrorVisit B hΓ hr ho hx hx0 hxv
  have ea : mirrorStop Γ r x = ⟨leg Γ r x.1, false, x.2.2.2.rev⟩ := by simp [mirrorStop, hx0]
  have ez : mirrorStop Γ r (L.exitPoint x) =
      ⟨leg Γ r (L.exitPoint x).1, false, (L.exitPoint x).2.2.2.rev⟩ := by
    simp [mirrorStop, L.exitPoint_side hx0]
  have hfit : seenPos Γ r (leg Γ r x.1, true) = (x.1, decide (b.1 (Γ.edge x.1) = x.1)) := by
    have o1 : ¬ b.1 (Γ.edge (Γ.rot r)) = Γ.rot r := hr.1.1 ho
    have o2 : ¬ b.1 (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) := hr.2.1 ho
    have n1 := hΓ.rot_ne r
    have n2 := hΓ.rot_rot_ne r
    have n3 := hΓ.rot_rot_ne_rot r
    generalize x.1 = d at hxv ⊢
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hxv with rfl | rfl | rfl <;>
      simp [leg, seenPos, dart, ho, o1, o2, n1, n2, n3]
  generalize mirrorStop Γ r x = sa, mirrorStop Γ r (L.exitPoint x) = sz at v h2 h3 ea ez
  subst ea ez
  refine ⟨v, h1, fun {s s'} q => ?_⟩
  have hL : T.visitMatrix B Γ b L s x =
      (v.walk.steps.map fun st => T.localStep B Γ b s (mirrorStep Γ r st)).prod := by
    rw [visitMatrix, h2, List.map_reverse, List.reverse_reverse, List.map_map]
    rfl
  have hw := prod_localStep_mul_bendMatrix hΓ hr ho B q v.walk
  rw [h3 s, ← hL] at hw
  have hsup := mul_bendMatrix_conjTranspose hΓ hr ho q (P := (leg Γ r x.1, true))
    (N := T.visitMatrix B Γ b L s x) fun X' X h => by
      rw [hfit]
      exact (fits_of_prod_ne_zero hΓ (visitSteps_isWalk L hΓ hx hx0) h).2.1
        (L.dart_ne_exitPoint_dart hx hx hx0 hx0)
  have e : ∀ (l : Leg) (i : ℕ), bendMatrix q (⟨l, false, i⟩ : Stop).pos = bendMatrix q (l, true) :=
    fun l i => congrArg (bendMatrix q) (Stop.pos_mid l i)
  rw [e, e] at hw
  rw [← hsup, ← Matrix.mul_assoc, hw, Matrix.smul_mul, v.matrix_midWalk]

omit hx hx0 hxv hr ho [DecidableEq V] [DecidableEq E] in
/-- Points of one sheet at the vertex with one mirror are equal. -/
theorem eq_of_mirrorStop_eq {y z : Γ.SidePoint L.mid L.corner} (hy : Γ.vert y.1 = Γ.vert r)
    (hz : Γ.vert z.1 = Γ.vert r) (hs : y.2.2.1 = z.2.2.1)
    (h : mirrorStop Γ r y = mirrorStop Γ r z) : y = z := by
  obtain ⟨d, k, o, i⟩ := y
  obtain ⟨d', k', o', i'⟩ := z
  simp only [mirrorStop, Stop.mk.injEq] at h
  obtain ⟨hd, rfl, hi⟩ := h
  obtain rfl : d = d' := by
    have key : ∀ {e e' : D}, Γ.vert e = Γ.vert r → Γ.vert e' = Γ.vert r →
        leg Γ r e = leg Γ r e' → e = e' := fun he he' h => by
      rw [← dart_leg hΓ he, h, dart_leg hΓ he']
    cases k
    · exact key hy hz hd
    · exact Γ.rot.injective (key ((Γ.vert_rot_apply _).trans hy) ((Γ.vert_rot_apply _).trans hz) hd)
  obtain rfl : o = o' := hs
  obtain rfl : i = i' := Fin.rev_injective (Fin.ext hi)
  rfl

omit hx hx0 hxv ho [DecidableEq V] [DecidableEq E] in
/-- The mirrors of two chords at a fusion vertex do not cross. -/
theorem noCross_mirror {y z : Γ.SidePoint L.mid L.corner} (hy : Γ.vert y.1 = Γ.vert r)
    (hz : Γ.vert z.1 = Γ.vert r) (h1 : z ≠ y) (h2 : z ≠ L.chord y) {c d : Chord}
    (hc : (c.over, c.src, c.tgt) = (y.2.2.1, mirrorStop Γ r (L.chord y), mirrorStop Γ r y))
    (hd : (d.over, d.src, d.tgt) = (z.2.2.1, mirrorStop Γ r (L.chord z), mirrorStop Γ r z)) :
    c.NoCross d := by
  simp only [Prod.mk.injEq] at hc hd
  intro hcd
  obtain ⟨co, cs, ct⟩ := hc
  obtain ⟨dov, dsrc, dtgt⟩ := hd
  rw [cs, ct, dsrc, dtgt]
  have hs : z.2.2.1 = y.2.2.1 := by rw [← co, ← dov, hcd]
  have hy' : Γ.vert (L.chord y).1 = Γ.vert r := (L.chord_vert y).trans hy
  have hz' : Γ.vert (L.chord z).1 = Γ.vert r := (L.chord_vert z).trans hz
  have sy : (L.chord y).2.2.1 = y.2.2.1 := L.chord_sheet y
  have sz : (L.chord z).2.2.1 = y.2.2.1 := (L.chord_sheet z).trans hs
  have ne : ∀ {v w : Γ.SidePoint L.mid L.corner}, Γ.vert v.1 = Γ.vert r → Γ.vert w.1 = Γ.vert r →
      v.2.2.1 = w.2.2.1 → v ≠ w → (mirrorStop Γ r v).rank ≠ (mirrorStop Γ r w).rank :=
    fun hv hw e hne h => hne (eq_of_mirrorStop_eq hΓ hv hw e (Stop.rank_injective h))
  have h1' : L.chord z ≠ y := fun e => h2 (by rw [← e, L.chord_chord])
  have h2' : L.chord z ≠ L.chord y := fun e => h1 (L.chord.injective e)
  have e1 := ne hy' hz' (sy.trans sz.symm) h2'.symm
  have e2 := ne hy' hz (sy.trans hs.symm) h2.symm
  have e3 := ne hy hz' sz.symm h1'.symm
  have e4 := ne hy hz hs.symm h1.symm
  refine ⟨⟨e1, e2, e3, e4⟩, ?_⟩
  have n1 := noncrossing_mirrorStop hΓ hr (L := L) (z := z) hy hz hs
  have n2 := noncrossing_mirrorStop hΓ hr (L := L) (z := L.chord z) hy hz' sz
  have n3 := noncrossing_mirrorStop hΓ hr (L := L) (x := L.chord y) (z := z) hy' hz
    (hs.trans sy.symm)
  have n4 := noncrossing_mirrorStop hΓ hr (L := L) (x := L.chord y) (z := L.chord z) hy' hz'
    (sz.trans sy.symm)
  simp only [L.chord_chord] at n1 n2 n3 n4
  generalize (mirrorStop Γ r (L.chord y)).rank = a at *
  generalize (mirrorStop Γ r y).rank = a' at *
  generalize (mirrorStop Γ r (L.chord z)).rank = c₁ at *
  generalize (mirrorStop Γ r z).rank = c₂ at *
  clear * - e1 e2 e3 e4 n1 n2 n3 n4
  rcases lt_or_gt_of_ne e1 with f1 | f1 <;> rcases lt_or_gt_of_ne e2 with f2 | f2 <;>
    rcases lt_or_gt_of_ne e3 with f3 | f3 <;> rcases lt_or_gt_of_ne e4 with f4 | f4 <;>
    simp [f1, f2, f3, f4, not_lt.2 f1.le, not_lt.2 f2.le, not_lt.2 f3.le, not_lt.2 f4.le] at *

end FusionVertex

end FusionTheory
