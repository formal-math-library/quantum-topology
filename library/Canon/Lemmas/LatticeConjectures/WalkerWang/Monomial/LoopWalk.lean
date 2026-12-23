import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Walk
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Weight

/-!
# The curve of a plaquette as a walk

The steps along a chord carry the end of a string from the left side of its first point to the
left side of its last one, and so the steps along the whole curve of a plaquette are a walk that
ends on the other dart of the edge where it started.

## Main results

* `LatticeConjectures.PointedLift.isWalk_chordSteps`: the steps of one chord.
* `LatticeConjectures.PointedLift.isWalk_loopSteps`: the steps of a curve.
-/

namespace LatticeConjectures.PointedLift

open FusionTheory CombinatorialMapB

universe u

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P)
  (b : {dir : E → D // Γ.IsBranching dir})

/-- The position of an end at a point: the counterclockwise side of the dart at a corner, and the
left side of the edge at a middle. -/
def pointPosition (x : Γ.SidePoint L.mid L.corner) : D × Bool :=
  (x.1, bif x.2.1 then true else leftSide Γ b.1 x.1)

omit [DecidableEq E] in
/-- The position at a corner. -/
theorem pointPosition_corner {x : Γ.SidePoint L.mid L.corner} (h : x.2.1 = true) :
    pointPosition L b x = (x.1, true) := by
  simp [pointPosition, h]

omit [DecidableEq E] in
/-- The position at the middle of an edge. -/
theorem pointPosition_middle {x : Γ.SidePoint L.mid L.corner} (h : x.2.1 = false) :
    pointPosition L b x = (x.1, leftSide Γ b.1 x.1) := by
  simp [pointPosition, h]

omit [DecidableEq E] in
/-- **The steps of a chord are a walk** between the positions at its ends, whatever edges are
open to crossing. -/
theorem isWalk_chordSteps {x y : Γ.SidePoint L.mid L.corner} (hv : Γ.vert y.1 = Γ.vert x.1)
    (e₀ : E) (S : E → Prop) :
    IsWalk Γ b.1 e₀ S (pointPosition L b x) (L.chordSteps b x y) (pointPosition L b y) := by
  have hy := L.trivalent.rot_pow_legsPassed hv
  unfold PlaquetteCurves.chordSteps
  by_cases hturn : legsPassed x y = 0 ∧ x.2.1 = false ∧ y.2.1 = false
  · rw [if_pos hturn]
    obtain ⟨hn, hx, hy'⟩ := hturn
    rw [hn, pow_zero, Equiv.Perm.one_apply] at hy
    rw [pointPosition_middle L b hx, pointPosition_middle L b hy', ← hy]
    by_cases ho : b.1 (Γ.edge x.1) = x.1
    · rw [if_pos ho]
      exact .nil _
    · rw [if_neg ho]
      exact .turn (.nil _)
  · rw [if_neg hturn]
    have hpre : IsWalk Γ b.1 e₀ S (pointPosition L b x)
        (if x.2.1 = false ∧ b.1 (Γ.edge x.1) ≠ x.1 then
          [(Sum.inl (Sum.inr (x.1, x.2.2.1, false)) : LoopStep D)] else []) (x.1, true) := by
      unfold pointPosition leftSide
      by_cases hx : x.2.1 = false
      · by_cases hox : b.1 (Γ.edge x.1) = x.1
        · rw [if_neg fun h => h.2 hox]
          simp only [hx, cond_false, decide_eq_true hox]
          exact .nil _
        · rw [if_pos ⟨hx, hox⟩]
          simp only [hx, cond_false, decide_eq_false hox]
          exact .swing (.nil _)
      · rw [if_neg fun h => hx h.1]
        simp only [Bool.eq_true_of_not_eq_false hx, cond_true]
        exact .nil _
    refine hpre.append Γ b.1 ?_
    generalize hn : legsPassed x y = n at hy hturn ⊢
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · -- no leg is passed, so the chord joins two points of one dart, the second a corner
      subst h0
      rw [pow_zero, Equiv.Perm.one_apply] at hy
      have hxy : y.2.1 = true := Bool.eq_true_of_not_eq_false fun hy' => by
        by_cases hx : x.2.1 = false
        · exact hturn ⟨rfl, hx, hy'⟩
        · simp [legsPassed, hy, Bool.eq_true_of_not_eq_false hx, hy',
            Prod.Lex.toLex_lt_toLex] at hn
      rw [pointPosition_corner L b hxy]
      simp only [List.range_zero, List.flatMap_nil]
      rw [← hy]
      exact .nil _
    have key : ∀ k, k ≤ n → IsWalk Γ b.1 e₀ S (x.1, true)
        ((List.range k).flatMap fun j =>
          (Sum.inl (Sum.inl ((Γ.rot ^ j) x.1)) : LoopStep D) ::
            if j + 1 = n ∧ y.2.1 = false then
              if b.1 (Γ.edge y.1) = y.1 then [Sum.inl (Sum.inr (y.1, x.2.2.1, false))] else []
            else [Sum.inl (Sum.inr ((Γ.rot ^ (j + 1)) x.1, x.2.2.1, true))])
        ((Γ.rot ^ k) x.1, if k = n then (pointPosition L b y).2 else true) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [if_neg (Nat.ne_of_lt h0)]
        simp only [List.range_zero, List.flatMap_nil, pow_zero, Equiv.Perm.one_apply]
        exact .nil _
      | succ j ih =>
        intro hj
        rw [List.range_succ, List.flatMap_append]
        refine (ih (by omega)).append Γ b.1 ?_
        rw [if_neg (Nat.ne_of_lt (by omega : j < n))]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine .slide ?_
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
        by_cases hlast : j + 1 = n
        · rw [if_pos hlast, show (Γ.rot ^ (j + 1)) x.1 = y.1 from hlast ▸ hy]
          by_cases hy' : y.2.1 = false
          · rw [if_pos ⟨hlast, hy'⟩, pointPosition_middle L b hy', leftSide]
            by_cases hoy : b.1 (Γ.edge y.1) = y.1
            · rw [if_pos hoy, decide_eq_true hoy]
              exact .swing (.nil _)
            · rw [if_neg hoy, decide_eq_false hoy]
              exact .nil _
          · rw [if_neg fun h => hy' h.2,
              pointPosition_corner L b (Bool.eq_true_of_not_eq_false hy')]
            exact .swing (.nil _)
        · rw [if_neg fun h => hlast h.1, if_neg hlast]
          exact .swing (.nil _)
    have hlast := key n le_rfl
    rw [hy, if_pos rfl] at hlast
    exact hlast

/-- The edges along which the curve of `p` runs. -/
def RunsAlong (p : P) (e : E) : Prop :=
  ∃ x ∈ L.loop p, x.2.1 = false ∧ Γ.edge x.1 = e

/-- **The steps along the curve of a plaquette are a walk** from the first point to the other
dart of its edge. -/
theorem isWalk_loopSteps (p : P) :
    IsWalk Γ b.1 (Γ.edge (L.start p).1) (RunsAlong L p)
      ((L.start p).1, leftSide Γ b.1 (L.start p).1) (L.loopSteps b p)
      (Γ.flip (L.start p).1, leftSide Γ b.1 (Γ.flip (L.start p).1)) := by
  have hper : 0 < Function.minimalPeriod L.next (L.start p) :=
    Function.minimalPeriod_pos_of_mem_periodicPts
      (L.isCurveFamily.next_injective.mem_periodicPts (L.start p))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hper.ne'
  have hmem : ∀ k, k ≤ m → L.next^[k] (L.start p) ∈ L.loop p := fun k hk =>
    List.mem_iterate.2 ⟨k, by omega, rfl⟩
  have key : ∀ k, k ≤ m → IsWalk Γ b.1 (Γ.edge (L.start p).1) (RunsAlong L p)
      (pointPosition L b (L.start p))
      ((List.iterate L.next (L.start p) (k + 1)).flatMap fun x =>
        L.passSteps b p x ++ L.chordSteps b x (L.chord x))
      (pointPosition L b (L.chord (L.next^[k] (L.start p)))) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [PlaquetteCurves.passSteps, List.iterate, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ne_eq, not_true_eq_false, false_and, if_false, List.nil_append,
        Function.iterate_zero_apply]
      exact isWalk_chordSteps L b (L.chord_vert _) _ _
    | succ k ih =>
      intro hk
      rw [List.iterate_add, List.flatMap_append]
      refine (ih (by omega)).append Γ b.1 ?_
      simp only [PlaquetteCurves.passSteps, List.iterate, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      set x := L.next^[k + 1] (L.start p) with hxdef
      set y := L.chord (L.next^[k] (L.start p)) with hydef
      have hxy : x = joinPoint y := by rw [hxdef, Function.iterate_succ_apply']; rfl
      have hne : x ≠ L.start p := fun h =>
        Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.succ_ne_zero k) (by omega) h
      have hside : x.2.1 = y.2.1 := hxy ▸ joinPoint_side y
      rcases Bool.eq_false_or_eq_true y.2.1 with hy | hy
      swap
      · rw [hy] at hside
        have hdart : x.1 = Γ.flip y.1 := hxy ▸ joinPoint_dart_of_mid hy
        have hedge : Γ.edge x.1 = Γ.edge y.1 := by rw [hdart, Γ.edge_flip_apply]
        have hw := isWalk_chordSteps L b (L.chord_vert x) (Γ.edge (L.start p).1) (RunsAlong L p)
        rw [pointPosition_middle L b hside, hdart] at hw
        rw [pointPosition_middle L b hy]
        by_cases he : Γ.edge x.1 = Γ.edge (L.start p).1
        · rw [if_pos ⟨hne, hside, he⟩, List.singleton_append, he, hdart]
          exact .pass (hedge.symm.trans he) hw
        · rw [if_neg fun h => he h.2.2, List.nil_append]
          exact .middle (fun h => he (hedge.trans h)) ⟨x, hmem _ hk, hside, hedge⟩ hw
      · rw [hy] at hside
        have hdart : x.1 = y.1 := hxy ▸ joinPoint_dart_of_corner hy
        have hw := isWalk_chordSteps L b (L.chord_vert x) (Γ.edge (L.start p).1) (RunsAlong L p)
        rw [pointPosition_corner L b hside, hdart] at hw
        rw [pointPosition_corner L b hy,
          if_neg fun h => Bool.noConfusion (hside.symm.trans h.2.1), List.nil_append]
        exact hw
  have h := key m le_rfl
  have hend : joinPoint (L.chord (L.next^[m] (L.start p))) = L.start p := by
    have h1 := Function.iterate_minimalPeriod (f := L.next) (x := L.start p)
    rw [hm, Function.iterate_succ_apply'] at h1
    exact h1
  set y := L.chord (L.next^[m] (L.start p))
  have hy : y.2.1 = false := by rw [← joinPoint_side y, hend, L.start_mid]
  have hdart : Γ.flip (L.start p).1 = y.1 := by
    rw [← hend, joinPoint_dart_of_mid hy, Γ.flip_flip]
  rw [pointPosition_middle L b (L.start_mid p), pointPosition_middle L b hy, ← hdart] at h
  unfold PlaquetteCurves.loopSteps PlaquetteCurves.loop
  rw [hm]
  exact h

omit [DecidableEq E] in
/-- A walk slides only round corners at vertices that it visits: the slides of a chord are at the
vertex of its first point. -/
theorem vert_slide_chordSteps {x y : Γ.SidePoint L.mid L.corner} {d : D}
    (h : Sum.inl (Sum.inl d) ∈ L.chordSteps b x y) : Γ.vert d = Γ.vert x.1 := by
  unfold PlaquetteCurves.chordSteps at h
  by_cases hturn : legsPassed x y = 0 ∧ x.2.1 = false ∧ y.2.1 = false
  · rw [if_pos hturn] at h
    split_ifs at h <;> simp at h
  · rw [if_neg hturn, List.mem_append] at h
    rcases h with h | h
    · split_ifs at h <;> simp at h
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 h
      rcases List.mem_cons.1 hj with hj | hj
      · rw [Sum.inl.inj (Sum.inl.inj hj), Γ.vert_rot_pow_apply]
      · split_ifs at hj <;> simp at hj

/-- The slides along a curve are round corners at vertices of the curve. -/
theorem vert_slide_loopSteps [DecidableEq V] {p : P} {d : D}
    (h : Sum.inl (Sum.inl d) ∈ L.loopSteps b p) : Γ.vert d ∈ L.plaquetteVertices p := by
  obtain ⟨x, hx, hd⟩ := List.mem_flatMap.1 h
  rcases List.mem_append.1 hd with hd | hd
  · split_ifs at hd <;> simp at hd
  · exact List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, (vert_slide_chordSteps L b hd).symm⟩)

end LatticeConjectures.PointedLift
