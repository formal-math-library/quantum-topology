/-
The moves of a visit at a fusion vertex, chord by chord.
-/
import Canon.Lemmas.LatticeConjectures.Modular.FusionChordScalar
import Canon.Lemmas.LatticeConjectures.Modular.FusionChordWalk
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Weight

/-!
# A visit at a fusion vertex chord by chord

The first chords of a visit at a fusion vertex mirror, run backwards, a walk from the mirror of
the last point reached to the mirror of the entry.  Undone, the walk grows by one move in the
sheet of the next chord, and the scalar of its turns and twists is the product of those of its
chords.

## Main results

* `LatticeConjectures.exists_prefixWalk`, `LatticeConjectures.prefixWalk_inv_zero`,
  `LatticeConjectures.prefixWalk_inv_succ`: the walks and their moves.
* `LatticeConjectures.prefixWalk_scalar`: their scalars.
* `LatticeConjectures.prefix_eq_visit`: the last one is that of the visit.
-/

open CategoryTheory MonoidalCategory BraidSlide CombinatorialMapB FusionTheory
  FusionTheory.SplittingVertex LatticeConjectures.PlaquetteCurves

universe u

namespace LatticeConjectures

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} (B : T.Braiding) {P : Type*}
  {L : PlaquetteCurves Γ P} {b : {dir : E → D // Γ.IsBranching dir}} {r : D}
  [DecidableEq E] [DecidableEq V] (hΓ : Γ.IsTrivalent) (hr : Γ.IsRoot b.1 r)
  (ho : b.1 (Γ.edge r) = r) {x : Γ.SidePoint L.mid L.corner}

omit [DecidableEq E] [DecidableEq V] in
/-- The first points of a visit. -/
theorem take_visitPoints {k : ℕ} (hk : k < L.visitLength x) :
    (L.visitPoints x).take (k + 1) = List.iterate L.next x (k + 1) := by
  obtain ⟨n, hn⟩ : ∃ n, L.visitLength x = k + 1 + n := ⟨_, (Nat.add_sub_cancel' hk).symm⟩
  rw [visitPoints, hn, List.iterate_add, List.take_left' (List.length_iterate ..)]

omit [DecidableEq E] [DecidableEq V] in
/-- The next point of a visit is across the corner of the last one. -/
theorem next_iterate_corner {k : ℕ} (hk : k + 1 < L.visitLength x) :
    (L.chord (L.next^[k] x)).2.1 = true ∧ (L.next^[k + 1] x).2.1 = true ∧
      (L.next^[k + 1] x).1 = (L.chord (L.next^[k] x)).1 ∧
      (L.next^[k + 1] x).2.2.1 = !(L.next^[k] x).2.2.1 := by
  have hs := L.side_iterate_of_lt (x := x) k.succ_pos hk
  have e : L.next^[k + 1] x = joinPoint (L.chord (L.next^[k] x)) :=
    Function.iterate_succ_apply' L.next k x
  have hc : (L.chord (L.next^[k] x)).2.1 = true := by rwa [e, joinPoint_side] at hs
  obtain ⟨h1, -, h3⟩ := joinPoint_corner hc
  exact ⟨hc, hs, e ▸ h1, by rw [e, h3, L.chord_sheet]⟩

variable (hx : x.2.1 = false) (hxv : Γ.vert x.1 = Γ.vert r)
include hxv

omit [DecidableEq E] [DecidableEq V] in
/-- The points of a visit are at its vertex. -/
theorem vert_iterate_eq {k : ℕ} (hk : k < L.visitLength x) :
    Γ.vert (L.next^[k] x).1 = Γ.vert r :=
  (L.vert_iterate_of_lt hk).trans hxv

include hΓ hr ho

omit [DecidableEq E] [DecidableEq V] in
/-- The walk of the first chord and of one chord more. -/
theorem exists_nextWalk {k : ℕ} (hk : k + 1 < L.visitLength x) :
    ∃ w : Walk
        (FusionVertex.leg Γ r (L.chord (L.next^[k + 1] x)).1,
          !((L.chord (L.next^[k + 1] x)).2.1 && decide ((L.chord (L.next^[k + 1] x)).1 ≠ r)))
        (FusionVertex.leg Γ r (L.chord (L.next^[k] x)).1,
          !((L.chord (L.next^[k] x)).2.1 && decide ((L.chord (L.next^[k] x)).1 ≠ r))),
      (w.steps.map (FusionVertex.mirrorStep Γ r)).reverse =
          (L.chordSteps b (L.next^[k + 1] x) (L.chord (L.next^[k + 1] x))).filterMap
            Sum.getLeft? ∧
        ∀ S A X : T.Obj, (Modular.walkHom B S A X w).inv =
          letI := B.braidedCategory
          (place (L.next^[k + 1] x).2.2.1 S [A, X]
              (gap (FusionVertex.leg Γ r (L.chord (L.next^[k] x)).1,
                !((L.chord (L.next^[k] x)).2.1 &&
                  decide ((L.chord (L.next^[k] x)).1 ≠ r))))).inv ≫
            (place (L.next^[k + 1] x).2.2.1 S [A, X] (gap (FusionVertex.leg Γ r
              (L.chord (L.next^[k + 1] x)).1, !((L.chord (L.next^[k + 1] x)).2.1 &&
                decide ((L.chord (L.next^[k + 1] x)).1 ≠ r))))).hom := by
  obtain ⟨hc, hs, hd, -⟩ := next_iterate_corner hk
  have h := exists_fusionChordWalk hΓ hr ho B (b := b) (vert_iterate_eq hxv hk)
  have e : (FusionVertex.leg Γ r (L.next^[k + 1] x).1,
      !((L.next^[k + 1] x).2.1 && decide ((L.next^[k + 1] x).1 ≠ r))) =
      (FusionVertex.leg Γ r (L.chord (L.next^[k] x)).1,
        !((L.chord (L.next^[k] x)).2.1 && decide ((L.chord (L.next^[k] x)).1 ≠ r))) := by
    simp only [hc, hs, hd]
  rwa [e] at h

omit [DecidableEq E] [DecidableEq V] in
include hx in
/-- **The walk of the first chords of a visit.** -/
theorem exists_prefixWalk : ∀ {k : ℕ}, k < L.visitLength x →
    ∃ u : Walk (FusionVertex.leg Γ r (L.chord (L.next^[k] x)).1,
          !((L.chord (L.next^[k] x)).2.1 && decide ((L.chord (L.next^[k] x)).1 ≠ r)))
        (FusionVertex.leg Γ r x.1, true),
      (u.steps.map (FusionVertex.mirrorStep Γ r)).reverse =
        (((L.visitPoints x).take (k + 1)).flatMap
          fun y => L.chordSteps b y (L.chord y)).filterMap Sum.getLeft?
  | 0, hk => by
    have h := chordSteps_isEndWalk (b := b) hΓ x (L.chord x) (L.chord_vert x)
    rw [← mirrorPos_point hΓ hr ho hxv, ← mirrorPos_point hΓ hr ho ((L.chord_vert x).trans hxv),
      show (FusionVertex.leg Γ r x.1, !(x.2.1 && decide (x.1 ≠ r))) =
        (FusionVertex.leg Γ r x.1, true) by simp [hx]] at h
    obtain ⟨w, hw⟩ := exists_mirrorWalk_of_isEndWalk hΓ _ _ _ h
    refine ⟨w, hw.trans ?_⟩
    rw [take_visitPoints hk]
    simp [List.iterate]
  | k + 1, hk => by
    obtain ⟨u, hu⟩ := exists_prefixWalk (k := k) (by omega)
    obtain ⟨hc, hs, hd, -⟩ := next_iterate_corner hk
    have hv := vert_iterate_eq hxv hk
    have h := chordSteps_isEndWalk (b := b) hΓ (L.next^[k + 1] x)
      (L.chord (L.next^[k + 1] x)) (L.chord_vert _)
    rw [← mirrorPos_point hΓ hr ho hv, ← mirrorPos_point hΓ hr ho ((L.chord_vert _).trans hv),
      show (FusionVertex.leg Γ r (L.next^[k + 1] x).1,
          !((L.next^[k + 1] x).2.1 && decide ((L.next^[k + 1] x).1 ≠ r))) =
        (FusionVertex.leg Γ r (L.chord (L.next^[k] x)).1,
          !((L.chord (L.next^[k] x)).2.1 && decide ((L.chord (L.next^[k] x)).1 ≠ r))) by
        simp only [hc, hs, hd]] at h
    obtain ⟨w, hw⟩ := exists_mirrorWalk_of_isEndWalk hΓ _ _ _ h
    refine ⟨w.append u, ?_⟩
    rw [Walk.steps_append, List.map_append, List.reverse_append, hu, hw,
      take_visitPoints (by omega), take_visitPoints hk, List.iterate_add _ _ (k + 1) 1,
      List.flatMap_append, List.filterMap_append]
    simp [List.iterate]

variable {k : ℕ}
  {u : Walk (FusionVertex.leg Γ r (L.chord (L.next^[k] x)).1,
      !((L.chord (L.next^[k] x)).2.1 && decide ((L.chord (L.next^[k] x)).1 ≠ r)))
    (FusionVertex.leg Γ r x.1, true)}
  (hu : (u.steps.map (FusionVertex.mirrorStep Γ r)).reverse =
    (((L.visitPoints x).take (k + 1)).flatMap
      fun y => L.chordSteps b y (L.chord y)).filterMap Sum.getLeft?)

omit [DecidableEq E] [DecidableEq V] hr ho hxv in
include hu in
/-- A walk of one chord more is that of the chord and that of the chords before. -/
theorem prefixWalk_eq_append (hk : k + 1 < L.visitLength x)
    {u' : Walk (FusionVertex.leg Γ r (L.chord (L.next^[k + 1] x)).1,
        !((L.chord (L.next^[k + 1] x)).2.1 && decide ((L.chord (L.next^[k + 1] x)).1 ≠ r)))
      (FusionVertex.leg Γ r x.1, true)}
    (hu' : (u'.steps.map (FusionVertex.mirrorStep Γ r)).reverse =
      (((L.visitPoints x).take (k + 2)).flatMap
        fun y => L.chordSteps b y (L.chord y)).filterMap Sum.getLeft?)
    {w : Walk
        (FusionVertex.leg Γ r (L.chord (L.next^[k + 1] x)).1,
          !((L.chord (L.next^[k + 1] x)).2.1 && decide ((L.chord (L.next^[k + 1] x)).1 ≠ r)))
        (FusionVertex.leg Γ r (L.chord (L.next^[k] x)).1,
          !((L.chord (L.next^[k] x)).2.1 && decide ((L.chord (L.next^[k] x)).1 ≠ r)))}
    (hw : (w.steps.map (FusionVertex.mirrorStep Γ r)).reverse =
      (L.chordSteps b (L.next^[k + 1] x) (L.chord (L.next^[k + 1] x))).filterMap Sum.getLeft?) :
    u' = w.append u := by
  refine walk_eq_of_map_mirrorStep (r := r) hΓ _ _ (List.reverse_injective ?_)
  rw [hu', Walk.steps_append, List.map_append, List.reverse_append, hu, hw,
    take_visitPoints (k := k + 1) hk, take_visitPoints (by omega),
    List.iterate_add _ _ (k + 1) 1, List.flatMap_append, List.filterMap_append]
  simp [List.iterate]

omit [DecidableEq E] [DecidableEq V] in
include hu hx in
/-- The moves of the first chord. -/
theorem prefixWalk_inv_zero (hk : k = 0) (S A X : T.Obj) :
    (Modular.walkHom B S A X u).inv =
      letI := B.braidedCategory
      (place x.2.2.1 S [A, X] (gap (FusionVertex.leg Γ r x.1, true))).inv ≫
        (place x.2.2.1 S [A, X] (gap (FusionVertex.leg Γ r (L.chord (L.next^[k] x)).1,
          !((L.chord (L.next^[k] x)).2.1 &&
            decide ((L.chord (L.next^[k] x)).1 ≠ r))))).hom := by
  subst hk
  have h := exists_fusionChordWalk hΓ hr ho B (b := b) (L := L) hxv
  rw [show (FusionVertex.leg Γ r x.1, !(x.2.1 && decide (x.1 ≠ r))) =
    (FusionVertex.leg Γ r x.1, true) by simp [hx]] at h
  obtain ⟨w, hw, hm⟩ := h
  obtain rfl : u = w := walk_eq_of_map_mirrorStep (r := r) hΓ _ _ (List.reverse_injective
    (hu.trans (Eq.trans (by rw [take_visitPoints (L.visitLength_spec hx).1]; simp [List.iterate])
      hw.symm)))
  exact hm S A X

omit [DecidableEq E] [DecidableEq V] in
include hu in
/-- The moves of one chord more. -/
theorem prefixWalk_inv_succ (hk : k + 1 < L.visitLength x)
    {u' : Walk (FusionVertex.leg Γ r (L.chord (L.next^[k + 1] x)).1,
        !((L.chord (L.next^[k + 1] x)).2.1 && decide ((L.chord (L.next^[k + 1] x)).1 ≠ r)))
      (FusionVertex.leg Γ r x.1, true)}
    (hu' : (u'.steps.map (FusionVertex.mirrorStep Γ r)).reverse =
      (((L.visitPoints x).take (k + 2)).flatMap
        fun y => L.chordSteps b y (L.chord y)).filterMap Sum.getLeft?) (S A X : T.Obj) :
    (Modular.walkHom B S A X u').inv =
      letI := B.braidedCategory
      (Modular.walkHom B S A X u).inv ≫
        (place (L.next^[k + 1] x).2.2.1 S [A, X]
            (gap (FusionVertex.leg Γ r (L.chord (L.next^[k] x)).1,
              !((L.chord (L.next^[k] x)).2.1 &&
                decide ((L.chord (L.next^[k] x)).1 ≠ r))))).inv ≫
          (place (L.next^[k + 1] x).2.2.1 S [A, X] (gap (FusionVertex.leg Γ r
            (L.chord (L.next^[k + 1] x)).1, !((L.chord (L.next^[k + 1] x)).2.1 &&
              decide ((L.chord (L.next^[k + 1] x)).1 ≠ r))))).hom := by
  obtain ⟨w, hw, hm⟩ := exists_nextWalk B hΓ hr ho hxv hk
  rw [prefixWalk_eq_append hΓ hu hk hu' hw, Modular.walkHom_append, Iso.trans_inv,
    hm S A X]

omit [DecidableEq E] [DecidableEq V] in
include hu hx in
/-- **The scalar of the first chords of a visit** is the product of those of the chords. -/
theorem prefixWalk_scalar (hk : k < L.visitLength x) (s : M) :
    turnFactor B s (((L.visitPoints x).take (k + 1)).flatMap
          fun y => L.chordSteps b y (L.chord y)) *
        FusionVertex.walkScalar B s u * u.phase B (T.dual s) =
      ∏ j ∈ Finset.range (k + 1),
        (if (L.next^[j] x).2.1 = true ∨ (L.next^[j] x).1 = r
          then turnPhase B (L.next^[j] x).2.2.1 s else 1) *
        (if Modular.wordKey L r true (L.next^[j] x) <
            Modular.wordKey L r true (L.chord (L.next^[j] x))
          then turnPhase B (!(L.next^[j] x).2.2.1) s else 1) := by
  induction k with
  | zero =>
    rw [take_visitPoints hk] at hu ⊢
    simp only [List.iterate, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at hu ⊢
    exact turnFactor_mul_walkScalar_mul_phase B hΓ hr ho s hxv ((L.chord_vert x).trans hxv)
      (L.chord_sheet x) (L.chord_ne x) u hu
  | succ k ih =>
    obtain ⟨u₀, hu₀⟩ := exists_prefixWalk hΓ hr ho hx hxv (b := b) (k := k) (by omega)
    obtain ⟨w, hw, -⟩ := exists_nextWalk B hΓ hr ho hxv hk
    have hv := vert_iterate_eq hxv hk
    rw [prefixWalk_eq_append hΓ hu₀ hk hu hw, Finset.prod_range_succ,
      ← ih (u := u₀) hu₀ (by omega), ← turnFactor_mul_walkScalar_mul_phase B hΓ hr ho s hv
        ((L.chord_vert _).trans hv) (L.chord_sheet _) (L.chord_ne _) w hw,
      take_visitPoints (k := k) (by omega), take_visitPoints hk, List.iterate_add _ _ (k + 1) 1,
      List.flatMap_append, turnFactor_append, FusionVertex.walkScalar, FusionVertex.walkScalar,
      FusionVertex.walkScalar, Walk.steps_append, List.map_append, List.prod_append,
      Walk.phase_append]
    simp only [List.iterate, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    ring

omit [DecidableEq E] [DecidableEq V] hΓ hr ho hxv in
include hx in
/-- All chords of a visit are its steps and lead to its exit. -/
theorem prefix_eq_visit (hk : k + 1 = L.visitLength x) :
    (((L.visitPoints x).take (k + 1)).flatMap fun y => L.chordSteps b y (L.chord y)) =
        L.visitSteps b x ∧
      (FusionVertex.leg Γ r (L.chord (L.next^[k] x)).1,
          !((L.chord (L.next^[k] x)).2.1 && decide ((L.chord (L.next^[k] x)).1 ≠ r))) =
        (FusionVertex.leg Γ r (L.exitPoint x).1, true) := by
  refine ⟨?_, ?_⟩
  · rw [List.take_of_length_le (by simp [visitPoints, hk])]
    rfl
  · have h := L.exitPoint_side hx
    rw [exitPoint, ← hk, Nat.add_sub_cancel] at h ⊢
    simp [h]

end LatticeConjectures
