/-
Rotation invariant plane diagrams have periodic codes.
-/
import Canon.Lemmas.Links.LinkDiagram.InvariantLift
import Canon.Lemmas.Links.LinkDiagram.RotatedPieces
import Canon.Lemmas.StandardForms.PeriodicCongruence.RotationCover
import Canon.Lemmas.StandardForms.PeriodicCongruence.StateSum
import Canon.Published.LinkDiagram.PeriodicCover

/-!
# The code of a rotation invariant plane diagram

A plane diagram that the rotation by `2π / p` about the origin carries to itself is the projection
of a rotation invariant link. The projection of the quotient link is the quotient diagram, and the
code of the diagram is periodic, with the code of the quotient diagram as its quotient.

## Main results

* `Published.LinkDiagram.exists_periodicCover`: the periodic code.
-/

namespace Published.LinkDiagram

open _root_.Diagram StandardForms.PeriodicCongruence

/-- Every code is a periodic code of period one, with itself as quotient. -/
theorem nonempty_periodicCover_one (P : PD) : Nonempty (PeriodicCover 1 P P) :=
  ⟨{  pos := one_pos
      turn := 1
      proj := id
      turn_rot := fun d => rfl
      turn_edge := fun d => rfl
      turn_pow_eq_iff := by simp
      turn_mem_ball := fun k d hk => absurd (one_dvd k) hk
      proj_surjective := Function.surjective_id
      proj_eq_iff := by simp
      proj_rot := fun d => rfl
      proj_edge := fun d => rfl
      isOver_proj := fun d => rfl
      around := 0
      around_le := Nat.zero_le _
      loops_eq := by simp }⟩

/-- **The periodic code.** The code of a plane diagram that the rotation by `2π / p` carries to
itself is periodic of period `p`. -/
theorem exists_periodicCover {n p : ℕ} {D : PlaneDiagram n}
    (hD : D.IsRotationInvariant p) {P : PD} {o : P.Orientation} (hP : P.Presents o D) :
    ∃ Q : PD, Nonempty (PeriodicCover p P Q) := by
  obtain rfl | hp := (Nat.one_le_iff_ne_zero.2 hD.1.ne').eq_or_lt
  · exact ⟨P, nonempty_periodicCover_one P⟩
  obtain ⟨L, hL, hDL⟩ := exists_isProjectionOf_of_isRotationInvariant hD hp
  obtain ⟨m, L', hq⟩ := exists_quotient hL
  obtain ⟨D', hD'⟩ := StandardForms.PeriodicCongruence.exists_isProjectionOf_quotient hq hDL
  obtain ⟨π, φ, hsym, hφ, hpos, hper⟩ := hL.exists_symmetry
  obtain ⟨κ, ψ, hκ, hκπ, hκfib, hqe, hψ⟩ := exists_projection hq hsym hφ hpos hper
  obtain ⟨P', o', comp', par', h'⟩ := PD.exists_presents D'
  obtain ⟨comp, par, h⟩ := hP
  obtain ⟨C, -, hdeck, -, hloops⟩ := exists_cyclicCover_of_rotation hq hDL hD' hsym hφ hpos hper hκ
    hκπ hκfib hqe (fun i => (hψ i).1.differentiable (by simp)) (fun i => (hψ i).2.1)
    (fun i => (hψ i).2.2.1) (fun i => (hψ i).2.2.2) h h'
  have hp0 : p ≠ 0 := by omega
  let turn : Equiv.Perm P.Dart :=
    { toFun := C.deck
      invFun := C.deck^[p - 1]
      left_inv := fun d => by
        rw [← Function.iterate_succ_apply C.deck, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.le,
          C.deck_iterate]
      right_inv := fun d => by
        rw [← Function.iterate_succ_apply' C.deck, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.le,
          C.deck_iterate] }
  have hturn (k : ℕ) (d : P.Dart) : (turn ^ k) d = C.deck^[k] d := by
    rw [← Equiv.Perm.iterate_eq_pow]
    rfl
  have h0 (i : Fin n) (t : ℝ) : D i t ≠ 0 := hD.2.1 i t
  have hfix : C.fixedLoops ≤ P.loops := by
    rw [hloops, h.2.2.2.2.2.2]
    exact Finite.card_subtype_le _
  have hmul : p * C.fixedLoops = C.fixedLoops + (p - 1) * C.fixedLoops :=
    (congrArg (· * C.fixedLoops) (Nat.add_sub_cancel' hp.le).symm).trans
      (by simp only [add_mul, one_mul])
  have hle : C.fixedLoops ≤ P'.loops := by
    refine le_of_mul_le_mul_left ?_ (Nat.pos_of_ne_zero hp0)
    rw [← C.loops_add, hmul]
    exact Nat.add_le_add_right hfix _
  refine ⟨P', ⟨{
    pos := hD.1
    turn := turn
    proj := C.proj
    turn_rot := C.deck_rot
    turn_edge := C.deck_edge
    turn_pow_eq_iff := fun k d => ?_
    turn_mem_ball := fun k d hk hd => ?_
    proj_surjective := C.proj_surjective
    proj_eq_iff := fun d d' => ?_
    proj_rot := C.proj_rot
    proj_edge := C.proj_edge
    isOver_proj := C.proj_isOver
    around := C.fixedLoops
    around_le := hle
    loops_eq := ?_ }⟩⟩
  · rw [hturn]
    refine ⟨fun e => ?_, fun ⟨j, hj⟩ => ?_⟩
    · refine dvd_of_deckCrossing_iterate C (Complex.isPrimitiveRoot_exp p hp0)
        (planeToComplex_planeRotation p) h0 hdeck d.1 k ?_
      rw [← C.deck_iterate_fst, e]
    · rw [hj]
      exact Function.IsPeriodicPt.mul_const (C.deck_iterate d) j
  · -- the plane diagram and the crossings as points of the plane
    have hcpt : IsCompact (⋃ i, Set.range (D i)) := isCompact_iUnion fun i =>
      (D.periodic i).compact_of_continuous (by positivity) (D.contDiff i).continuous
    have hmem (c : P.Crossing) : D (comp (c, 0)) (par (c, 0)) ∈ ⋃ i, Set.range (D i) :=
      Set.mem_iUnion.2 ⟨_, _, rfl⟩
    have hback (j : ℕ) (e : P.Dart) : (planeRotation (2 * Real.pi / p))^[j]
        (D (comp ((C.deck^[j] e).1, 0)) (par ((C.deck^[j] e).1, 0))) =
          D (comp (e.1, 0)) (par (e.1, 0)) := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hdeck, ih]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero fun (e : k = 0) => hk (e ▸ dvd_zero p)
    rw [hturn, mem_ball_iff_mem_connectedComponentIn h] at hd
    rw [mem_ball_iff_mem_connectedComponentIn h, connectedComponentIn_eq hd]
    refine hback j (C.deck d) ▸ planeRotation_iterate_mem_connectedComponentIn hcpt ?_ hp0 ?_
      (hmem _) hk ?_ j
    · simpa using h0
    · rintro _ ⟨_, ⟨i, rfl⟩, t, rfl⟩
      exact Set.mem_iUnion.2 ⟨π i, φ i t, (hDL.map_planeRotation hsym i t).symm⟩
    · rw [hback, ← connectedComponentIn_eq hd]
      exact mem_connectedComponentIn (hmem _)
  · simp only [hturn]
    refine ⟨C.exists_iterate d d', ?_⟩
    rintro ⟨k, rfl⟩
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', C.proj_deck, ih]
  · have hadd := C.loops_add
    rw [← Nat.add_sub_cancel' hle, mul_add, hmul] at hadd
    omega

end Published.LinkDiagram
