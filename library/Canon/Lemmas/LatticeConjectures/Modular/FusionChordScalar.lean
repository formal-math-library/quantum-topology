/-
The scalar of the moves along one chord at a fusion vertex.
-/
import Canon.Lemmas.FusionTheory.Spin
import Canon.Lemmas.LatticeConjectures.Modular.FusionVisitWalk
import Canon.Lemmas.LatticeConjectures.Modular.HexagonWord

/-!
# The scalar of a chord at a fusion vertex

Run backwards, the steps of an end along a chord at a fusion vertex mirror the steps of a walk.
The twists of the walk and of the turns are the twist of a start on a corner or on the middle of
the root and the opposite twist of a chord whose start comes first in the rank of its hexagon.

## Main results

* `LatticeConjectures.turnFactor_mul_walkScalar_mul_phase`
-/

open CombinatorialMapB FusionTheory FusionTheory.SplittingVertex LatticeConjectures.PlaquetteCurves

universe u

namespace LatticeConjectures

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} (B : T.Braiding) {P : Type*}
  {L : PlaquetteCurves Γ P} {b : {dir : E → D // Γ.IsBranching dir}} {r : D}

/-- The twist of a step of the dual string and its scalar, on the mirrored step. -/
theorem stepScalar_mul_phase (hΓ : Γ.IsTrivalent) (r : D) (s : M) (st : SplittingVertex.Step) :
    FusionVertex.stepScalar B s st * st.phase B (T.dual s) =
      Sum.elim (fun _ => 1) (fun p : D × Bool × Bool =>
        if p.2.2 then (if p.1 = r then turnPhase B p.2.1 s else 1)
        else if p.1 = r then turnPhase B p.2.1 s else star (turnPhase B p.2.1 s))
      (FusionVertex.mirrorStep Γ r st) := by
  rcases st with l | ⟨l, o, back⟩
  · cases l <;> simp [FusionVertex.stepScalar, Step.phase, FusionVertex.mirrorStep]
  · cases l <;> cases back <;> simp [FusionVertex.stepScalar, Step.phase, FusionVertex.mirrorStep,
      FusionVertex.dart, turnPhase, B.topologicalSpin_dual, hΓ.rot_ne r, hΓ.rot_rot_ne r]

/-- **The scalar of a chord at a fusion vertex.** The turns and the twists of the walk of a chord
are the twist of a start on a corner or on the middle of the root times the opposite twist of a
chord whose start comes first in the rank of the hexagon. -/
theorem turnFactor_mul_walkScalar_mul_phase (hΓ : Γ.IsTrivalent) (hr : Γ.IsRoot b.1 r)
    (ho : b.1 (Γ.edge r) = r) (s : M) {y z : Γ.SidePoint L.mid L.corner}
    (hy : Γ.vert y.1 = Γ.vert r) (hz : Γ.vert z.1 = Γ.vert r) (ht : z.2.2.1 = y.2.2.1)
    (hzy : z ≠ y) {P Q : Pos} (w : Walk P Q)
    (hw : (w.steps.map (FusionVertex.mirrorStep Γ r)).reverse =
      (L.chordSteps b y z).filterMap Sum.getLeft?) :
    turnFactor B s (L.chordSteps b y z) * FusionVertex.walkScalar B s w * w.phase B (T.dual s) =
      (if y.2.1 = true ∨ y.1 = r then turnPhase B y.2.2.1 s else 1) *
        (if Modular.wordKey L r true y < Modular.wordKey L r true z
          then turnPhase B (!y.2.2.1) s else 1) := by
  let f : D ⊕ (D × Bool × Bool) → ℂ := Sum.elim (fun _ => 1) fun p =>
    if p.2.2 then (if p.1 = r then turnPhase B p.2.1 s else 1)
    else if p.1 = r then turnPhase B p.2.1 s else star (turnPhase B p.2.1 s)
  have hf : ∀ st : SplittingVertex.Step, FusionVertex.stepScalar B s st * st.phase B (T.dual s) =
      f (FusionVertex.mirrorStep Γ r st) := stepScalar_mul_phase B hΓ r s
  have hprod : ((w.steps.map (FusionVertex.mirrorStep Γ r)).map f).prod =
      (((L.chordSteps b y z).filterMap Sum.getLeft?).map f).prod := by
    rw [← hw, List.map_reverse, List.prod_reverse]
  rw [mul_assoc (turnFactor B s _), FusionVertex.walkScalar, Walk.phase_eq_prod,
    ← List.prod_map_mul, List.map_congr_left (fun st _ => hf st), ← Function.comp_def f,
    ← List.map_map, hprod]
  obtain ⟨d, c, t, i⟩ := y
  obtain ⟨d', c', t', i'⟩ := z
  obtain rfl : t = t' := ht.symm
  obtain ⟨l, rfl⟩ := exists_dartOf_eq hΓ hy
  obtain ⟨l', rfl⟩ := exists_dartOf_eq hΓ hz
  have hne : l = l' → c = c' → (i : ℕ) ≠ i' := by
    rintro rfl rfl h
    exact hzy (by rw [Fin.ext h])
  have hdir : ∀ k, b.1 (Γ.edge (dartOf Γ r k)) = dartOf Γ r k ↔ k = .root := by
    rintro (_ | _ | _) <;> simp [dartOf, ho, hr.1.1 ho, hr.2.1 ho]
  have hroot : ∀ k, dartOf Γ r k = r ↔ k = .root := fun k =>
    (dartOf_injective hΓ r).eq_iff' rfl
  have hsnd : ∀ k, Γ.rot r = dartOf Γ r k ↔ .snd = k := fun k =>
    (show Γ.rot r = dartOf Γ r .snd from rfl) ▸ (dartOf_injective hΓ r).eq_iff
  have hθ : star (T.topologicalSpin B s) * T.topologicalSpin B s = 1 :=
    B.star_topologicalSpin_mul s
  have hθ' : T.topologicalSpin B s * star (T.topologicalSpin B s) = 1 := (mul_comm _ _).trans hθ
  clear hzy hy hz hw hf hprod w
  simp only [f, PlaquetteCurves.chordSteps, CombinatorialMapB.legsPassed, Modular.wordKey,
    Modular.sideNumber, turnPhase, hroot, hsnd, hdir, (dartOf_injective hΓ r).eq_iff,
    rot_dartOf hΓ, rot_pow_dartOf hΓ, ne_eq]
  clear f hsnd ho hr ht hΓ
  cases l <;> cases l' <;>
    simp only [reduceCtorEq, if_false, if_true, Leg.next, true_and, false_and, List.range_succ,
      List.range_zero, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, Function.iterate_zero, id_eq, Nat.reduceEqDiff,
      Function.iterate_succ_apply, ne_eq, or_false, or_true] at hne ⊢ <;>
    cases c <;> cases c' <;>
    simp only [reduceCtorEq, if_false, if_true, true_and, false_and, and_true, and_false,
      cond_true, cond_false, not_true_eq_false, not_false_eq_true, lt_irrefl, forall_const,
      Prod.Lex.toLex_lt_toLex, Bool.lt_iff, Bool.true_eq_false, Bool.false_eq_true,
      false_or, or_false] at hne ⊢ <;>
    split_ifs <;>
    simp [turnFactor, List.range_succ, List.filterMap_cons, Sum.getLeft?, Leg.next,
      *] at * <;>
    first
      | omega
      | (cases t <;> simp [*])

end LatticeConjectures
