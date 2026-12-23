/-
The scalar of the moves along one chord at a splitting vertex.
-/
import Canon.Lemmas.LatticeConjectures.Modular.HexagonWord
import Canon.Lemmas.LatticeConjectures.Modular.VisitWalk

/-!
# The scalar of a chord

An end that runs along a chord at a splitting vertex gets a twist from a turn on a middle and from
each swing back round the root. Together they cancel the twist of a start on the middle of the
root and the opposite twist of a chord whose start is first in the word of its hexagon.

## Main results

* `LatticeConjectures.Modular.turnFactor_mul_phase`
-/

open CategoryTheory CombinatorialMapB FusionTheory FusionTheory.SplittingVertex
  LatticeConjectures.PlaquetteCurves

universe u

namespace LatticeConjectures.Modular

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} (B : T.Braiding) {P₀ : Type*}
  {L : PlaquetteCurves Γ P₀} {b : {dir : E → D // Γ.IsBranching dir}} {r : D}

/-- **The scalar of a chord.** The turns and the twist of the walk along the steps of a chord at a
splitting vertex, times the twist of a start on the middle of the root and the opposite twist of
a start that is first in the word of the hexagon, are one. -/
theorem turnFactor_mul_phase (hΓ : Γ.IsTrivalent) (hr : Γ.IsRoot b.1 r)
    (hin : b.1 (Γ.edge r) ≠ r) (s : M) {y z : Γ.SidePoint L.mid L.corner}
    (hy : Γ.vert y.1 = Γ.vert r) (hz : Γ.vert z.1 = Γ.vert r) (ht : z.2.2.1 = y.2.2.1)
    (hzy : z ≠ y) {P Q : Pos} (w : Walk P Q)
    (hw : w.steps.map (localOf Γ r) = (L.chordSteps b y z).filterMap Sum.getLeft?) :
    turnFactor B s (L.chordSteps b y z) * w.phase B s *
        (if y.1 = r ∧ y.2.1 = false then turnPhase B y.2.2.1 s else 1) *
        (if wordKey L r false z < wordKey L r false y then turnPhase B (!y.2.2.1) s else 1) =
            1 := by
  have hphase : ∀ st : SplittingVertex.Step, st.phase B s = Sum.elim (fun _ => 1)
      (fun p : D × Bool × Bool => if p.1 = r ∧ p.2.2 then turnPhase B p.2.1 s else 1)
      (localOf Γ r st) := by
    rintro (l | ⟨l, o, back⟩)
    · cases l <;> rfl
    · cases l <;> cases back <;>
        simp [Step.phase, localOf, dartOf, hΓ.rot_ne r, hΓ.rot_rot_ne r]
  rw [Walk.phase_eq_prod, List.map_congr_left (fun st _ => hphase st), ← Function.comp_def,
    ← List.map_map, hw]
  obtain ⟨d, c, t, i⟩ := y
  obtain ⟨d', c', t', i'⟩ := z
  clear hphase hw w
  obtain rfl : t = t' := ht.symm
  obtain ⟨l, rfl⟩ := exists_dartOf_eq hΓ hy
  obtain ⟨l', rfl⟩ := exists_dartOf_eq hΓ hz
  have hne : l = l' → c = c' → (i : ℕ) ≠ i' := by
    rintro rfl rfl h
    exact hzy (by rw [Fin.ext h])
  have hroot : ∀ k, dartOf Γ r k = r ↔ k = .root := fun k =>
    (dartOf_injective hΓ r).eq_iff' rfl
  have hsnd : ∀ k, Γ.rot r = dartOf Γ r k ↔ .snd = k := fun k =>
    (show Γ.rot r = dartOf Γ r .snd from rfl) ▸ (dartOf_injective hΓ r).eq_iff
  have hθ : star (T.topologicalSpin B s) * T.topologicalSpin B s = 1 :=
    B.star_topologicalSpin_mul s
  have hθ' : T.topologicalSpin B s * star (T.topologicalSpin B s) = 1 := (mul_comm _ _).trans hθ
  clear hzy hy hz
  simp only [PlaquetteCurves.chordSteps, CombinatorialMapB.legsPassed, wordKey, sideNumber, hroot,
    hsnd, dir_dartOf_iff hr hin, (dartOf_injective hΓ r).eq_iff, rot_dartOf hΓ, rot_pow_dartOf hΓ]
  cases l <;> cases l' <;> cases c <;> cases c' <;>
    simp only [reduceCtorEq, if_false, if_true, Leg.next, true_and, false_and, and_true,
      and_false, ne_eq, not_true_eq_false, not_false_eq_true, cond_true, cond_false,
      Prod.Lex.toLex_lt_toLex, Bool.lt_iff, Bool.true_eq_false, Bool.false_eq_true,
      false_or, or_false] at * <;>
    split_ifs <;>
    simp [turnFactor, List.range_succ, List.filterMap_cons, Sum.getLeft?, Leg.next, turnPhase,
      dir_dartOf_iff hr hin, *] at * <;>
    first
      | omega
      | (cases t <;> simp [*])

end LatticeConjectures.Modular
