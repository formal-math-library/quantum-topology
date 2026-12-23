/-
Curls, bigons and smoothings of the standard small diagrams.
-/
import Canon.Diagram.Skein
import Canon.Lemmas.Diagram.ExampleCodes
import Canon.Lemmas.Diagram.ExamplePlanar
import Mathlib.Tactic.LinearCombination

/-!
# Curls, bigons and smoothings of the standard small diagrams

The skein trees that compute the Kauffman polynomial, its Dubrovnik form and the Q polynomial of
the unknot with one crossing, of the Hopf link and of the left-handed trefoil use a handful of
facts about the standard codes of these diagrams: which of them is obtained from which by adding
a curl or a bigon, and what the two smoothings of one crossing are.  This file proves these facts,
each by exhibiting the darts and the relabelling involved.

The codes are built here from the arc tables of `Canon.Lemmas.Diagram.ExampleCodes`; they are the
codes of the same names in `Diagram.Example`, to which the statements apply as they stand.

`LinkPoly.KauffmanWitness.skein_values` then runs through the skein trees once, for any function
on diagrams that obeys rules of the shape of Kauffman's: the relation between the four diagrams at
a crossing is taken with a sign `ε`, which is `1` for the Kauffman polynomial and `-1` for its
Dubrovnik form.
-/

namespace LinkPoly

namespace KauffmanWitness

open Diagram

/-- The crossingless diagram of `k` disjoint circles. -/
def unlink (k : ℕ) : PD :=
  ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, k⟩

/-- The round circle. -/
def unknot : PD := unlink 1

/-- The diagram of the unknot with one positive crossing. -/
def kink : PD :=
  ⟨1, Example.kinkEdge, Example.kinkEdge_edge, Example.kinkEdge_ne,
    PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩

/-- The diagram of the unknot with one negative crossing. -/
def kinkNeg : PD :=
  ⟨1, Example.kinkEdge, Example.kinkEdge_edge, Example.kinkEdge_ne,
    PD.overOfOdd (fun _ => false), PD.overOfOdd_rot _, 0⟩

/-- The standard diagram of the Hopf link, with two crossings. -/
def hopf : PD :=
  ⟨2, Example.hopfEdge, Example.hopfEdge_edge, Example.hopfEdge_ne,
    PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩

/-- The standard diagram of the left-handed trefoil, with three crossings. -/
def trefoilLeft : PD :=
  ⟨3, Example.trefoilEdge, Example.trefoilEdge_edge, Example.trefoilEdge_ne,
    PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩

/-- Two diagrams without crossings and with the same number of components differ by a
relabelling. -/
theorem iso_of_numCrossings_eq_zero {D D' : PD} (h : D.numCrossings = 0)
    (h' : D'.numCrossings = 0) (hl : D.loops = D'.loops) : D.Iso D' :=
  ⟨hl, (finCongr h).trans (finCongr h'.symm), fun _ => 0,
    fun c => absurd c.2 (by omega), fun c => absurd c.2 (by omega)⟩

/-- Diagrams without crossings can be drawn on the sphere. -/
theorem isPlanar_unlink (k : ℕ) : (unlink k).IsPlanar :=
  (by decide : (unlink 0).IsPlanar)

/-- The diagram of the unknot with one positive crossing, and those obtained from it by changing
or smoothing the crossing, can be drawn on the sphere. -/
theorem isPlanar_kink : kink.IsPlanar ∧ (kink.crossingChange (0 : Fin 1)).IsPlanar ∧
    (kink.resolve (0 : Fin 1) false).IsPlanar ∧ (kink.resolve (0 : Fin 1) true).IsPlanar := by
  decide

/-- The diagram of the unknot with one negative crossing can be drawn on the sphere. -/
theorem isPlanar_kinkNeg : kinkNeg.IsPlanar := by
  decide

/-- The standard diagram of the Hopf link, and those obtained from it by changing or smoothing
its first crossing, can be drawn on the sphere. -/
theorem isPlanar_hopf : hopf.IsPlanar ∧ (hopf.crossingChange (0 : Fin 2)).IsPlanar ∧
    (hopf.resolve (0 : Fin 2) false).IsPlanar ∧ (hopf.resolve (0 : Fin 2) true).IsPlanar := by
  decide

/-- The standard diagram of the left-handed trefoil, and those obtained from it by changing or
smoothing its first crossing, can be drawn on the sphere. -/
theorem isPlanar_trefoilLeft :
    trefoilLeft.IsPlanar ∧ (trefoilLeft.crossingChange (0 : Fin 3)).IsPlanar ∧
    (trefoilLeft.resolve (0 : Fin 3) false).IsPlanar ∧
    (trefoilLeft.resolve (0 : Fin 3) true).IsPlanar := by
  decide

/-- The diagram of the unknot with one positive crossing is the round circle with a positive
curl added. -/
theorem addsCurl_unknot_kink : PD.AddsCurl true unknot kink := by
  refine ⟨(⟨0, by decide⟩, 0), ?_, ?_, fun x => absurd x.2 (Nat.not_lt_zero _),
    fun x => absurd x.2 (Nat.not_lt_zero _), ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The diagram of the unknot with one negative crossing is the round circle with a negative curl
added. -/
theorem addsCurl_unknot_kinkNeg : PD.AddsCurl false unknot kinkNeg := by
  refine ⟨(⟨0, by decide⟩, 0), ?_, ?_, fun x => absurd x.2 (Nat.not_lt_zero _),
    fun x => absurd x.2 (Nat.not_lt_zero _), ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Changing the crossing of the diagram of the unknot with one positive crossing gives the round
circle with a negative curl added. -/
theorem addsCurl_unknot_kink_crossingChange :
    PD.AddsCurl false unknot (kink.crossingChange (0 : Fin 1)) := by
  refine ⟨(⟨0, by decide⟩, 0), ?_, ?_, fun x => absurd x.2 (Nat.not_lt_zero _),
    fun x => absurd x.2 (Nat.not_lt_zero _), ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The `A`-smoothing of a positive curl on a circle gives two circles, and its `B`-smoothing
gives one. -/
theorem resolve_kink : (kink.resolve (0 : Fin 1) false).numCrossings = 0 ∧
    (kink.resolve (0 : Fin 1) false).loops = 2 ∧
    (kink.resolve (0 : Fin 1) true).numCrossings = 0 ∧
    (kink.resolve (0 : Fin 1) true).loops = 1 := by
  decide

/-- The standard diagram of the Hopf link with its first crossing changed is the diagram of two
disjoint circles with one pushed over the other. -/
theorem addsBigon_unlink_hopf_crossingChange :
    PD.AddsBigon (unlink 2) (hopf.crossingChange (0 : Fin 2)) := by
  refine ⟨(⟨0, by decide⟩, 0), (⟨1, by decide⟩, 2), ?_, ?_, ?_, ?_,
    fun x => absurd x.2 (Nat.not_lt_zero _), fun x => absurd x.2 (Nat.not_lt_zero _),
    ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The `A`-smoothing of the first crossing of the standard diagram of the Hopf link is the round
circle with a positive curl added. -/
theorem addsCurl_unknot_hopf_resolve_false :
    PD.AddsCurl true unknot (hopf.resolve (0 : Fin 2) false) := by
  refine ⟨(⟨0, by decide⟩, 0), ?_, ?_, fun x => absurd x.2 (Nat.not_lt_zero _),
    fun x => absurd x.2 (Nat.not_lt_zero _), ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The `B`-smoothing of the first crossing of the standard diagram of the Hopf link is the round
circle with a negative curl added. -/
theorem addsCurl_unknot_hopf_resolve_true :
    PD.AddsCurl false unknot (hopf.resolve (0 : Fin 2) true) := by
  refine ⟨(⟨0, by decide⟩, 1), ?_, ?_, fun x => absurd x.2 (Nat.not_lt_zero _),
    fun x => absurd x.2 (Nat.not_lt_zero _), ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The standard diagram of the left-handed trefoil with its first crossing changed is the
diagram of the unknot with one negative crossing with one strand pushed over another. -/
theorem addsBigon_kinkNeg_trefoilLeft_crossingChange :
    PD.AddsBigon kinkNeg (trefoilLeft.crossingChange (0 : Fin 3)) := by
  refine ⟨(⟨0, by decide⟩, 0), (⟨1, by decide⟩, 2), ?_, ?_, ?_, ?_, fun _ => ⟨2, by decide⟩,
    fun _ => 1, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The `A`-smoothing of the first crossing of the standard diagram of the left-handed trefoil is
the diagram of the unknot with one positive crossing with a second positive curl added. -/
theorem addsCurl_kink_trefoilLeft_resolve_false :
    PD.AddsCurl true kink (trefoilLeft.resolve (0 : Fin 3) false) := by
  refine ⟨(⟨0, by decide⟩, 2), ?_, ?_, fun _ => ⟨1, by decide⟩, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide

/-- The `B`-smoothing of the first crossing of the standard diagram of the left-handed trefoil is
the standard diagram of the Hopf link. -/
theorem iso_hopf_trefoilLeft_resolve_true : hopf.Iso (trefoilLeft.resolve (0 : Fin 3) true) := by
  refine ⟨?_, Equiv.refl (Fin 2), fun _ => 0, ?_, ?_⟩ <;> decide

/-- An orientation of the diagram of the unknot with one positive crossing. -/
def kinkOrientation : kink.Orientation :=
  ⟨fun d => decide (d.2 = 1 ∨ d.2 = 2), by decide, by decide, fun i => i.elim0⟩

/-- The diagram of the unknot with one positive crossing has writhe `1`. -/
theorem writhe_kinkOrientation : kink.writhe kinkOrientation = 1 := by
  decide

/-- An orientation of the standard diagram of the left-handed trefoil. -/
def trefoilLeftOrientation : trefoilLeft.Orientation :=
  ⟨fun d => decide (d.2 = 2 ∨ d.2 = 3), by decide, by decide, fun i => i.elim0⟩

/-- The standard diagram of the left-handed trefoil has writhe `-3`. -/
theorem writhe_trefoilLeftOrientation : trefoilLeft.writhe trefoilLeftOrientation = -3 := by
  decide

/-- **The skein trees of the small diagrams.**  Let `Λ` be a function on diagrams, with values in
a commutative ring, that is unchanged by relabellings and by the second and third Reidemeister
moves, takes the value `1` on a circle, is multiplied by `a` by a positive curl and by `b` by a
negative one, and satisfies `Λ(D₊) + ε Λ(D₋) = z (Λ(D₀) + ε Λ(D∞))` at every crossing.  Then its
values on the diagrams of the unknot with one crossing are `a` and `b`, and its values on two
circles, on the Hopf link and on the left-handed trefoil satisfy the three equations obtained by
applying the relation at one crossing of the positive curl, of the Hopf link and of the
trefoil. -/
theorem skein_values {R : Type*} [CommRing R] (Λ : PD → R) (a b z ε : R)
    (hinv : ∀ D D' : PD, D.IsPlanar → D'.IsPlanar →
      (D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') → Λ D = Λ D')
    (hone : ∀ D : PD, D.numCrossings = 0 → D.loops = 1 → Λ D = 1)
    (hpos : ∀ D D' : PD, D.IsPlanar → D'.IsPlanar → D.AddsCurl true D' → Λ D' = a * Λ D)
    (hneg : ∀ D D' : PD, D.IsPlanar → D'.IsPlanar → D.AddsCurl false D' → Λ D' = b * Λ D)
    (hrel : ∀ Dp Dm D0 Di : PD, Dp.IsPlanar → Dm.IsPlanar → D0.IsPlanar → Di.IsPlanar →
      PD.IsKauffmanQuadruple Dp Dm D0 Di → Λ Dp + ε * Λ Dm = z * (Λ D0 + ε * Λ Di)) :
    Λ kink = a ∧ Λ kinkNeg = b ∧ z * Λ (unlink 2) = a + ε * b - ε * z ∧
      Λ hopf + ε * Λ (unlink 2) = z * (a + ε * b) ∧
      Λ trefoilLeft + ε * b = z * (a * a + ε * Λ hopf) := by
  have hU : Λ unknot = 1 := hone unknot rfl rfl
  have hk : Λ kink = a := by
    rw [hpos unknot kink (isPlanar_unlink 1) isPlanar_kink.1 addsCurl_unknot_kink, hU, mul_one]
  have hkn : Λ kinkNeg = b := by
    rw [hneg unknot kinkNeg (isPlanar_unlink 1) isPlanar_kinkNeg addsCurl_unknot_kinkNeg, hU,
      mul_one]
  refine ⟨hk, hkn, ?_, ?_, ?_⟩
  · have hq := hrel kink (kink.crossingChange (0 : Fin 1)) (kink.resolve (0 : Fin 1) false)
      (kink.resolve (0 : Fin 1) true) isPlanar_kink.1 isPlanar_kink.2.1 isPlanar_kink.2.2.1
      isPlanar_kink.2.2.2 ⟨(0 : Fin 1), rfl, rfl, rfl⟩
    have h1 := hneg unknot _ (isPlanar_unlink 1) isPlanar_kink.2.1
      addsCurl_unknot_kink_crossingChange
    have h2 := hinv (unlink 2) _ (isPlanar_unlink 2) isPlanar_kink.2.2.1
      (Or.inl (iso_of_numCrossings_eq_zero rfl resolve_kink.1 resolve_kink.2.1.symm))
    have h3 := hone _ resolve_kink.2.2.1 resolve_kink.2.2.2
    rw [hk, h1, hU, ← h2, h3] at hq
    linear_combination -hq
  · have hq := hrel hopf (hopf.crossingChange (0 : Fin 2)) (hopf.resolve (0 : Fin 2) false)
      (hopf.resolve (0 : Fin 2) true) isPlanar_hopf.1 isPlanar_hopf.2.1 isPlanar_hopf.2.2.1
      isPlanar_hopf.2.2.2 ⟨(0 : Fin 2), rfl, rfl, rfl⟩
    have h1 := hinv (unlink 2) _ (isPlanar_unlink 2) isPlanar_hopf.2.1
      (Or.inr (Or.inl ⟨Or.inl addsBigon_unlink_hopf_crossingChange, by decide⟩))
    have h2 := hpos unknot _ (isPlanar_unlink 1) isPlanar_hopf.2.2.1
      addsCurl_unknot_hopf_resolve_false
    have h3 := hneg unknot _ (isPlanar_unlink 1) isPlanar_hopf.2.2.2
      addsCurl_unknot_hopf_resolve_true
    rw [← h1, h2, h3, hU] at hq
    linear_combination hq
  · have hq := hrel trefoilLeft (trefoilLeft.crossingChange (0 : Fin 3))
      (trefoilLeft.resolve (0 : Fin 3) false) (trefoilLeft.resolve (0 : Fin 3) true)
      isPlanar_trefoilLeft.1 isPlanar_trefoilLeft.2.1 isPlanar_trefoilLeft.2.2.1
      isPlanar_trefoilLeft.2.2.2 ⟨(0 : Fin 3), rfl, rfl, rfl⟩
    have h1 := hinv kinkNeg _ isPlanar_kinkNeg isPlanar_trefoilLeft.2.1
      (Or.inr (Or.inl ⟨Or.inl addsBigon_kinkNeg_trefoilLeft_crossingChange, by decide⟩))
    have h2 := hpos kink _ isPlanar_kink.1 isPlanar_trefoilLeft.2.2.1
      addsCurl_kink_trefoilLeft_resolve_false
    have h3 := hinv hopf _ isPlanar_hopf.1 isPlanar_trefoilLeft.2.2.2
      (Or.inl iso_hopf_trefoilLeft_resolve_true)
    rw [← h1, h2, ← h3, hkn, hk] at hq
    exact hq

end KauffmanWitness

end LinkPoly
