/-
A knot with a diagram that has a Fox colouring with two colours is knotted.
-/
import Canon.Diagram.FoxColouring
import Canon.Lemmas.Diagram.FoxColouringMoves
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Knot.FlatLink
import Canon.Lemmas.Reidemeister.Assembly

/-!
# Fox colourings detect knottedness

The number of Fox colourings of a diagram is unchanged by Reidemeister moves, and by
Reidemeister's theorem any two diagrams of a knot are joined by such moves. The unknot has a
diagram without crossings, whose colourings modulo `N` are the `N` constant ones. So a knot with
a diagram that has a colouring with two different colours is not the unknot.

## Main results

* `Diagram.PD.IsDiagramOf.not_isotopic_unknot_of_foxColouring`: a knot with a diagram that has a
  Fox colouring with two colours is not isotopic to the unknot.
-/

open scoped Manifold

namespace Diagram

namespace PD

/-- **A knot with a diagram that has a Fox colouring with two colours is knotted.** -/
theorem IsDiagramOf.not_isotopic_unknot_of_foxColouring {P : PD} {o : P.Orientation}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hP : P.IsDiagramOf o K) {N : ℕ} [NeZero N] (c : P.FoxColouring N) {d d' : P.Dart}
    (hne : c.dart d ≠ c.dart d') : ¬ K.IsotopicB Knot.unknot := by
  intro hiso
  -- the diagram of the unknot without crossings
  obtain ⟨D₀, hD₀, hc⟩ := Knot.exists_isDiagramOf_unknot_crossingNumber_eq_zero
  let P₀ : PD := ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 1⟩
  let o₀ : P₀.Orientation := ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    fun _ => true⟩
  have hP₀ : P₀.IsDiagramOf o₀ Knot.unknot :=
    ⟨D₀, PD.presents_of_numCrossings_eq_zero P₀ o₀ D₀ rfl rfl
      (D₀.crossingNumber_eq_zero_iff.1 hc), hD₀⟩
  have hcard := ((hP.of_isotopic hiso).reidemeisterEquivalent hP₀).numFoxColourings_eq N
  -- it has the constant colourings only
  have h₀ : P₀.numFoxColourings N = N := by
    have e : P₀.FoxColouring N ≃ ZMod N :=
      { toFun := fun c => c.loop ⟨0, Nat.one_pos⟩
        invFun := fun a => ⟨fun d => d.1.elim0, fun _ => a, fun d => d.1.elim0,
          fun d => d.1.elim0, fun d => d.1.elim0⟩
        left_inv := fun c => FoxColouring.ext (funext fun d => d.1.elim0)
          (funext fun i => congrArg c.loop (Subsingleton.elim (α := Fin 1) _ _))
        right_inv := fun _ => rfl }
    rw [numFoxColourings, Nat.card_congr e, Nat.card_zmod]
  -- the constant colourings of the given diagram, and the given colouring
  have hfin : Finite (P.FoxColouring N) :=
    Finite.of_injective (fun c : P.FoxColouring N => (c.dart, c.loop)) fun _ _ h =>
      FoxColouring.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hinj : Function.Injective (fun a : Option (ZMod N) => a.elim c fun a =>
      (⟨fun _ => a, fun _ => a, fun _ => rfl, fun _ _ => rfl, fun _ _ => (two_mul a).symm⟩ :
        P.FoxColouring N)) := by
    rintro (_ | a) (_ | b) hab
    · rfl
    · exact absurd ((congrArg (fun c : P.FoxColouring N => c.dart d) hab).trans
        (congrArg (fun c : P.FoxColouring N => c.dart d') hab).symm) hne
    · exact absurd ((congrArg (fun c : P.FoxColouring N => c.dart d) hab).symm.trans
        (congrArg (fun c : P.FoxColouring N => c.dart d') hab)) hne
    · exact congrArg some (congrArg (fun c : P.FoxColouring N => c.dart d) hab)
  have hle := Nat.card_le_card_of_injective _ hinj
  rw [Finite.card_option, Nat.card_zmod] at hle
  rw [h₀] at hcard
  unfold numFoxColourings at hcard
  omega

end PD

end Diagram
