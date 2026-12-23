/-
Series of chord diagrams on one strand and their closures to a circle.
-/
import Canon.FiniteTypeFoundations.QTangleIntegral.Integral
import Canon.Kontsevich.Combinatorial.Integral
import Canon.Lemmas.Kontsevich.Combinatorial.GroupLike
import Canon.Lemmas.SkeinStructure.LoopExpansion.Normalisation
import Canon.Lemmas.StrandChord.ClosuresCap
import Canon.Lemmas.StrandChord.GlueAlgebra
import Canon.Lemmas.StrandChord.PlatHump

/-!
# Closing one strand

Series of chord diagrams on one strand and on one circle are the same: closing the strand is one to
one and onto.  The strand with one minimum and one maximum closes to the hump, a circle with two of
each, and so do the integrals.

## Main results

* `FurtherTheory.bijective_circleClosure`: closing a strand is a bijection.
* `FurtherTheory.circleClosure_zigzag`: the strand with one minimum and one maximum closes to the
  hump.
-/

namespace FurtherTheory

open StrandChord ChordDiagram
open StrandChord.CompletedChordAlgebra (pull glue)
open FiniteTypeFoundations (QTangleDecomposition)
open Kontsevich (Level ParenthesizedDiagram)

variable {R : Type*} [CommRing R]

/-- Turning all strands over reverses products. -/
theorem glue_turned_mul {ι : Type*} [DecidableEq ι] (y z : CompletedChordAlgebra R ι) :
    glue R (fun s => (s, 0)) (fun _ => true) (y * z) =
      glue R (fun s => (s, 0)) (fun _ => true) z * glue R (fun s => (s, 0)) (fun _ => true) y :=
  CompletedChordAlgebra.glue_mul_of_last_turned (S := Set.univ) (fun _ _ h => (Prod.mk.inj h).1)
    (fun _ _ => ⟨rfl, fun _ hab h => absurd h hab⟩) y
    fun _ => ChordAlgebra.mem_supportedOn_univ _

/-- A strand turned over twice is what it was. -/
theorem glue_turned_turned (y : CompletedChordAlgebra R (Fin 1)) :
    glue R (fun s => (s, 0)) (fun _ => true) (glue R (fun s => (s, 0)) (fun _ => true) y) = y := by
  have hp : Function.Injective fun s : Fin 1 => (s, 0) := fun s t h => (Prod.mk.inj h).1
  exact (CompletedChordAlgebra.glue_glue R hp hp (fun _ => true) (fun _ => true) hp
    (t := fun _ => false) (fun _ => rfl) (fun _ _ _ hlt => absurd hlt (lt_irrefl _))
    (fun _ => rfl) y).trans (CompletedChordAlgebra.glue_self R (fun _ => 0) y)

/-- **A series on a circle is the closure of exactly one series on a strand.** -/
theorem bijective_circleClosure : Function.Bijective (circleClosure R) :=
  ⟨fun y z h => GradedCompletion.ext fun d => (ChordAlgebra.closure_single_bijective R).1 (by
    rw [← circleClosure_apply, ← circleClosure_apply, h]),
    SkeinStructure.LoopExpansion.exists_circleClosure_eq⟩

variable [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3))

/-- The composite of the strand with one minimum and one maximum: the associator of its move, with
the three strands joined. -/
theorem compositeValue_zigzag : QTangleDecomposition.zigzag.compositeValue Φ =
    glue R ![((0 : Fin 1), 1), (0, 4), (0, 5)] ![true, false, true] Φ := by
  let e : Fin 3 → QTangleDecomposition.zigzag.Strand :=
    ![⟨(1, 0), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(1, 2), by decide⟩]
  have h1 : ∀ j : Fin QTangleDecomposition.zigzag.levels.length,
      Level.Shape.value Φ (QTangleDecomposition.zigzag.levels[j]).shape = 1 →
        QTangleDecomposition.zigzag.levelValue Φ j = 1 := fun j h => by
    rw [QTangleDecomposition.levelValue, h, map_one]
  have hprod : (List.ofFn (QTangleDecomposition.zigzag.levelValue Φ)).prod =
      QTangleDecomposition.zigzag.levelValue Φ ⟨1, by decide⟩ := by
    refine (show _ = QTangleDecomposition.zigzag.levelValue Φ ⟨0, by decide⟩ *
      (QTangleDecomposition.zigzag.levelValue Φ ⟨1, by decide⟩ *
        (QTangleDecomposition.zigzag.levelValue Φ ⟨2, by decide⟩ * 1)) from rfl).trans ?_
    rw [h1 ⟨0, by decide⟩ rfl, h1 ⟨2, by decide⟩ rfl, one_mul, mul_one, mul_one]
  have hpiece : ∀ s, QTangleDecomposition.zigzag.piece s =
      ((0 : Fin 1), (QTangleDecomposition.zigzag.walk 0).idxOf s.1) := fun s => by
    rw [QTangleDecomposition.piece,
      Subsingleton.elim (QTangleDecomposition.zigzag.componentOf s) 0]
  rw [QTangleDecomposition.compositeValue, hprod, funext hpiece]
  refine (congrArg _ (CompletedChordAlgebra.pull_pull R (Level.Shape.cabling 0 1 1 1) _ Φ)).trans
    ((CompletedChordAlgebra.glue_pull_of_injective (e := e) ?_ ?_ _ Φ).trans ?_)
  · decide +kernel
  · unfold Function.Injective
    decide +kernel
  · exact congrArg₂ (fun q r => glue R q r Φ) (funext (by decide +kernel))
      (funext (by decide +kernel))

/-- The three strands of the move of the hump. -/
def humpStrands : Fin 3 → ParenthesizedDiagram.hump.Strand :=
  ![⟨(2, 1), by decide⟩, ⟨(2, 2), by decide⟩, ⟨(2, 3), by decide⟩]

/-- The composite of the hump: the associator of its move, the middle strand turned over. -/
theorem composite_hump : ParenthesizedDiagram.hump.composite Φ =
    glue R (fun i => (humpStrands i, 0)) ![false, true, false] Φ := by
  have h1 : ∀ j : Fin ParenthesizedDiagram.hump.levels.length,
      Level.Shape.value Φ ParenthesizedDiagram.hump.levels[j] = 1 →
        ParenthesizedDiagram.hump.levelValue Φ j = 1 := fun j h => by
    rw [ParenthesizedDiagram.levelValue, h, map_one]
  have hprod : (List.ofFn (ParenthesizedDiagram.hump.levelValue Φ)).prod =
      ParenthesizedDiagram.hump.levelValue Φ ⟨2, by decide⟩ := by
    refine (show _ = ParenthesizedDiagram.hump.levelValue Φ ⟨0, by decide⟩ *
      (ParenthesizedDiagram.hump.levelValue Φ ⟨1, by decide⟩ *
        (ParenthesizedDiagram.hump.levelValue Φ ⟨2, by decide⟩ *
          (ParenthesizedDiagram.hump.levelValue Φ ⟨3, by decide⟩ *
            (ParenthesizedDiagram.hump.levelValue Φ ⟨4, by decide⟩ * 1)))) from rfl).trans ?_
    rw [h1 ⟨0, by decide⟩ rfl, h1 ⟨1, by decide⟩ rfl, h1 ⟨3, by decide⟩ rfl,
      h1 ⟨4, by decide⟩ rfl, one_mul, one_mul, mul_one, mul_one, mul_one]
  rw [ParenthesizedDiagram.composite, hprod]
  refine (congrArg _ (CompletedChordAlgebra.pull_pull R (Level.Shape.cabling 1 1 1 1) _ Φ)).trans
    ((CompletedChordAlgebra.glue_pull_of_injective (e := humpStrands) ?_ ?_ _ Φ).trans ?_)
  · unfold humpStrands
    decide +kernel
  · exact fun _ _ h => (Prod.mk.inj h).1
  · exact congrArg (fun r => glue R (fun i => (humpStrands i, 0)) r Φ) (funext (by
      unfold humpStrands
      decide +kernel))

/-- **The strand with one minimum and one maximum closes to the hump.** -/
theorem circleClosure_zigzag :
    circleClosure R (glue R (fun s => (s, 0)) (fun _ => true)
        (QTangleDecomposition.zigzag.compositeValue Φ)) = ParenthesizedDiagram.humpValue Φ := by
  funext d
  apply Subtype.ext
  show _ = ChordAlgebra.closures R ParenthesizedDiagram.hump.componentOf
    ParenthesizedDiagram.hump.strandsAlong
      (GradedCompletion.component _ d (ParenthesizedDiagram.hump.composite Φ))
  rw [compositeValue_zigzag, circleClosure_apply, CompletedChordAlgebra.glue_glue R (by decide)
      (fun _ _ h => (Prod.mk.inj h).1) _ _ (q := ![((0 : Fin 1), 2), (0, 1), (0, 0)])
      (t := ![false, true, false]) (by decide) (by decide) (by decide) (by decide),
    CompletedChordAlgebra.component_glue,
    ← ChordAlgebra.closures_eq_closure R (comp := fun _ : Fin 1 => (0 : Fin 1)) (o := fun _ => [0])
      fun s => List.mem_singleton.2 (Subsingleton.elim s 0), composite_hump,
    CompletedChordAlgebra.component_glue]
  refine (ChordAlgebra.closures_glue R (comp := fun _ : Fin 3 => (0 : Fin 1))
    (o := fun _ => [0, 1, 2]) (by decide) (by decide) (by decide) _ (by decide) (by decide)
    _).trans (ChordAlgebra.closures_glue R (comp := fun _ : Fin 3 => (0 : Fin 1))
      (o := fun _ => [0, 1, 2]) (by decide)
      (fun s => (ParenthesizedDiagram.hump.mem_strandsAlong_iff s _).2 rfl) ?_ _ ?_ ?_ _).symm <;>
    unfold humpStrands <;> decide

end FurtherTheory
