/-
The sign of Rasmussen's invariant of Piccirillo's diagram.
-/
import Canon.Knot.PiccirilloKnot
import Canon.Lemmas.Khovanov.ColourCycle.PiccirilloPoints
import Canon.Lemmas.Knot.PiccirilloCycle.Values
import Canon.Lemmas.Knot.RasmussenInvariantSum

/-!
# The sign of Rasmussen's invariant of Piccirillo's knot

The certified Lee cycle of the diagram has quantum degree at least `3`, so the invariant is at
least `2`: this is the handedness of the source's table.

## Main results

* `FurtherTheory.two_le_rasmussenInvariant_piccirilloKnot`: `2 ≤ s` for every such knot.
-/

open scoped Manifold

namespace FurtherTheory

open Diagram Knot KhovanovB ColourCycle PiccirilloCycle

/-- **The invariant of Piccirillo's knot is at least `2`.** -/
theorem two_le_rasmussenInvariant_piccirilloKnot
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : IsPiccirilloKnot K) :
    2 ≤ rasmussenInvariant K := by
  obtain ⟨o, hD⟩ := hK
  rw [rasmussenInvariant_eq_of_isDiagramOfSphere hD, rasmussenS]
  suffices h : 3 ≤ sMax piccirilloKnotDiagram o by omega
  let order : List ℕ := [52, 42, 41, 7, 6, 9, 40, 31, 8, 32, 33, 18, 19, 20, 21, 5, 34, 39, 22, 10,
    11, 51, 50, 49, 38, 37, 23, 36, 24, 30, 29, 12, 53, 43, 17, 1, 35, 4, 2, 48,
    47, 3, 13, 46, 14, 45, 15, 28, 25, 54, 0, 16, 44, 26, 27]
  have hperm : order.Perm (List.range piccirilloKnotDiagram.numCrossings) := by decide +kernel
  have hab : ∀ c : piccirilloKnotDiagram.Crossing,
      piccirilloPointFst c = point 110 (2 * c.val) ∧
        piccirilloPointSnd c = point 110 (2 * c.val + 1) := by decide +kernel
  let negatives : piccirilloKnotDiagram.State := fun c => witnessState c.val
  refine three_le_sMax_piccirilloKnotDiagram o (rootValue order value108) ?_ ?_ ?_
  · exact fun s κ _ => sum_edgeSign_rootValue piccirilloPoints isPiece108 hperm
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun c => (hab c).1) (fun c => (hab c).2) s κ
  · exact fun s => rootValue_mem_fil piccirilloPoints isPiece108 hperm (by decide +kernel)
      (by decide +kernel) rfl (M := 17) (by decide +kernel) s
  · refine ⟨negatives, witnessColouring, ?_, ?_, ?_⟩
    · have hinv : ∀ x, piccirilloDartPoint (piccirilloPointDart x) = x := by decide +kernel
      have hstep : ∀ x, witnessColouring (piccirilloDartPoint (piccirilloKnotDiagram.edge
          (piccirilloKnotDiagram.smooth (fun c => witnessState c.val) (piccirilloPointDart x)))) =
          witnessColouring x := by decide +kernel
      intro x
      have h : piccirilloPointDart (piccirilloPoints.perm negatives x) =
          piccirilloKnotDiagram.edge
            (piccirilloKnotDiagram.smooth negatives (piccirilloPointDart x)) :=
        piccirilloPoints.ι_perm negatives x
      rw [← hstep x, ← h, hinv]
    · have h : ∀ c, witnessColouring (piccirilloPointFst c) ≠
          witnessColouring (piccirilloPointSnd c) := by decide +kernel
      exact h
    · have hext : extendState negatives = witnessState := by
        funext i
        unfold extendState
        split_ifs with h
        · rfl
        · rw [witnessState, bit_eq_testBit, Nat.testBit_lt_two_pow]
          exact lt_of_lt_of_le (by decide +kernel)
            (Nat.pow_le_pow_right (by norm_num) (show 55 ≤ i from not_lt.1 h))
      rw [rootValue, hext]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
        (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun x _ => root_ne_zero _)))
        value108_witness_ne_zero

end FurtherTheory
