/-
The weights of the crossings of a closed braid in the coloured vertex sum.
-/
import Canon.Lemmas.Burau.Basic
import Canon.Lemmas.ColoredJones.Tail.BandNetwork
import Canon.Lemmas.FurtherNotions.ColouredJones.CrossingEntry
import Canon.Lemmas.FurtherNotions.ColouredJones.LevelLabelling
import Canon.YangBaxter.BraidWord

/-!
# The crossings of a closed braid

Every letter of a braid word gives a crossing of its closure, between four darts.  A labelling of
the levels of the closed braid by numbers up to `N` says how many of `N` parallel strands turn at
each crossing: `FurtherNotions.ColouredJones.outCount`.  With these numbers the weight of the crossing
in the coloured vertex sum is the entry of the braiding of quantum `sl₂` between the labels above
and below the letter.

## Main results

* `FurtherNotions.ColouredJones.zpow_mul_crossingKernel_closure`: the weight of the crossing of a letter
  is the entry of the matrix of the letter, with generators and their inverses exchanged.
-/

open Equiv Finset Braid Diagram.PD ColoredJones

noncomputable section

namespace FurtherNotions.ColouredJones

variable {n : ℕ} {w : List (Fin (n + 1 - 1) × Bool)}

/-- The under strand of a crossing of a closed braid leaves below on the right at a generator and
below on the left at the inverse of a generator. -/
theorem outUnder_closure (j : Fin w.length) :
    (closureDiagram w).outUnder (closureOrientation w) j = (j, if (w.get j).2 then 0 else 3) := by
  have h : (closureDiagram w).isOver (j, 0) = !(w.get j).2 := by
    change (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == (w.get j).2) = _
    cases (w.get j).2 <;> decide
  unfold outUnder outDart
  rw [h]
  cases (w.get j).2 <;> rfl

/-- The over strand of a crossing of a closed braid leaves below on the left at a generator and
below on the right at the inverse of a generator. -/
theorem outOver_closure (j : Fin w.length) :
    (closureDiagram w).outOver (closureOrientation w) j = (j, if (w.get j).2 then 3 else 0) := by
  have h : (closureDiagram w).isOver (j, 0) = !(w.get j).2 := by
    change (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == (w.get j).2) = _
    cases (w.get j).2 <;> decide
  unfold outOver outDart
  rw [h]
  cases (w.get j).2 <;> rfl

/-- The kind of a crossing of a closed braid. -/
theorem crossingKind_closure (j : Fin w.length) :
    (closureDiagram w).crossingKind (closureOrientation w) j = !(w.get j).2 := by
  have h : (closureDiagram w).outOver (closureOrientation w) j =
      (closureDiagram w).rot ((closureDiagram w).outUnder (closureOrientation w) j) ↔
        (w.get j).2 = false := by
    rw [outUnder_closure, outOver_closure]
    cases (w.get j).2
    · exact iff_of_true (Prod.ext rfl (show (0 : ZMod 4) = 3 + 1 by decide)) rfl
    · exact iff_of_false
        (fun h => absurd (congrArg Prod.snd h) (show ¬ (3 : ZMod 4) = 0 + 1 by decide))
        Bool.noConfusion
  have h' : (closureDiagram w).crossingKind (closureOrientation w) j = true ↔
      (w.get j).2 = false := decide_eq_true_iff.trans h
  rw [Bool.eq_iff_iff, h', Bool.not_eq_true']

/-- The numbers of strands that leave at the darts, for a labelling of the levels: the label below
a crossing and its complement above. -/
def outCount {N : ℕ} (l : Fin w.length → Fin (n + 1) → Fin (N + 1)) (d : Fin w.length × ZMod 4) :
    ℕ :=
  if d.2 = 0 ∨ d.2 = 3 then (dartLabel l d).val else N - (dartLabel l d).val

variable {N : ℕ} {l : Fin w.length → Fin (n + 1) → Fin (N + 1)}

/-- The numbers of strands that leave a crossing are the labels below it and the complements of the
labels above it. -/
theorem outCount_crossing (l : Fin w.length → Fin (n + 1) → Fin (N + 1)) (j : Fin w.length) :
    outCount l (j, 0) = l (finRotate w.length j) (Burau.hi (w.get j).1) ∧
      outCount l (j, 1) = N - l j (Burau.hi (w.get j).1) ∧
      outCount l (j, 2) = N - l j (Burau.lo (w.get j).1) ∧
      outCount l (j, 3) = l (finRotate w.length j) (Burau.lo (w.get j).1) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The numbers of strands that leave at the two ends of an arc add up to `N`. -/
theorem outCount_add_outCount_closureEdge (hl : IsLevelLabelling w l) (d : Fin w.length × ZMod 4) :
    outCount l d + outCount l (closureEdge w d) = N := by
  have h := closureEdge_below_iff w d
  have h' := (dartLabel l d).isLt
  by_cases hd : d.2 = 0 ∨ d.2 = 3
  · rw [outCount, outCount, if_pos hd, if_neg fun h' => h.1 h' hd, hl.dartLabel_closureEdge]
    omega
  · rw [outCount, outCount, if_neg hd, if_pos (h.2 hd), hl.dartLabel_closureEdge]
    omega

variable {R : Type*} [CommRing R] {η A : Rˣ} {φ : PowerSeries ℤ →+* R}

/-- **The weight of a crossing of a closed braid** in the vertex sum is the entry of the matrix of
its letter, with the generators and their inverses exchanged. -/
theorem zpow_mul_crossingKernel_closure (hη : η ^ 4 = -A ^ 2)
    (hφ : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (hl : IsLevelLabelling w l)
    (j : Fin w.length) :
    ((η ^ (2 * (((l (finRotate w.length j) (Burau.lo (w.get j).1)).val : ℤ) -
        (l j (Burau.hi (w.get j).1)).val)) : Rˣ) : R) *
      crossingKernel η A φ ((closureDiagram w).crossingKind (closureOrientation w) j) N N
        (outCount l ((closureDiagram w).inUnder (closureOrientation w) j))
        (outCount l ((closureDiagram w).inOver (closureOrientation w) j))
        (outCount l ((closureDiagram w).outUnder (closureOrientation w) j))
        (outCount l ((closureDiagram w).outOver (closureOrientation w) j)) =
      LaurentPolynomial.eval₂ (Int.castRingHom R) A
        (YangBaxter.letterMatrix (rPlus (N + 1)) (rMinus (N + 1)) (n + 1)
          ((w.get j).1, !(w.get j).2) (l (finRotate w.length j)) (l j)) := by
  have hle : ∀ (t : Fin w.length) p, (l t p).val ≤ N := fun t p => Nat.lt_succ_iff.1 (l t p).isLt
  have hin : ∀ i : ZMod 4, outCount l (closureEdge w (j, i)) = N - outCount l (j, i) := fun i => by
    have := outCount_add_outCount_closureEdge hl (j, i)
    omega
  obtain ⟨h0, h1, h2, h3⟩ := outCount_crossing l j
  rw [YangBaxter.letterMatrix, if_pos fun p hp hp' => hl j p fun h => h.elim hp hp',
    crossingKind_closure]
  unfold inUnder inOver
  rw [outUnder_closure, outOver_closure]
  have e1 : outCount l ((closureDiagram w).edge ((closureDiagram w).opp (j, 3))) =
      l j (Burau.hi (w.get j).1) := by
    have := hle j (Burau.hi (w.get j).1)
    refine (hin 1).trans ?_
    rw [h1]
    omega
  have e2 : outCount l ((closureDiagram w).edge ((closureDiagram w).opp (j, 0))) =
      l j (Burau.lo (w.get j).1) := by
    have := hle j (Burau.lo (w.get j).1)
    refine (hin 2).trans ?_
    rw [h2]
    omega
  have hcongr : ∀ {b : Bool} {u v x y u' v' x' y' : ℕ}, u = u' → v = v' → x = x' → y = y' →
      crossingKernel η A φ b N N u v x y = crossingKernel η A φ b N N u' v' x' y' := by
    rintro b u v x y _ _ _ _ rfl rfl rfl rfl
    rfl
  cases (w.get j).2
  · exact (congrArg _ (hcongr e1 e2 h3 h0)).trans
      (zpow_mul_crossingKernel_true hφ hη (hle _ _) (hle _ _))
  · exact (congrArg _ (hcongr e2 e1 h0 h3)).trans
      (zpow_mul_crossingKernel_false hφ (hle _ _) (hle _ _))

end FurtherNotions.ColouredJones
