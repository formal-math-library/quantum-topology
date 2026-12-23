/-
A standard parallel bigon inside the disc of any diagram.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveStandard
import Canon.Lemmas.FoamCategories.Lasagna.InsideResolutions
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstStraight
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelCycle

/-!
# Diagrams with a standard parallel bigon in the disc

A diagram that is the standard bigon in the disc has there two crossings of opposite signs that
bound a parallel bigon, with one plain segment on each side, so the cycle round the bigon is the
standard octagon.

* `FoamCat.StandardBigon.node_bigon`: the two ladders of the standard bigon.
* `FoamCat.StandardBigon.exists_crossing`: the crossings in such a diagram.
* `FoamCat.StandardBigon.exists_sides`: the two plain sides.
* `FoamCat.StandardBigon.isParallelBigon`: they bound a parallel bigon.
* `FoamCat.StandardBigon.bigonPoint_eq`: its cycle is the octagon.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram

namespace FoamCat

namespace StandardBigon

/-- The points of the two ladders of the standard bigon. -/
def bigonNodes : Fin 2 → Fin 8 → ℤ × ℤ :=
  ![![(0, 0), (24, 0), (24, 12), (0, 12), (6, 3), (18, 3), (18, 9), (6, 9)],
    ![(0, 20), (24, 20), (24, 32), (0, 32), (6, 23), (18, 23), (18, 29), (6, 29)]]

/-- The corners of the octagon between the ladders, the left side upwards. -/
def octagon : Fin 8 → ℤ × ℤ :=
  ![(6, 9), (0, 12), (0, 20), (6, 23), (18, 23), (24, 20), (24, 12), (18, 9)]

/-- The ladders of the crossings of the standard bigon. -/
theorem node_bigon (pos : Bool) (c : Fin 2) (k : Fin 8) :
    (bigon pos).node c k = intPoint (bigonNodes c k) := by
  unfold DrawnDiagram.node DrawnDiagram.leftStrand DrawnDiagram.rightStrand
  by_cases h : (bigon pos).IsPositive c
  all_goals
    have h' := h
    rw [isPositive_bigon] at h'
    simp only [h, if_true, if_false]
    fin_cases c <;> cases pos <;> simp at h'
    all_goals
      fin_cases k <;>
        simp [ladderNode, ladderCentre, halfway, intPoint, bigonNodes, bigonPoints, bigonNext,
          firstEdge, secondEdge] <;> norm_num

variable {E' : DrawnDiagram} {m : ℕ} {pos : Bool} (hs' : SameInside (bigon pos) E' disc 0 m)

include hs' in
/-- There are two crossings more. -/
theorem numCrossings_bigon : E'.numCrossings = m + 2 := by
  have h : (2 : ℕ) + m = E'.numCrossings + 0 := hs'.2.1
  omega

/-- The lower and the upper crossing in the disc. -/
def crossingIndex (c : Fin 2) : Fin E'.numCrossings := ⟨m + c, by
  have := numCrossings_bigon hs'; omega⟩

/-- The two crossings differ. -/
theorem crossingIndex_injective : Function.Injective (crossingIndex hs') := fun _ _ h =>
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

include hs' in
/-- **The crossings in the disc** have the ladders and the signs of the standard bigon. -/
theorem exists_crossing (c : Fin 2) :
    (∀ k, E'.node (crossingIndex hs' c) k = intPoint (bigonNodes c k)) ∧
      (E'.IsPositive (crossingIndex hs' c) ↔ (c = 0 ↔ pos = true)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hs'.2.2 c (crossingIndex hs' c) (Nat.zero_le _)
    (by simp [crossingIndex]; omega)
  obtain ⟨hn, hp⟩ := node_congr h₁ h₂ h₃ h₄
  exact ⟨fun k => by rw [← node_bigon pos c k, hn], hp.symm.trans (isPositive_bigon pos c)⟩

variable (hU : Convex ℝ disc) (hint : (interior disc).Nonempty) (hf : FitsDisc E' disc m)
include hs' hU hint hf

/-- The two plain sides of the bigon. -/
theorem exists_sides (l : Bool) :
    ∃ e, InDisc E' disc e ∧ E'.IsPlain e ∧
      E'.tail e = intPoint (bigonPoints (bif l then 1 else 6)) ∧
      E'.head e = intPoint (bigonPoints (bigonNext (bif l then 1 else 6))) := by
  obtain ⟨e, he, ht, hh⟩ := exists_inDisc_of_sameInside hs'
    ((inDisc_bigon pos (bif l then 1 else 6)).2 (by cases l <;> decide))
  refine ⟨e, he, isPlain_of_sameInside hU hint hs' hf he ht (fun (c : Fin 2) => ?_),
    ht.symm, hh.symm⟩
  cases pos <;> cases l <;> fin_cases c <;> simp [firstEdge, secondEdge]

/-- Each strand of the lower crossing runs along one plain segment to the other side of the upper
one. -/
theorem arc_eq (l : Bool) :
    E'.arcEnd (crossingIndex hs' 0, l) = (crossingIndex hs' 1, !l) ∧
      E'.arcLength (crossingIndex hs' 0, l) = 1 ∧
      E'.arcPoint (crossingIndex hs' 0, l) 0 =
        intPoint (bif l then (24, 12) else (0, 12)) ∧
      E'.arcPoint (crossingIndex hs' 0, l) 1 =
        intPoint (bif l then (24, 20) else (0, 20)) := by
  obtain ⟨a, -, hap, hat, hah⟩ := exists_sides hs' hU hint hf l
  have hn₀ := (exists_crossing hs' 0).1
  have hn₁ := (exists_crossing hs' 1).1
  set A := crossingIndex hs' 0
  set B := crossingIndex hs' 1
  have hA : E'.head (E'.strand (A, l)) = intPoint (bif l then (24, 12) else (0, 12)) := by
    cases l
    · show E'.node A 3 = _
      rw [hn₀]; rfl
    · show E'.node A 2 = _
      rw [hn₀]; rfl
  have hB : E'.tail (E'.strand (B, !l)) = intPoint (bif l then (24, 20) else (0, 20)) := by
    cases l
    · show E'.node B 0 = _
      rw [hn₁]; rfl
    · show E'.node B 1 = _
      rw [hn₁]; rfl
  have hnext : ∀ {x y}, E'.head x = E'.tail y → E'.succEdge x = y := fun h =>
    E'.tail_injective ((E'.tail_succEdge _).trans h)
  have s₁ : E'.succEdge (E'.strand (A, l)) = a := hnext (by rw [hA, hat]; cases l <;> rfl)
  have s₂ : E'.succEdge a = E'.strand (B, !l) := hnext (by rw [hB, hah]; cases l <;> rfl)
  have plain : ∀ j < 1, E'.IsPlain (E'.succEdge^[j + 1] (E'.strand (A, l))) := by
    intro j hj
    obtain rfl : j = 0 := by omega
    show E'.IsPlain (E'.succEdge _)
    rwa [s₁]
  have two : E'.succEdge^[1 + 1] (E'.strand (A, l)) = E'.strand (B, !l) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, s₁, s₂]
  have hlen : E'.arcLength (A, l) = 1 := by
    classical
    refine (Nat.find_eq_iff _).2 ⟨?_, fun j hj h => h (plain j hj)⟩
    rw [two]
    exact E'.not_isPlain_strand _
  refine ⟨arcEnd_eq_of_iterate two plain, hlen, hA, ?_⟩
  show E'.head (E'.succEdge^[1] (E'.strand (A, l))) = _
  rw [Function.iterate_one, s₁, hah]
  cases l <;> rfl

/-- **The crossings bound a parallel bigon.** -/
theorem isParallelBigon : E'.IsParallelBigon (crossingIndex hs' 0) (crossingIndex hs' 1) :=
  ⟨fun h => absurd (crossingIndex_injective hs' h) (by decide),
    fun l => (arc_eq hs' hU hint hf l).1, by
      rw [(exists_crossing hs' 0).2, (exists_crossing hs' 1).2]
      simp⟩

/-- Its cycle has eight points. -/
theorem bigonSize_eq : E'.bigonSize (crossingIndex hs' 0) = 8 := by
  simp [bigonSize, (arc_eq hs' hU hint hf true).2.1, (arc_eq hs' hU hint hf false).2.1]

/-- **The cycle is the octagon.** -/
theorem bigonPoint_eq (j : Fin 8) :
    E'.bigonPoint (crossingIndex hs' 0) (crossingIndex hs' 1) j = intPoint (octagon j) := by
  obtain ⟨-, hL, p₀, p₁⟩ := arc_eq hs' hU hint hf false
  obtain ⟨-, hL', q₀, q₁⟩ := arc_eq hs' hU hint hf true
  have hn₀ := (exists_crossing hs' 0).1
  have hn₁ := (exists_crossing hs' 1).1
  unfold bigonPoint
  rw [hL, hL']
  fin_cases j <;> simp [hn₀, hn₁, p₀, p₁, q₀, q₁] <;> rfl

end StandardBigon

end FoamCat
