/-
A standard antiparallel bigon inside the disc of any diagram.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.AntiStandard
import Canon.Lemmas.FoamCategories.Lasagna.InsideResolutions
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstStraight
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiFrame

/-!
# Diagrams with a standard antiparallel bigon in the disc

A diagram that is the standard bigon in the disc has there a negative and a positive crossing that
bound an antiparallel bigon, with one plain segment on each side, so the cycles round the bigon,
smoothed or thick, are known polygons.

* `FloerLinks.StandardAntiBigon.node_bigon`: the ladders of the standard bigon.
* `FloerLinks.StandardAntiBigon.exists_crossing`: the crossings in such a diagram.
* `FloerLinks.StandardAntiBigon.arc_eq`: the two plain sides.
* `FloerLinks.StandardAntiBigon.isAntiBigon`: they bound an antiparallel bigon.
* `FloerLinks.StandardAntiBigon.tails_bigonPieces`: the points of the cycles.
* `FloerLinks.StandardAntiBigon.bigonLoop_eq`, `FloerLinks.StandardAntiBigon.bigonLoop_mem`: they are
  corners of the polygons, in the disc.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram

namespace FloerLinks

open FoamCat

namespace StandardAntiBigon

open FoamCat.StandardBigon (disc bigonNext)

/-- The points of the two ladders of the standard bigon, the lower one first. -/
def bigonNodes (l : Bool) : Fin 2 → Fin 8 → ℤ × ℤ :=
  bif l then
    ![![(0, 12), (0, 0), (24, 0), (24, 12), (6, 9), (6, 3), (18, 3), (18, 9)],
      ![(24, 20), (24, 32), (0, 32), (0, 20), (18, 23), (18, 29), (6, 29), (6, 23)]]
  else
    ![![(24, 0), (24, 12), (0, 12), (0, 0), (18, 3), (18, 9), (6, 9), (6, 3)],
      ![(0, 32), (0, 20), (24, 20), (24, 32), (6, 29), (6, 23), (18, 23), (18, 29)]]

/-- The points round the bigon, smoothed or thick, from the upper inner point of the lower
ladder at the side that leaves it. -/
def loopPoints (l thick : Bool) : List (ℤ × ℤ) :=
  bif l then [(18, 9), (24, 12), (24, 20), (18, 23), (6, 23), (0, 20), (0, 12), (6, 9)]
  else bif thick then [(6, 9), (0, 12), (0, 20), (6, 23), (6, 29), (18, 29), (18, 23), (24, 20),
    (24, 12), (18, 9), (18, 3), (6, 3)]
  else [(6, 9), (0, 12), (0, 20), (6, 23), (18, 23), (24, 20), (24, 12), (18, 9)]

/-- The segment of the bigon that leaves the crossing in a rectangle. -/
def sideEdge : Fin 2 → Fin 10 := ![1, 6]

/-- The ladders of the crossings of the standard bigon. -/
theorem node_bigon (l swap : Bool) (c : Fin 2) (k : Fin 8) :
    (bigon l swap).node c k = intPoint (bigonNodes l (level swap c) k) := by
  unfold DrawnDiagram.node DrawnDiagram.leftStrand DrawnDiagram.rightStrand
  by_cases h : (bigon l swap).IsPositive c
  all_goals
    have h' := h
    rw [isPositive_bigon] at h'
    simp only [h, if_true, if_false]
    fin_cases c <;> cases l <;> cases swap <;> simp [level] at h'
    all_goals
      fin_cases k <;>
        simp [ladderNode, ladderCentre, halfway, intPoint, bigonNodes, bigonPoints, oriented,
          bigonNext, overIndex, underIndex, level, firstEdge, secondEdge] <;> norm_num

/-- The sides are plain. -/
theorem isPlain_sideEdge (l swap : Bool) (d : Fin 2) : (bigon l swap).IsPlain (sideEdge d) := by
  have key : ∀ (l swap : Bool) (d c : Fin 2), overIndex l swap c ≠ sideEdge d ∧
      underIndex l swap c ≠ sideEdge d := by
    decide +kernel
  exact fun c => key l swap d c

/-- Numbering by rectangles twice is the identity. -/
theorem level_level (swap : Bool) (d : Fin 2) : level swap (level swap d) = d := by
  cases swap <;> fin_cases d <;> rfl

variable {E' : DrawnDiagram} {m : ℕ} {l swap : Bool}
  (hs' : SameInside (bigon l swap) E' disc 0 m)

include hs' in
/-- There are two crossings more. -/
theorem numCrossings_bigon : E'.numCrossings = m + 2 := by
  have h : (2 : ℕ) + m = E'.numCrossings + 0 := hs'.2.1
  omega

/-- The crossing in the lower and in the upper rectangle. -/
def crossingAt (d : Fin 2) : Fin E'.numCrossings := ⟨m + level swap d, by
  have := numCrossings_bigon hs'; omega⟩

/-- The two crossings differ. -/
theorem crossingAt_injective : Function.Injective (crossingAt hs') := fun d d' h => by
  have e : level swap d = level swap d' := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  rw [← level_level swap d, e, level_level]

/-- The crossings in the disc are these two. -/
theorem exists_crossingAt {c : Fin E'.numCrossings} (hc : m ≤ (c : ℕ)) :
    ∃ d, c = crossingAt hs' d := by
  have := numCrossings_bigon hs'
  refine ⟨level swap ⟨(c : ℕ) - m, by omega⟩, Fin.ext ?_⟩
  simp only [crossingAt, level_level]
  omega

include hs' in
/-- **The crossings in the disc** have the ladders and the signs of the standard bigon. -/
theorem exists_crossing (d : Fin 2) :
    (∀ k, E'.node (crossingAt hs' d) k = intPoint (bigonNodes l d k)) ∧
      (E'.IsPositive (crossingAt hs' d) ↔ d = 1) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hs'.2.2 (level swap d) (crossingAt hs' d) (Nat.zero_le _)
    (by simp [crossingAt]; omega)
  obtain ⟨hn, hp⟩ := node_congr h₁ h₂ h₃ h₄
  exact ⟨fun k => by rw [← hn, node_bigon, level_level],
    hp.symm.trans ((isPositive_bigon l swap _).trans (by rw [level_level]))⟩

variable (hU : Convex ℝ disc) (hint : (interior disc).Nonempty) (hf : FitsDisc E' disc m)
include hs' hU hint hf

/-- **A side runs along one plain segment** to the crossing in the other rectangle. -/
theorem arc_eq (d : Fin 2) :
    E'.arcEnd (crossingAt hs' d, !l) = (crossingAt hs' (1 - d), l) ∧
      E'.arcLength (crossingAt hs' d, !l) = 1 ∧
      E'.head (E'.strand (crossingAt hs' d, !l)) = intPoint (bigonPoints l (sideEdge d)) := by
  obtain ⟨a, ha, hat, hah⟩ := exists_inDisc_of_sameInside hs'
    ((inDisc_bigon l swap (sideEdge d)).2 (by revert d; decide))
  have hap : E'.IsPlain a :=
    isPlain_of_sameInside hU hint hs' hf ha hat (isPlain_sideEdge l swap d)
  have hn := (exists_crossing hs' d).1
  have hn' := (exists_crossing hs' (1 - d)).1
  set X := crossingAt hs' d
  set Y := crossingAt hs' (1 - d)
  have hX : E'.head (E'.strand (X, !l)) = intPoint (bigonPoints l (sideEdge d)) := by
    cases l
    · show E'.node X 2 = _
      rw [hn]
      fin_cases d <;> rfl
    · show E'.node X 3 = _
      rw [hn]
      fin_cases d <;> rfl
  have hY : E'.tail (E'.strand (Y, l)) = intPoint (bigonPoints l (bigonNext (sideEdge d))) := by
    cases l
    · show E'.node Y 1 = _
      rw [hn']
      fin_cases d <;> rfl
    · show E'.node Y 0 = _
      rw [hn']
      fin_cases d <;> rfl
  have hnext : ∀ {x y}, E'.head x = E'.tail y → E'.succEdge x = y := fun h =>
    E'.tail_injective ((E'.tail_succEdge _).trans h)
  have s₁ : E'.succEdge (E'.strand (X, !l)) = a := hnext (hX.trans hat)
  have s₂ : E'.succEdge a = E'.strand (Y, l) := hnext (hah.symm.trans hY.symm)
  have plain : ∀ j < 1, E'.IsPlain (E'.succEdge^[j + 1] (E'.strand (X, !l))) := by
    intro j hj
    obtain rfl : j = 0 := by omega
    show E'.IsPlain (E'.succEdge _)
    rwa [s₁]
  have two : E'.succEdge^[1 + 1] (E'.strand (X, !l)) = E'.strand (Y, l) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, s₁, s₂]
  refine ⟨arcEnd_eq_of_iterate two plain, ?_, hX⟩
  classical
  refine (Nat.find_eq_iff _).2 ⟨?_, fun j hj h => h (plain j hj)⟩
  rw [two]
  exact E'.not_isPlain_strand _

/-- **The crossings bound an antiparallel bigon.** -/
theorem isAntiBigon : E'.IsAntiBigon (crossingAt hs' 0) (crossingAt hs' 1) l :=
  ⟨fun h => absurd (crossingAt_injective hs' h) (by decide),
    fun h => absurd ((exists_crossing hs' 0).2.1 h) (by decide),
    (exists_crossing hs' 1).2.2 rfl,
    (arc_eq hs' hU hint hf 0).1, (arc_eq hs' hU hint hf 1).1⟩

/-- The points of one side. -/
theorem tails_bigonSide (thick : Bool) (d : Fin 2) :
    (E'.bigonSide l thick (crossingAt hs' d) (crossingAt hs' (1 - d))).map E'.pieceTail =
      ([bigonNodes l d (ladderSource (bigonExit l)), bigonPoints l (sideEdge d)] ++
        (bigonEntry l :: bigonInner l thick).map fun i =>
          bigonNodes l (1 - d) (ladderSource i)).map intPoint := by
  obtain ⟨-, hL, hH⟩ := arc_eq hs' hU hint hf d
  have hn := (exists_crossing hs' d).1
  have hn' := (exists_crossing hs' (1 - d)).1
  rw [bigonSide, List.map_cons, List.map_append, List.map_ofFn, List.ofFn_congr hL]
  simp [pieceTail, hn, hn', hH, E'.tail_succEdge]

/-- **The points of the cycles round the bigon.** -/
theorem tails_bigonPieces (thick : Bool) :
    (E'.bigonPieces l thick (crossingAt hs' 0) (crossingAt hs' 1)).map E'.pieceTail =
      (loopPoints l thick).map intPoint := by
  have h₀ := tails_bigonSide hs' hU hint hf thick 0
  have h₁ := tails_bigonSide hs' hU hint hf thick 1
  simp only [show (1 : Fin 2) - 0 = 1 from rfl, show (1 : Fin 2) - 1 = 0 from rfl] at h₀ h₁
  rw [bigonPieces, List.map_append, h₀, h₁, ← List.map_append]
  congr 1
  cases l <;> cases thick <;> rfl

/-- Their number. -/
theorem length_bigonPieces (thick : Bool) :
    (E'.bigonPieces l thick (crossingAt hs' 0) (crossingAt hs' 1)).length =
      (loopPoints l thick).length := by
  simpa using congrArg List.length (tails_bigonPieces hs' hU hint hf thick)

/-- **The cycles are the polygons.** -/
theorem bigonLoop_eq (thick : Bool)
    (j : Fin (E'.bigonPieces l thick (crossingAt hs' 0) (crossingAt hs' 1)).length) :
    E'.bigonLoop l thick (crossingAt hs' 0) (crossingAt hs' 1) j =
      intPoint ((loopPoints l thick).get
        (Fin.cast (length_bigonPieces hs' hU hint hf thick) j)) := by
  have hj : (j : ℕ) < (loopPoints l thick).length :=
    (length_bigonPieces hs' hU hint hf thick) ▸ j.isLt
  have e := congrArg (fun L : List (ℝ × ℝ) => L[(j : ℕ)]?) (tails_bigonPieces hs' hU hint hf thick)
  simp only [List.getElem?_map, List.getElem?_eq_getElem j.isLt, List.getElem?_eq_getElem hj,
    Option.map_some, Option.some.injEq] at e
  simpa [bigonLoop] using e

/-- Their points are in the disc. -/
theorem bigonLoop_mem (thick : Bool)
    (j : Fin (E'.bigonPieces l thick (crossingAt hs' 0) (crossingAt hs' 1)).length) :
    E'.bigonLoop l thick (crossingAt hs' 0) (crossingAt hs' 1) j ∈ disc := by
  rw [bigonLoop_eq hs' hU hint hf thick j]
  have key : ∀ (l thick : Bool), ∀ p ∈ loopPoints l thick,
      (p.1 - 12) ^ 2 + (p.2 - 16) ^ 2 < (20 : ℤ) ^ 2 := by
    decide +kernel
  have h := key l thick _ (List.get_mem _ (Fin.cast (length_bigonPieces hs' hU hint hf thick) j))
  refine interior_subset (lt_mem_interior ?_)
  simp only [intPoint]
  exact_mod_cast h

end StandardAntiBigon

end FloerLinks
