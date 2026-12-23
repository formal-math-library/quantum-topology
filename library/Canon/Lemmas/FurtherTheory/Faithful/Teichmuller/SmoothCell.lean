/-
The representations of the cell of positive representations in PGL₂(ℝ) depend smoothly on the
coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.SmoothClass
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.PositiveModel

/-!
# Smoothness of the cell in `PGL₂(ℝ)`

In rank two a developed polygon has edge functions only.  Its pairings, their monodromies and the
twist are products of crossings and eigenframes, so the representation of a point of the cell is a
smooth function of the coordinates.

## Main statements

* `FurtherTheory.Faithful.smoothClassOn_vertexMove`: the pairings.
* `FurtherTheory.Faithful.smoothClassOn_cellHom`: the representation.
-/

open Matrix FockGoncharov GarsideBaxter.DonaldsonThomas GarsideBaxter.HigherTeichmuller
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R K : Set E} {r : ℕ}

/-- There are no positive triples of weights with sum two. -/
instance isEmpty_tripleIndex_two : IsEmpty (TripleIndex 2) :=
  ⟨fun w => by
    obtain ⟨hs, hpos⟩ := Finset.mem_filter.1 w.2
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hs
    have h0 := hpos 0
    have h1 := hpos 1
    have h2 := hpos 2
    omega⟩

/-- In rank two all faces have the same flags. -/
theorem cellTriple_two (x x' : CellCoord r 2) : cellTriple x = cellTriple x' := by
  funext t
  have h : ∀ (v v' : TripleIndex 2 → ℝ) (h : ∀ w, v w ≠ 0) (h' : ∀ w, v' w ≠ 0),
      (fun i => (tableFrames (isFullTable_extendTriples h) i : Flag ℝ 2)) =
        fun i => (tableFrames (isFullTable_extendTriples h') i : Flag ℝ 2) := by
    intro v v' h h'
    obtain rfl := Subsingleton.elim v v'
    rfl
  exact h (faceValue x t) (faceValue x' t) (fun w => (faceValue_pos x t w).ne') fun w =>
    (faceValue_pos x' t w).ne'

variable {x : E → CellCoord r 2} (hx : ∀ z ∈ K, ContDiffAt ℝ ∞ x z)
include hx

/-- The edge functions are smooth. -/
theorem contDiffAt_sideValue (q : CellFace r × Fin 3) (a : ℕ) :
    ∀ z ∈ K, ContDiffAt ℝ ∞ (fun y => sideValue (x y) q a) z := fun z hz =>
  ((LinearMap.toContinuousLinearMap (sideLog q a)).contDiff.contDiffAt.comp z (hx z hz)).exp

/-- The gluing elements are smooth. -/
theorem smoothClassOn_cellCrossing (q : CellFace r × Fin 3) :
    SmoothClassOn R K fun y => cellCrossing (x y) q := by
  have h := ((SmoothClassOn.const R K (projFrame (sideTriple (cellTriple (0 : CellCoord r 2))
    (mateSide q)))).inv.mul (SmoothClassOn.crossClass (ξ := fun y => sideValue (x y) q)
      (contDiffAt_sideValue hx q 1) fun y => (sideValue_pos (x y) q 1).ne')).mul
        (SmoothClassOn.const R K (projFrame (sideTriple (cellTriple (0 : CellCoord r 2)) q)))
  refine h.congr fun y _ => ?_
  rw [cellCrossing, cellTriple_two (x y) 0]
  rfl

/-- The changes of charts along the diagonals are smooth. -/
theorem smoothClassOn_develop (t : CellFace r) : SmoothClassOn R K fun y => develop (x y) t := by
  induction t using Fin.induction with
  | zero => exact SmoothClassOn.const R K 1
  | succ t ih => exact (smoothClassOn_cellCrossing hx _).mul ih

/-- The frames of the sides are smooth. -/
theorem smoothClassOn_devFrame (q : CellFace r × Fin 3) :
    SmoothClassOn R K fun y => devFrame (x y) q := by
  refine ((SmoothClassOn.const R K (projFrame (sideTriple (cellTriple (0 : CellCoord r 2)) q))).mul
    (smoothClassOn_develop hx q.1)).congr fun y _ => ?_
  rw [devFrame, cellTriple_two (x y) 0]

/-- **The pairings are smooth.** -/
theorem smoothClassOn_vertexMove (j : Fin (4 * r + 6)) :
    SmoothClassOn R K fun y => vertexMove (x y) j :=
  ((smoothClassOn_develop hx _).inv.mul (smoothClassOn_cellCrossing hx _)).mul
    (smoothClassOn_develop hx _)

/-- The monodromies are smooth. -/
theorem smoothClassOn_cycleMove (j : Fin (4 * r + 6)) :
    SmoothClassOn R K fun y => cycleMove (x y) j := by
  suffices h : ∀ n, SmoothClassOn R K fun y =>
      chainProduct (fun i => vertexMove (x y) (j + i • vertexStep r)) n from h _
  intro n
  induction n with
  | zero => exact SmoothClassOn.const R K 1
  | succ n ih => exact (smoothClassOn_vertexMove hx _).mul ih

omit hx

variable {c : E → CellParam r 2} (hc : ∀ z ∈ K, ContDiffAt ℝ ∞ (fun y => (c y).1.1) z)
  (ht : ∀ z ∈ K, ContDiffAt ℝ ∞ (fun y => (c y).2) z) (hK : K ⊆ R)
include hc ht hK

/-- The twist is smooth. -/
theorem smoothClassOn_cellTwist : SmoothClassOn R K fun y => cellTwist (c y).1.1 (c y).2 := by
  have hframe : ∀ j, SmoothClassOn R K fun y => eigenFrame (devFrame (c y).1.1 (polygonSide j))
      (cycleMove (c y).1.1 j) := fun j =>
    (smoothClassOn_devFrame hc _).eigenFrame (smoothClassOn_cycleMove hc j) hK
      fun y _ => ⟨_, isTriangularClass_monodromy _ two_pos j,
        ((c y).1.2.strictMono_cycleDiagonal (Nat.mod_lt _ two_pos)).injective⟩
  refine ((hframe (halfTurn r)).inv.mul (SmoothClassOn.crossClass (ξ := fun y => twistValue (c y).2)
    (fun z hz => ?_) fun y => (twistValue_pos _ 1).ne')).mul (hframe 0)
  have e : ∀ y, twistValue (c y).2 1 = Real.exp ((c y).2 0) := fun y => twistValue_succ _ 0
  simp only [e]
  exact (contDiffAt_pi.1 (ht z hz) 0).exp

/-- **The representation of a point of the cell is smooth** in the coordinates and the twist. -/
theorem smoothClassOn_cellHom (γ : CellGroup r) :
    SmoothClassOn R K fun y => pglHom (cellHom (c y)) γ := by
  refine SmoothClassOn.of_closure (PresentedGroup.closure_range_of _) ?_ γ
  rintro _ ⟨i, rfl⟩
  refine SmoothClassOn.congr (f := fun y => cellLetter (c y).1.1 (c y).2 i) ?_ fun y _ =>
    cellHom_of _ _
  refine Fin.cases ?_ (fun i => ?_) i
  · exact smoothClassOn_cellTwist hc ht hK
  · exact (smoothClassOn_vertexMove hc _).inv

end FurtherTheory.Faithful
