/-
Domains of the code with the diagonal piece that end at a crossing on its diagonal.
-/
import Canon.Lemmas.FloerTheory.DiagonalPiece.Regions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Corner functions of the diagonal piece

A non-negative corner function of the code with the diagonal piece, constant on the circuits and
zero at the marked corners, jumps at the crossings of the piece by that of the source less that of
the target.  When the target has a turning crossing, the marked corners there force the source to
have the same one, and then all cells of the piece carry zero, so the function vanishes at the
extra point.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsDiagonal`: the turning crossings of the piece.

## Main results

* `FloerTheory.BorderedUniqueness.eq_and_eq_zero_of_diagonal`: the vanishing.
-/

namespace FloerTheory.BorderedUniqueness

open BorderedFloer BorderedFloer.CurvePairing
  HeegaardFloer FloerTheory.DiagonalPiece

variable {m : ℕ} {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₀ : Finset (Fin m × ZMod 4)}

/-- The crossing is one of the two on the diagonal. -/
def IsDiagonal (q : Path) : Prop :=
  q.1.1 = q.1.2

instance (q : Path) : Decidable (IsDiagonal q) := by
  unfold IsDiagonal
  infer_instance

variable {N : Fin (m + 8) × ZMod 4 → ℤ}
  (hface : ∀ d, N (faceNext (edge p₀ edge₀) d) = N d) (hP : ∀ d ∈ marked p₀ P₀, N d = 0)

include hface hP in
/-- Corners of one cell carry one value, outer cells carry none. -/
theorem exists_cellValue :
    ∃ V : Fin 4 × Fin 4 → ℤ, (∀ c, IsOuterCell c → V c = 0) ∧
      ∀ q j, N (newPoint q, j) = V (cornerCell q j) := by
  classical
  have hnext : ∀ a b : Path × ZMod 4, pieceNext a = some b →
      N (newPoint b.1, b.2) = N (newPoint a.1, a.2) := fun a b e =>
    (congrArg N (faceNext_inner (p₀ := p₀) (edge₀ := edge₀) e)).symm.trans (hface _)
  choose s hs using exists_corner
  refine ⟨fun c => if h : IsOuterCell c then 0 else N (newPoint (s c h).1, (s c h).2),
    fun c h => dif_pos h, fun q j => ?_⟩
  show N (newPoint q, j) = dite _ _ _
  by_cases ho : IsOuterCell (cornerCell q j)
  · rw [dif_pos ho]
    exact hP _ ((mem_marked_new q j).2 (Or.inl ho))
  rw [dif_neg ho]
  rcases same_cell (q, j) (s _ ho) ho (hs _ ho).symm with e | e | e | e
  · rw [e]
  · exact (hnext _ _ e).symm
  · exact hnext _ _ e
  · obtain ⟨u, hu, hu'⟩ := Option.bind_eq_some_iff.1 e
    exact ((hnext _ _ hu').trans (hnext _ _ hu)).symm

/-- Two opposite corners at a crossing on the diagonal are outer. -/
theorem diagonal_outer : ∀ q : Path, IsDiagonal q →
    IsOuterCell (cornerCell q 1) ∧ IsOuterCell (cornerCell q 3) := by
  decide +kernel

variable {π q : Path} (h0 : ∀ d, 0 ≤ N d)
  (hjump : ∀ q', N (newPoint q', 0) - N (newPoint q', 1) + N (newPoint q', 2) - N (newPoint q', 3) =
    (if q' = π then 1 else 0) - if q' = q then 1 else 0)

include hface hP h0 hjump in
/-- **The vanishing at the piece.**  A corner function to a generator with a turning crossing comes
from one with the same crossing and is zero at every corner at the extra point. -/
theorem eq_and_eq_zero_of_diagonal
    (hq : IsDiagonal q) : π = q ∧ ∀ j, N (oldPoint p₀, j) = 0 := by
  obtain ⟨V, hout, hV⟩ := exists_cellValue hface hP
  have hnn : ∀ q' : Path, ∀ j, 0 ≤ V (cornerCell q' j) := fun q' j => hV q' j ▸ h0 _
  have jump : ∀ q' : Path,
      V (cornerCell q' 0) - V (cornerCell q' 1) + V (cornerCell q' 2) - V (cornerCell q' 3) =
        (if q' = π then 1 else 0) - if q' = q then 1 else 0 := fun q' => by
    rw [← hV, ← hV, ← hV, ← hV, hjump]
  -- the source is at the same crossing
  obtain rfl : π = q := by
    have h := jump q
    have o1 := diagonal_outer q hq
    rw [hout _ o1.1, hout _ o1.2, if_pos rfl] at h
    by_contra hne
    rw [if_neg (Ne.symm hne)] at h
    have := hnn q 0
    have := hnn q 2
    linarith
  have hz : ∀ c, V c = 0 := by
    have g := fun q' => (jump q').trans (sub_self _)
    have h00 := g ⟨(0, 0), by decide⟩
    have h11 := g ⟨(1, 1), by decide⟩
    have h01 := g ⟨(0, 1), by decide⟩
    have h12 := g ⟨(1, 2), by decide⟩
    have h23 := g ⟨(2, 3), by decide⟩
    have h02 := g ⟨(0, 2), by decide⟩
    have h13 := g ⟨(1, 3), by decide⟩
    have n00 := hnn ⟨(0, 0), by decide⟩ 0
    have n22 := hnn ⟨(0, 0), by decide⟩ 2
    have n11 := hnn ⟨(1, 1), by decide⟩ 0
    have n33 := hnn ⟨(1, 1), by decide⟩ 2
    simp +decide [cornerCell, hout] at h00 h11 h01 h12 h23 h02 h13 n00 n22 n11 n33
    intro c
    by_cases ho : IsOuterCell c
    · exact hout c ho
    obtain ⟨i, j⟩ := c
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd (by decide) ho
        | simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith
  refine ⟨rfl, fun j => ?_⟩
  rw [← hface, faceNext_extra, hV, hz]

end FloerTheory.BorderedUniqueness
