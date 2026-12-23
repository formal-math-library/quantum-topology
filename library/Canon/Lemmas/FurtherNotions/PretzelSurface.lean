import Canon.Lemmas.FurtherNotions.PretzelSurface.Basis
import Canon.Lemmas.FurtherNotions.PretzelSurface.Row
import Canon.Lemmas.FurtherNotions.PretzelSurface.Twist
import Canon.StandardForms.AlexanderBreadth

/-!
# Planar pretzel surfaces

Two discs joined by `m + 1` parallel bands with `t₀, …, tₘ` full twists form a surface of genus
zero with `m + 1` boundary circles: a disc with a row of `m` holes, twisted around the gaps between
neighbouring holes.  The circles around the holes are a basis of its first homology, with the
Seifert matrix `∑ tₖ uₖ uₖᵀ` for `uₖ` the row of their signed passages through the `k`-th band.

## Main results

* `FurtherNotions.PlanarSurface.exists_pretzelSurface`: the surface with given numbers of twists.
* `FurtherNotions.PlanarSurface.exists_pretzelSurface_two_two_neg_two_neg_two` and
  `FurtherNotions.PlanarSurface.exists_pretzelSurface_four_four_neg_two`: two examples.
-/

open scoped Manifold ContDiff Topology
open Knot StandardForms.AlexanderBreadth

noncomputable section

namespace FurtherNotions.PlanarSurface

variable {m : ℕ}

/-- The signed number of passages of the circle around the `i`-th hole through the `k`-th gap. -/
def passage (k : Fin (m + 1)) (i : Fin m) : ℤ :=
  if k = i.castSucc then 1 else if k = i.succ then -1 else 0

/-- The passages are the linking numbers with the circles around the gaps. -/
theorem curveLinkingNumber_gapKnot_holeCurve (k : Fin (m + 1)) (i : Fin m) :
    curveLinkingNumber (gapKnot k 0) (holeCurve (i + 1)) = passage k i := by
  unfold passage
  split_ifs with h h'
  · rw [h, Fin.val_castSucc]
    exact curveLinkingNumber_gapKnot_left _
  · rw [h', Fin.val_succ, Nat.cast_add, Nat.cast_one]
    exact curveLinkingNumber_gapKnot_right _
  · refine curveLinkingNumber_gapKnot_of_far ?_
    have h1 : (k : ℕ) ≠ i := fun e => h (Fin.ext e)
    have h2 : (k : ℕ) ≠ i + 1 := fun e => h' (Fin.ext e)
    rcases lt_or_gt_of_ne h1 with h3 | h3
    · right
      have : (k : ℝ) + 1 ≤ i := by exact_mod_cast h3
      linarith
    · left
      have : (i : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : (i : ℕ) + 2 ≤ k)
      linarith

/-- The passages through all gaps but the last one are unimodular. -/
theorem isUnit_det_passage :
    IsUnit (Matrix.of fun k i : Fin m => passage k.castSucc i).det := by
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij => ?_]
  · simp [passage]
  · have h : i < j := hij
    have h1 : i.castSucc ≠ j.succ := fun e => by
      have := congrArg Fin.val e
      simp at this
      omega
    simp [passage, h.ne, h1]

/-- The disc with a row of holes, before twisting. -/
theorem realises_row :
    Realises (m + 1) 0 (fun k : Fin (m + 1) => gapKnot k 0) (passage (m := m)) 0 :=
  ⟨_, _, _, fun i => holeCurve (i + 1),
    isOrientedSurface_flat rowRadius_pos rowSide_eq edge_row_pos (isOfType_row m),
    isOfType_row m, fun _ => contDiff_holeCurve _, fun _ => periodic_holeCurve _,
    holeCurve_mem_row, gapKnot_notMem_row, curveLinkingNumber_gapKnot_holeCurve,
    ofCurves_zero (fun _ => contDiff_holeCurve _) (fun _ => periodic_holeCurve _) fun _ _ => rfl⟩

/-- **The planar pretzel surface** with `t k` full twists in the `k`-th band. -/
theorem exists_pretzelSurface (t : Fin (m + 1) → ℤ) :
    ∃ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)) (F : Set (EuclideanSpace ℝ (Fin 3))),
      IsConnectedSeifertSurface L F 0 ∧
        IsSeifertMatrixOfSurface L F (∑ k, t k • Matrix.vecMulVec (passage k) (passage k)) := by
  have hx : ∀ j k : Fin (m + 1), j ≠ k → (j : ℝ) + 1 ≤ k ∨ (k : ℝ) + 1 ≤ j := fun j k h => by
    rcases lt_or_gt_of_ne h with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  obtain ⟨L, F, ν, α, hF, hg, hα, hαp, hαF, hc, hu, hS⟩ := Realises.add_sum
    (fun k : Fin (m + 1) => contDiff_gapChart k) (fun k => (gapChart_injective k).injOn)
    (fun k => det_fderiv_gapChart_pos k) (fun j k h => gapKnot_notMem_support (hx k j h.symm))
    (fun j k h => curveLinkingNumber_gapKnot (hx k j h.symm)) t realises_row
  refine ⟨L, F, ⟨⟨ν, hF⟩, hg⟩, ν, hF, ?_⟩
  rw [zero_add] at hS
  refine onSurface_of_isUnit_det (by simp) hF hg hα hαp hαF
    (c := fun k : Fin m => gapKnot k.castSucc 0)
    (fun k => ((gapKnot _).contDiff 0).of_le ENat.LEInfty.out)
    (fun k => (gapKnot _).periodic 0) (fun k => hc k.castSucc) ?_ hS
  have hu' : ∀ (k : Fin (m + 1)) i, curveLinkingNumber (gapKnot k 0) (α i) = passage k i := hu
  simpa only [hu'] using isUnit_det_passage

/-- The pretzel surface with bands of `2`, `2`, `-2` and `-2` half twists. -/
theorem exists_pretzelSurface_two_two_neg_two_neg_two :
    ∃ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 4) (F : Set (EuclideanSpace ℝ (Fin 3))),
      IsConnectedSeifertSurface L F 0 ∧
        IsSeifertMatrixOfSurface L F !![2, -1, 0; -1, 0, 1; 0, 1, -2] := by
  have h : ∑ k, (![1, 1, -1, -1] : Fin 4 → ℤ) k • Matrix.vecMulVec (passage k) (passage k) =
      !![2, -1, 0; -1, 0, 1; 0, 1, -2] := by decide
  exact h ▸ exists_pretzelSurface (m := 3) ![1, 1, -1, -1]

/-- The pretzel surface with bands of `4`, `4` and `-2` half twists. -/
theorem exists_pretzelSurface_four_four_neg_two :
    ∃ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3) (F : Set (EuclideanSpace ℝ (Fin 3))),
      IsConnectedSeifertSurface L F 0 ∧ IsSeifertMatrixOfSurface L F !![4, -2; -2, 1] := by
  have h : ∑ k, (![2, 2, -1] : Fin 3 → ℤ) k • Matrix.vecMulVec (passage k) (passage k) =
      !![4, -2; -2, 1] := by decide
  exact h ▸ exists_pretzelSurface (m := 2) ![2, 2, -1]

end FurtherNotions.PlanarSurface
