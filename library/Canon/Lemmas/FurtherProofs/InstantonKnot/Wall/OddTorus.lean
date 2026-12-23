/-
The tori of the product of a sphere and a flat torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.TorusLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.FibreTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.TorusPair
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.WallBundle

/-!
# The tori of the product of a sphere and a torus

The bundle of the wall is odd over the tori.

## Main result

* `FurtherProofs.InstantonKnot.isOddTorus_wallLine`
-/

open Manifold Metric

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem proj_add (z : ℝ × ℝ) (m n : ℤ) :
    FlatTorus.proj !₂[z.1 + m, z.2 + n] = FlatTorus.proj !₂[z.1, z.2] := by
  refine FlatTorus.proj_eq_proj_iff.2 fun i => ?_
  fin_cases i
  · exact ⟨-m, by simp⟩
  · exact ⟨-n, by simp⟩

variable {r : ℝ} {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}

/-- **The tori are odd.** -/
theorem isOddTorus_wallLine :
    (wallLine r).toQuaternionBundle.IsOddTorus fun z => (x, FlatTorus.proj !₂[z.1, z.2]) := by
  obtain ⟨f, hf, hf1, hf2⟩ := exists_squareLine_pair 0
  obtain ⟨i, hi⟩ : ∃ i, sphereLine x i i ≠ 0 := by
    by_contra! h
    have h0 := congrArg₂ (· + ·) (h 0) (h 1)
    simp [sphereLine, ← add_div] at h0
  refine (isOfLine_wallLine r hf hf1).isOddTorus_of_isLineOf hf2 (a := finProdFinEquiv (i, 0))
    (b := finProdFinEquiv (i, 1)) (u := fun _ => sphereLine x i i) (c := 0) (contMDiff_fibre x)
    (fun z => by simpa using congrArg (x, ·) (proj_add z 1 0))
    (fun z => by simpa using congrArg (x, ·) (proj_add z 0 1)) (differentiable_const _)
    (fun _ => hi) (fun z => ?_) fun z => ?_ <;> simp [tensorLine]

end FurtherProofs.InstantonKnot
