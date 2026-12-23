/-
The two marked points of the torus lie in the disc.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Discs
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.HalfShift

/-!
# Two marked points in the disc

The torus marked at `(1 / 4, 1 / 2)` and `(3 / 4, 1 / 2)` has its points in the disc of the square.

## Main results

* `LevelVacua.mem_points_circleTorus_iff_innerPair`: the points are those of the disc.
-/

noncomputable section

open BordismB BordismB.MarkedSurface Manifold FarTopology.ConformalBlocks

namespace LevelVacua

/-- The two marked points of the torus are those of the disc. -/
theorem mem_points_circleTorus_iff_innerPair {φ : CapChart (circleTorus ∅)}
    (hφ : ∀ x, φ.toFun x = FlatTorus.proj (squareChart 0 1 1 x)) (y : FlatTorus 2) :
    y ∈ (circleTorus {1 / 4, 3 / 4}).points ↔ ∃ x ∈ innerPair, φ.toFun x = y := by
  have hi : innerPair.image (fun x => squareChart 0 1 1 x 0) = {1 / 4, 3 / 4} := by
    rw [image_innerPair]
    norm_num
  have hx : ∀ x ∈ innerPair, squareChart 0 1 1 x = !₂[squareChart 0 1 1 x 0, 1 / 2] :=
    fun x hx => by
      ext i
      fin_cases i
      · rfl
      · simp [squareChart, (norm_lt_of_mem_innerPair hx).2]
  rw [mem_points_circleTorus, ← hi]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 ht
    exact ⟨x, hx', by rw [hφ, ← hx x hx']⟩
  · rintro ⟨x, hx', rfl⟩
    exact ⟨_, Finset.mem_image_of_mem _ hx', by rw [hφ, ← hx x hx']⟩

end LevelVacua
