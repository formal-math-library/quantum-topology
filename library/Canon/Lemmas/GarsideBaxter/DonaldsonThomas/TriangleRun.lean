import Mathlib.Data.List.Basic

/-!
# The run of the involution of one `m`-triangle

The vertex `(x, z)` of the `m`-triangulation of a triangle has the weights `x`, `m - x - z`, `z`
of three corners.  The run of the involution `C_t` of Goncharov and Shen has stages
`i = 1, …, m - 2`; the stage `i` has rows `d = 0, …, i - 1`, and the row `d` mutates at the
vertices `(x, z)` with `x + z + d = i + 1`, none of which has an arrow to another.

## Main definitions

* `triangleRow`, `triangleStage`, `triangleRun`.
-/

namespace GarsideBaxter.DonaldsonThomas

variable {ι : Type*}

/-- The row `d` of the stage `i`: the vertices `(x, z)` with `x + z + d = i + 1`, `x` falling. -/
def triangleRow (v : ℕ → ℕ → ι) (i d : ℕ) : List ι :=
  (List.range (i - d)).map fun a => v (i - d - a) (a + 1)

/-- The stage `i`: its rows in turn. -/
def triangleStage (v : ℕ → ℕ → ι) (i : ℕ) : List ι :=
  (List.range i).flatMap (triangleRow v i)

/-- The run of the involution of one triangle: the stages `1, …, m - 2`. -/
def triangleRun (v : ℕ → ℕ → ι) (m : ℕ) : List ι :=
  (List.range (m - 2)).flatMap fun a => triangleStage v (a + 1)

/-- The membership in a row. -/
theorem mem_triangleRow {v : ℕ → ℕ → ι} {i d : ℕ} {j : ι} :
    j ∈ triangleRow v i d ↔ ∃ x z, 0 < x ∧ 0 < z ∧ x + z + d = i + 1 ∧ v x z = j := by
  simp only [triangleRow, List.mem_map, List.mem_range]
  refine ⟨fun ⟨a, ha, e⟩ => ⟨_, _, by omega, by omega, by omega, e⟩, ?_⟩
  rintro ⟨x, z, hx, hz, hd, rfl⟩
  exact ⟨z - 1, by omega, by rw [show i - d - (z - 1) = x by omega, show z - 1 + 1 = z by omega]⟩

end GarsideBaxter.DonaldsonThomas
