/-
Points of the faces and of the edges of the regular ideal octahedron with rational coordinates.
-/
import Canon.Lemmas.Hyperbolic.Borromean.OctahedraGluing

/-!
# Points of the faces and edges of the regular ideal octahedron

The Klein coordinates of eight points of the upper half-space with rational coordinates, one on
each face of the regular ideal octahedron, and of four points on its edges; they lie in the
octahedron.

* `Hyperbolic.Whitehead.kleinCoord_facePoints`: the eight points with the Klein coordinates
  `(±2/5, ±2/5, ±1/5)`.
* `Hyperbolic.Whitehead.kleinCoord_edgePoints`: the four points with the Klein coordinates
  `(2/3, 0, ±1/3)` and `(0, ±2/3, ±1/3)`.
* `Hyperbolic.Whitehead.kleinCoord_innerPoints`: three points of the interior.
* `Hyperbolic.Whitehead.mem_idealOctahedron_of_kleinCoord`: a point with given Klein
  coordinates whose absolute values add up to at most `1` lies in the octahedron.
-/

noncomputable section

namespace Hyperbolic.Whitehead

open Complex UpperHalfSpace

open IsBorromeanStructure (kleinCoord idealOctahedron idealOctahedronFace)

/-- The Klein coordinates of the point `(z, t)`. -/
theorem kleinCoord_mk (z : ℂ) (t : ℝ) (ht : 0 < t) :
    kleinCoord (mk z t ht) = ![2 * z.re / (normSq z + t ^ 2 + 1),
      2 * z.im / (normSq z + t ^ 2 + 1), (normSq z + t ^ 2 - 1) / (normSq z + t ^ 2 + 1)] :=
  rfl

/-- The Klein coordinates of eight points of the faces of the regular ideal octahedron:
the points `(±1/2 ± i/2, 1)` have the coordinates `(±2/5, ±2/5, 1/5)` and the points
`(±1/3 ± i/3, 2/3)` have the coordinates `(±2/5, ±2/5, -1/5)`. -/
theorem kleinCoord_facePoints :
    kleinCoord (mk (-1 / 2 + 1 / 2 * I) 1 one_pos) = ![-2 / 5, 2 / 5, 1 / 5] ∧
    kleinCoord (mk (1 / 2 - 1 / 2 * I) 1 one_pos) = ![2 / 5, -2 / 5, 1 / 5] ∧
    kleinCoord (mk (-1 / 2 - 1 / 2 * I) 1 one_pos) = ![-2 / 5, -2 / 5, 1 / 5] ∧
    kleinCoord (mk (-1 / 3 + 1 / 3 * I) (2 / 3) (by norm_num)) = ![-2 / 5, 2 / 5, -1 / 5] ∧
    kleinCoord (mk (-1 / 3 - 1 / 3 * I) (2 / 3) (by norm_num)) = ![-2 / 5, -2 / 5, -1 / 5] ∧
    kleinCoord (mk (1 / 3 + 1 / 3 * I) (2 / 3) (by norm_num)) = ![2 / 5, 2 / 5, -1 / 5] ∧
    kleinCoord (mk (1 / 3 - 1 / 3 * I) (2 / 3) (by norm_num)) = ![2 / 5, -2 / 5, -1 / 5] ∧
    kleinCoord (mk (1 / 2 + 1 / 2 * I) 1 one_pos) = ![2 / 5, 2 / 5, 1 / 5] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [kleinCoord_mk]
      funext j
      fin_cases j <;> norm_num [normSq_apply]

/-- The Klein coordinates of four points of the edges of the regular ideal octahedron. -/
theorem kleinCoord_edgePoints :
    kleinCoord (mk 1 1 one_pos) = ![2 / 3, 0, 1 / 3] ∧
    kleinCoord (mk I 1 one_pos) = ![0, 2 / 3, 1 / 3] ∧
    kleinCoord (mk (-1 / 2 * I) (1 / 2) (by norm_num)) = ![0, -2 / 3, -1 / 3] ∧
    kleinCoord (mk (1 / 2) (1 / 2) (by norm_num)) = ![2 / 3, 0, -1 / 3] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [kleinCoord_mk]
      funext j
      fin_cases j <;> norm_num [normSq_apply]

/-- A point with the Klein coordinates `k` lies in the regular ideal octahedron if
`|k₀| + |k₁| + |k₂| ≤ 1`. -/
theorem mem_idealOctahedron_of_kleinCoord {p : UpperHalfSpace} {k : Fin 3 → ℝ}
    (h : kleinCoord p = k) (hk : |k 0| + |k 1| + |k 2| ≤ 1) : p ∈ idealOctahedron := by
  change ∑ j, |kleinCoord p j| ≤ 1
  rw [h, Fin.sum_univ_three]
  exact hk

/-- The eight points of the faces lie in the octahedron. -/
theorem facePoints_mem :
    mk (-1 / 2 + 1 / 2 * I) 1 one_pos ∈ idealOctahedron ∧
    mk (1 / 2 - 1 / 2 * I) 1 one_pos ∈ idealOctahedron ∧
    mk (-1 / 2 - 1 / 2 * I) 1 one_pos ∈ idealOctahedron ∧
    mk (-1 / 3 + 1 / 3 * I) (2 / 3) (by norm_num) ∈ idealOctahedron ∧
    mk (-1 / 3 - 1 / 3 * I) (2 / 3) (by norm_num) ∈ idealOctahedron ∧
    mk (1 / 3 + 1 / 3 * I) (2 / 3) (by norm_num) ∈ idealOctahedron ∧
    mk (1 / 3 - 1 / 3 * I) (2 / 3) (by norm_num) ∈ idealOctahedron ∧
    mk (1 / 2 + 1 / 2 * I) 1 one_pos ∈ idealOctahedron := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := kleinCoord_facePoints
  refine ⟨mem_idealOctahedron_of_kleinCoord h1 ?_, mem_idealOctahedron_of_kleinCoord h2 ?_,
    mem_idealOctahedron_of_kleinCoord h3 ?_, mem_idealOctahedron_of_kleinCoord h4 ?_,
    mem_idealOctahedron_of_kleinCoord h5 ?_, mem_idealOctahedron_of_kleinCoord h6 ?_,
    mem_idealOctahedron_of_kleinCoord h7 ?_, mem_idealOctahedron_of_kleinCoord h8 ?_⟩ <;>
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num [abs_of_pos, abs_of_neg]

/-- The four points of the edges lie in the octahedron. -/
theorem edgePoints_mem :
    mk 1 1 one_pos ∈ idealOctahedron ∧ mk I 1 one_pos ∈ idealOctahedron ∧
    mk (-1 / 2 * I) (1 / 2) (by norm_num) ∈ idealOctahedron ∧
    mk (1 / 2) (1 / 2) (by norm_num) ∈ idealOctahedron := by
  obtain ⟨h1, h2, h3, h4⟩ := kleinCoord_edgePoints
  refine ⟨mem_idealOctahedron_of_kleinCoord h1 ?_, mem_idealOctahedron_of_kleinCoord h2 ?_,
    mem_idealOctahedron_of_kleinCoord h3 ?_, mem_idealOctahedron_of_kleinCoord h4 ?_⟩ <;>
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num [abs_of_pos, abs_of_neg]

/-- The Klein coordinates of three points of the interior of the regular ideal octahedron: its
centre `(0, 1)` and the points `(-1/2, 2)` and `(1/2, 2)`. -/
theorem kleinCoord_innerPoints :
    kleinCoord (mk 0 1 one_pos) = ![0, 0, 0] ∧
    kleinCoord (mk (-1 / 2) 2 two_pos) = ![-4 / 21, 0, 13 / 21] ∧
    kleinCoord (mk (1 / 2) 2 two_pos) = ![4 / 21, 0, 13 / 21] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [kleinCoord_mk]
      funext j
      fin_cases j <;> norm_num [normSq_apply]

/-- The three points of the interior lie in the octahedron. -/
theorem innerPoints_mem :
    mk 0 1 one_pos ∈ idealOctahedron ∧ mk (-1 / 2) 2 two_pos ∈ idealOctahedron ∧
    mk (1 / 2) 2 two_pos ∈ idealOctahedron := by
  obtain ⟨h1, h2, h3⟩ := kleinCoord_innerPoints
  refine ⟨mem_idealOctahedron_of_kleinCoord h1 ?_, mem_idealOctahedron_of_kleinCoord h2 ?_,
    mem_idealOctahedron_of_kleinCoord h3 ?_⟩ <;>
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num [abs_of_pos, abs_of_neg]

end Hyperbolic.Whitehead

end
