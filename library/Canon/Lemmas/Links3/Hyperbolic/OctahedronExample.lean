import Canon.Geometry.Hyperbolic.TruncatedTetrahedron

/-!
# The regular ideal octahedron as a truncated tetrahedron

The four faces have the normals `(1, s)` for the four sign vectors `s` with product `1`. Every two
faces are tangent at infinity, so that all dihedral angles are `0`.

## Main definitions

* `Published3.octahedronExample`: this truncated tetrahedron.
-/

noncomputable section

open UpperHalfSpace

namespace Published3

/-- The normals of the four faces. -/
def octahedronNormal : Fin 4 → Fin 4 → ℝ :=
  ![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]

/-- The regular ideal octahedron as a truncated tetrahedron. -/
def octahedronExample : TruncatedTetrahedron where
  normal := octahedronNormal
  vertex := ![![1, -1, -1, -1], ![1, -1, 1, 1], ![1, 1, -1, 1], ![1, 1, 1, -1]]
  normal_spacelike i := by fin_cases i <;> simp [minkowskiPairing, octahedronNormal]
  vertex_orthogonal i t h := by
    revert h
    fin_cases i <;> fin_cases t <;> intro h <;>
      first | exact (h rfl).elim | simp [minkowskiPairing, octahedronNormal]
  vertex_pairing_pos t := by
    fin_cases t <;> simp [minkowskiPairing, octahedronNormal] <;> norm_num
  vertex_hyperideal t := by fin_cases t <;> simp [minkowskiPairing]
  nonempty := ⟨⟨!₂[0, 0, 1], by simp⟩, fun i => by
    fin_cases i <;> simp [minkowskiPairing, toMinkowski, octahedronNormal]⟩
  faces_meet i j h := by
    refine ⟨fun k => (octahedronNormal i k + octahedronNormal j k) / 2, ?_⟩
    revert h
    fin_cases i <;> fin_cases j <;> intro h <;>
      first
      | exact (h rfl).elim
      | refine ⟨fun e => by simpa [octahedronNormal] using congrFun e 0, ?_⟩
        simp [minkowskiPairing, octahedronNormal, Fin.forall_fin_succ]
  truncations_disjoint i j h p := by
    have hp : toMinkowski p 1 ^ 2 + toMinkowski p 2 ^ 2 + toMinkowski p 3 ^ 2 + 1 =
        toMinkowski p 0 ^ 2 := by
      have h := p.height_pos
      simp [toMinkowski]
      field_simp
      ring
    rintro ⟨h1, h2⟩
    simp only [minkowskiPairing] at h1 h2
    generalize toMinkowski p 0 = t, toMinkowski p 1 = x, toMinkowski p 2 = y,
      toMinkowski p 3 = z at hp h1 h2
    have key (u : ℝ) (hu : u ^ 2 < t ^ 2) (h0 : t + u = 0) : False := by
      rw [eq_neg_of_add_eq_zero_left h0] at hu
      simp at hu
    have hx : x ^ 2 < t ^ 2 := by linarith [sq_nonneg y, sq_nonneg z]
    have hy : y ^ 2 < t ^ 2 := by linarith [sq_nonneg x, sq_nonneg z]
    have hz : z ^ 2 < t ^ 2 := by linarith [sq_nonneg x, sq_nonneg y]
    revert h h1 h2
    fin_cases i <;> fin_cases j <;> intro h h1 h2
    all_goals first
      | exact h rfl
      | simp at h1 h2
        first
        | exact key x hx (by linarith)
        | exact key y hy (by linarith)
        | exact key z hz (by linarith)
        | exact key (-x) (by rwa [neg_sq]) (by linarith)
        | exact key (-y) (by rwa [neg_sq]) (by linarith)
        | exact key (-z) (by rwa [neg_sq]) (by linarith)

end Published3

end
