import Canon.Published2.LefschetzComplex.Basic

/-!
# The boundary map of a Lefschetz complex

Its values on cells, the fact that it squares to zero, and its behaviour under automorphisms.
-/

universe u v

namespace Published2.LefschetzComplex

variable {R : Type u} [CommRing R] (K : LefschetzComplex.{u, v} R)

/-- The boundary of a multiple of one cell. -/
@[simp]
theorem boundary_single (n : ℕ) (a : K.Cell (n + 1)) (r : R) :
    K.boundary n (Finsupp.single a r) = r • K.incidence n a :=
  Finsupp.linearCombination_single R r a

/-- The boundary of a boundary vanishes. -/
theorem boundary_boundary (n : ℕ) (x : K.Cell (n + 2) →₀ R) :
    K.boundary n (K.boundary (n + 1) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single a r =>
    have h : K.boundary n (K.incidence (n + 1) a) = 0 := by
      ext c
      simpa [boundary, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply] using
        K.sum_incidence n a c
    rw [boundary_single, map_smul, h, smul_zero]

variable {K} in
/-- The boundary of the image of a cell under an automorphism is the image of its boundary. -/
theorem IsCellular.incidence_smul {G : Type*} [Group G] [∀ n, MulAction G (K.Cell n)]
    (h : K.IsCellular G) (n : ℕ) (g : G) (a : K.Cell (n + 1)) :
    K.incidence n (g • a) = (K.incidence n a).mapDomain (g • ·) := by
  ext b
  conv_rhs => rw [← smul_inv_smul g b]
  rw [Finsupp.mapDomain_apply (MulAction.injective g), ← h n g a, smul_inv_smul]

end Published2.LefschetzComplex
