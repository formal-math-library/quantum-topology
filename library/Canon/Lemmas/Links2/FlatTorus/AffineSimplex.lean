/-
Equal straight simplices in a torus.
-/
import Canon.Lemmas.Manifold.TorusFundamentalCycle

/-!
# Straight simplices of a torus

Two straight simplices of `ℝᵈ` that give the same singular simplex of the torus `ℝᵈ / ℤᵈ` differ by
integer vectors at all points with the same barycentric coordinates.
-/

namespace Published2.FlatTorus

open Manifold.FlatTorus

/-- If the straight simplices with the vertices `p` and `q` give the same singular simplex of the
torus, then the coordinates of the points with the barycentric coordinates `s` differ by an
integer. -/
theorem exists_int_of_affineSimplex_eq {d n : ℕ} {p q : Fin (n + 1) → EuclideanSpace ℝ (Fin d)}
    (h : SingularSimplex.affineSimplex (projMap d) p = SingularSimplex.affineSimplex (projMap d) q)
    {s : Fin (n + 1) → ℝ} (h₀ : ∀ i, 0 ≤ s i) (h₁ : ∑ i, s i = 1) (j : Fin d) :
    ∃ m : ℤ, ∑ i, s i * q i j - ∑ i, s i * p i j = m := by
  have h₂ := DFunLike.congr_fun (congrArg SingularSimplex.toMap h) ⟨s, h₀, h₁⟩
  rw [SingularSimplex.affineSimplex, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
    SingularSimplex.toMap_ofMap] at h₂
  obtain ⟨m, hm⟩ := proj_eq_proj_iff.1 h₂ j
  rw [affine_apply_coord, affine_apply_coord] at hm
  exact ⟨m, hm⟩

end Published2.FlatTorus
