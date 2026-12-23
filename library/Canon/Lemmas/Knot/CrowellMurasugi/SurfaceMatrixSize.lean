/-
A Seifert matrix of the size given by the genus of a surface bounded by a link.
-/
import Canon.Lemmas.Knot.SeifertLinkDuality
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.Surface.FirstHomology
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# A Seifert matrix of a surface, with its size

An oriented surface of genus `g` bounded by a link with `m + 1` components has first homology
free of rank `2 g + m`, so it carries a Seifert matrix with `2 g + m` rows.

* `Knot.IsSeifertMatrix.IsOrientedSurface.exists_onSurface_of_isOfType`: the matrix.
-/

open scoped Manifold ContDiff

namespace Knot.IsSeifertMatrix

variable {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- An oriented surface of genus `g` bounded by a link with `m + 1` components carries a Seifert
matrix with `2 g + m` rows. -/
theorem IsOrientedSurface.exists_onSurface_of_isOfType {m g : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)} (h : IsOrientedSurface L F ν)
    (hF : Surface.IsOfType F g (m + 1) 0) :
    ∃ S : Matrix (Fin (2 * g + m)) (Fin (2 * g + m)) ℤ, OnSurface F ν S := by
  obtain ⟨r, x₀, a, b, hsm, hrep⟩ := h.exists_basis_smooth_loops
  obtain ⟨e⟩ := hF.nonempty_addEquiv_abelianization x₀
  have hr := (b.equivFun.symm.trans e.toIntLinearEquiv).finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hr
  subst hr
  obtain ⟨-, hint, hedge, hν, hunit, ho⟩ := h
  obtain ⟨S, hS⟩ := exists_isSeifertMatrixOfCurves (isCompact_iff_compactSpace.2 hF.compactSpace)
    hint hedge hν hunit (fun γ w hγ hw => (ho γ w hγ hw).1)
    (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) hsm
    (fun i t => by simp only [Circle.periodic_exp t]) (fun i t => (a i (Circle.exp t)).2)
  exact ⟨S, x₀, a, b, hsm, hrep, hS⟩

end Knot.IsSeifertMatrix
