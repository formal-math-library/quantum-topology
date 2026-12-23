import Canon.Lemmas.ExtendedBloch.Decorated.PreBlochValue
import Canon.Lemmas.Links3.Proofs.ExtendedBloch.DecoratedSimplex
import Canon.Published3.Bloch.DecoratedTetrahedron

/-!
# Log-parameters and flattenings of decorated tetrahedra

The proofs on the extended Bloch group carry their own log-parameters of a decorated tetrahedron and
their own flattening. This file compares both with the official notions, along the equivalence
between the two kinds of decorated simplices.

## Main results

* `Published3.Links.DecoratedTetrahedron.logParam_simplexEquiv`: the log-parameters agree.
* `Published3.Links.DecoratedTetrahedron.flattening_simplexEquiv`: the flattenings agree.
-/

open Complex Published3.Links.IdealDecoration
open _root_.DecoratedSimplex (Simplex SignedVec pointOf)
open scoped Real

namespace Published3.Links.DecoratedTetrahedron

/-- The points of `ℂ ∪ {∞}` on the lines of the vectors are the same. -/
theorem point_vectorEquiv (u : SignedVec) : (vectorEquiv u).point = pointOf u.rep := by
  conv_lhs => rw [← u.mk_rep]
  rfl

/-- **Log-parameters.** The first two official log-parameters of a decorated tetrahedron are those
of the proofs, and the third is minus their sum. -/
theorem logParam_simplexEquiv (σ : Simplex 4) :
    (simplexEquiv 4 σ).logParam = ![σ.w0, σ.w1, -σ.w0 - σ.w1] := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · simp [DecoratedSimplex.logParam, simplexEquiv, Simplex.w0, Simplex.w1]
    ring

/-- The shapes agree. -/
theorem shape_simplexEquiv (σ : Simplex 4) :
    (simplexEquiv 4 σ).shape = ⟨σ.shape, σ.shape_ne_zero, σ.shape_ne_one⟩ :=
  Subtype.ext <| by
    change PreBloch.crossRatio _ _ _ _ = σ.shape
    simp only [σ.shape_eq_crossRatio, ← point_vectorEquiv]
    rfl

/-- **Flattening.** The official flattening `(z; p, q)` of a decorated tetrahedron has the shape and
the two integers of the proofs. -/
theorem flattening_simplexEquiv (σ : Simplex 4) : (simplexEquiv 4 σ).flattening =
    ⟨⟨σ.shape, σ.shape_ne_zero, σ.shape_ne_one⟩, σ.flatP, σ.flatQ⟩ := by
  have hp : ((simplexEquiv 4 σ).logParam 0 - log (simplexEquiv 4 σ).shape.1).im / π = σ.flatP := by
    rw [shape_simplexEquiv, logParam_simplexEquiv, Matrix.cons_val_zero, ← σ.flatFst_flatP]
    simp [RogersSheets.flatFst, Real.pi_ne_zero]
  have hq : ((simplexEquiv 4 σ).logParam 1 + log (1 - (simplexEquiv 4 σ).shape.1)).im / π =
      σ.flatQ := by
    rw [shape_simplexEquiv, logParam_simplexEquiv, Matrix.cons_val_one, Matrix.cons_val_zero,
      ← σ.flatSnd_flatQ]
    simp [RogersSheets.flatSnd, Real.pi_ne_zero]
  rw [DecoratedSimplex.flattening, hp, hq, shape_simplexEquiv, round_intCast, round_intCast]

end Published3.Links.DecoratedTetrahedron
