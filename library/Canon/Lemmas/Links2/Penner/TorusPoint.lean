/-
Points of the decorated Teichmüller space of the once-punctured torus.
-/
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Lemmas.Teichmuller.Penner.PtolemyRelation
import Canon.Surface.PuncturedTorus
import Canon.Teichmuller.LambdaLength

/-!
# Decorated metrics on the once-punctured torus

The once-punctured torus, with its ideal triangulation of two triangles and three edges, is the
smallest example for Penner's coordinates: there is a decorated metric with any three given lambda
lengths, and the diagonal of the square can be flipped.
-/

namespace Published2.Penner

open Set Teichmuller Teichmuller.DecoratedSpace

/-- The inclusion of the torus without a point in the torus. -/
abbrev torusInclusion : Surface.puncturedTorus → Circle × Circle :=
  Subtype.val

/-- The torus without a point is a surface of genus one with one puncture. -/
theorem isPuncturedSurface_torusInclusion : Surface.IsPuncturedSurface torusInclusion 1 1 := by
  have hr : (range torusInclusion)ᶜ = {1} := by
    ext z
    simp [torusInclusion, Surface.puncturedTorus]
  exact ⟨Surface.isOfType_torus, Surface.puncturedTorus.isOpen.isOpenEmbedding_subtypeVal,
    by rw [hr]; exact finite_singleton _, by rw [hr, ncard_singleton]⟩

/-- There is a decorated metric with given lambda lengths. -/
theorem exists_pennerCoordinate_torus_eq {y : Fin 3 → ℝ} (hy : ∀ e, 0 < y e) :
    ∃ x : DecoratedSpace torusInclusion, ∀ e,
      pennerCoordinate x (Surface.IdealTriangulation.puncturedTorus.edgeSet e) = y e := by
  obtain ⟨-, -, -, Φ, hΦ⟩ := exists_homeomorph_lambdaLength isPuncturedSurface_torusInclusion
    Surface.IdealTriangulation.puncturedTorus
  exact ⟨Φ.symm fun e => ⟨y e, hy e⟩, fun e => by rw [pennerCoordinate, ← hΦ, Φ.apply_symm_apply]⟩

/-- The diagonal of the square can be flipped. -/
theorem exists_isDiagonalExchange_torus :
    ∃ T' : Surface.IdealTriangulation Surface.puncturedTorus (Fin 2) (Fin 3),
      Surface.IdealTriangulation.puncturedTorus.IsDiagonalExchange T' 0 2 1 0 :=
  ⟨_, Surface.IdealTriangulation.isDiagonalExchange_diagonalExchange
    (T := Surface.IdealTriangulation.puncturedTorus) (f₁ := 0) (f₂ := 1) (k₁ := 2) (k₂ := 0)
    (by decide) rfl⟩

/-- A decorated metric and a flip of the diagonal.  The two pairs of opposite sides of the square
are two edges, with the lambda lengths `√2` and `2√2`; the old diagonal has the lambda length `√2`,
and the product of the two diagonals is `10`. -/
theorem exists_torus_flip :
    ∃ (x : DecoratedSpace torusInclusion)
      (T' : Surface.IdealTriangulation Surface.puncturedTorus (Fin 2) (Fin 3)),
      Surface.IdealTriangulation.puncturedTorus.IsDiagonalExchange T' 0 2 1 0 ∧
        (∀ e, lambdaLength x (Surface.IdealTriangulation.puncturedTorus.edgeSet e) =
          √2 * ![1, 2, 1] e) ∧
        lambdaLength x (Surface.IdealTriangulation.puncturedTorus.edgeSet 2) *
          lambdaLength x (T'.edgeSet 2) = 10 := by
  obtain ⟨x, hx⟩ := exists_pennerCoordinate_torus_eq (y := ![1, 2, 1]) fun e => by
    fin_cases e <;> norm_num
  obtain ⟨T', hT⟩ := exists_isDiagonalExchange_torus
  have h4 : ∀ e, lambdaLength x (Surface.IdealTriangulation.puncturedTorus.edgeSet e) =
      √2 * ![1, 2, 1] e := fun e => by
    rw [← hx e, pennerCoordinate, lambdaLength]
  refine ⟨x, T', hT, h4, ?_⟩
  have h := (ptolemy_of_isDiagonalExchange isPuncturedSurface_torusInclusion _ _ (by decide) hT x).1
  let lam : Fin 3 → ℝ := fun e => lambdaLength x (Surface.IdealTriangulation.puncturedTorus.edgeSet e)
  have h5 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  refine h.trans ?_
  change lam 0 * lam 0 + lam 1 * lam 1 = 10
  rw [show lam 0 = √2 * 1 from h4 0, show lam 1 = √2 * 2 from h4 1]
  linear_combination 5 * h5

end Published2.Penner
