/-
The Weil–Petersson form of the once-punctured torus is not zero.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.LambdaForm
import Canon.Lemmas.Teichmuller.Penner.VaryingLength

/-!
# The Weil–Petersson form of the once-punctured torus

In the lambda lengths `a`, `b`, `c` of the three arcs of an ideal triangulation the form is twice
`d log a ∧ d log b + d log b ∧ d log c + d log c ∧ d log a`.

## Main results

* `FurtherNotions.WeilPetersson.exists_forget`: the Teichmüller space in lambda lengths.
* `FurtherNotions.WeilPetersson.exists_dual_puncturedTorus`: dual quadratic differentials with a product
  that is not real.
-/

open UpperHalfPlane

namespace FurtherNotions.WeilPetersson

open Teichmuller

/-- The map that forgets the horocycles, in the lambda lengths of an ideal triangulation. -/
theorem exists_forget {S Sbar F K : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {j : S → Sbar} {g n : ℕ} (hS : Surface.IsPuncturedSurface j g n)
    (T : Surface.IdealTriangulation S F K) :
    ∃ X : (K → ℝ) → FiniteAreaSpace S, ∀ x : DecoratedSpace j,
      X (fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)) = x.forget := by
  obtain ⟨-, -, -, Φ, hΦ⟩ := exists_homeomorph_lambdaLength (j := j) hS T
  refine ⟨fun u => (Φ.symm fun e => ⟨if 0 < u e then u e else 1, by split_ifs <;> simp_all⟩).forget,
    fun x => congrArg DecoratedSpace.forget (Φ.symm_apply_eq.2 (funext fun e => Subtype.ext ?_))⟩
  simp [hΦ, Real.exp_pos]

/-- **The form of the once-punctured torus** at the point with the lambda lengths `1`, as a product
of dual quadratic differentials.  It has the value `8` on the first two coordinate vectors. -/
theorem exists_dual_puncturedTorus :
    ∃ (X : (Fin 3 → ℝ) → FiniteAreaSpace Surface.puncturedTorus) (p : ℍ → Surface.puncturedTorus)
      (hp : IsFiniteAreaUniformization p) (ψ : (Fin 3 → ℝ) → QuadraticDifferential p),
      (∀ x : DecoratedSpace (Subtype.val : Surface.puncturedTorus → Circle × Circle),
        X (fun e => Real.exp (DecoratedSpace.signedLength x
          (Surface.IdealTriangulation.puncturedTorus.edgeSet e) / 2)) = x.forget) ∧
      FurtherTheory.IsOrientedAtlas
        (FurtherTheory.positiveCharts Surface.IdealTriangulation.puncturedTorus) ∧
      FiniteAreaSpace.mk p hp = X 1 ∧
      (∀ e ∈ FurtherTheory.positiveCharts Surface.IdealTriangulation.puncturedTorus, ∀ z : ℍ,
        p z ∈ e.source → IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z) ∧
      (∀ v, IsDual X 1 v p (ψ v)) ∧
      (coMetric p (ψ (Pi.single 1 1)) (ψ (Pi.single 0 1))).im = 8 := by
  obtain ⟨X, hX⟩ := exists_forget isPuncturedSurface_puncturedTorus
    Surface.IdealTriangulation.puncturedTorus
  obtain ⟨p, hp, ψ, hpX, ho, hψ, hform⟩ := exists_dual_of_forget isPuncturedSurface_puncturedTorus
    Surface.IdealTriangulation.puncturedTorus one_pos (X := X) (by simpa using hX) (y := 1)
    fun _ => one_pos
  refine ⟨X, p, hp, ψ, hX, FurtherTheory.isOrientedAtlas_positiveCharts
    isPuncturedSurface_puncturedTorus _, hpX, ho, hψ, ?_⟩
  have hside : Surface.IdealTriangulation.puncturedTorus.side =
    Surface.IdealTriangulation.torusSide := rfl
  rw [← hform, div_one, div_one]
  simp [Penner.sideForm, Fin.sum_univ_succ, hside, Surface.IdealTriangulation.torusSide]
  norm_num

end FurtherNotions.WeilPetersson
