/-
The linking number with the vertical axis as the total winding of a projection about the origin.
-/
import Canon.Diagram.Projection
import Canon.Knot.RotationSymmetry
import Canon.Lemmas.Analysis.WindingIntegral
import Canon.Lemmas.Diagram.Raw.Marking

/-!
# Linking number with the axis and winding

* `Diagram.PlaneDiagram.IsProjectionOf.exists_winding`: the linking number of a link with the
  vertical axis is the sum of the winding integrals, over `2πi`, of its projection about the origin.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PlaneDiagram

/-- **The linking number with the axis is the winding of the projection.** -/
theorem IsProjectionOf.exists_winding {n : ℕ} {D : PlaneDiagram n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L)
    (h0 : ∀ i t, D i t ≠ 0) :
    ∃ w : Fin n → ℤ, (∀ i, ∫ t in (0 : ℝ)..2 * Real.pi,
        planeToComplex (deriv (D i) t) / planeToComplex (D i t) =
          w i * (2 * Real.pi * Complex.I)) ∧
      L.axisLinkingNumber = ∑ i, w i := by
  have hd : ∀ i t, HasDerivAt (D i) (deriv (D i) t) t := fun i t =>
    ((D.contDiff i).differentiable (by simp) t).hasDerivAt
  have hne : ∀ i t, planeToComplex (D i t) ≠ 0 := fun i t e =>
    h0 i t (planeToComplex_injective (e.trans (map_zero _).symm))
  choose w hw using fun i => WindingIntegral.exists_int_integral_div_eq
    (z := fun t => planeToComplex (D i t)) (z' := fun t => planeToComplex (deriv (D i) t))
    (T := 2 * Real.pi) (fun t => planeToComplex.hasFDerivAt.comp_hasDerivAt t (hd i t))
    (planeToComplex.continuous.comp ((D.contDiff i).continuous_deriv (by simp))) (hne i)
    (congrArg planeToComplex (by simpa using D.periodic i 0))
  refine ⟨w, hw, ?_⟩
  have hax : ∀ i t, ¬ Knot.IsOnAxis (L i t) := fun i t ⟨e₀, e₁⟩ => h0 i t <| by
    rw [hD.1]
    ext a
    fin_cases a <;> simp [vertProj, e₀, e₁]
  have hDt : ∀ i t (a : Fin 2), deriv (D i) t a = deriv (L i) t a.castSucc := fun i t a => by
    have h1 : HasDerivAt (fun t => D i t a) (deriv (D i) t a) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp_hasDerivAt t (hd i t)
    have h2 : HasDerivAt (fun t => L i t a.castSucc) (deriv (L i) t a.castSucc) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (a.castSucc)).hasFDerivAt.comp_hasDerivAt t
        ((L.contDiff i).differentiable (by simp) t).hasDerivAt
    refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
    show D i t a = L i t a.castSucc
    rw [hD.1]
    fin_cases a <;> simp [vertProj]
  rw [Knot.Link.axisLinkingNumber, if_pos hax]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hint : IntervalIntegrable (fun t => planeToComplex (deriv (D i) t) / planeToComplex (D i t))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((planeToComplex.continuous.comp ((D.contDiff i).continuous_deriv (by simp))).div
      (planeToComplex.continuous.comp (D.contDiff i).continuous) (hne i)).intervalIntegrable _ _
  have e := Complex.imCLM.intervalIntegral_comp_comm hint
  rw [hw i] at e
  rw [show (∫ t in (0 : ℝ)..2 * Real.pi,
      (L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0) / (L i t 0 ^ 2 + L i t 1 ^ 2)) =
      ∫ t in (0 : ℝ)..2 * Real.pi,
        Complex.imCLM (planeToComplex (deriv (D i) t) / planeToComplex (D i t)) from
    intervalIntegral.integral_congr fun t _ => by
      simp only [Complex.imCLM_apply, Complex.div_im, Complex.normSq_apply, planeToComplex_re,
        planeToComplex_im, hD.1 i t, hDt, vertProj]
      simp only [Fin.castSucc_zero, Fin.castSucc_one, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring, e]
  rw [show Complex.imCLM ((w i : ℂ) * (2 * Real.pi * Complex.I)) / (2 * Real.pi) = (w i : ℝ) by
    simp [Real.pi_ne_zero], round_intCast]

end PlaneDiagram

end Diagram
