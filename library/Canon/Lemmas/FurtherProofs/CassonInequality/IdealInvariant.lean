import Canon.Lemmas.FurtherProofs.CassonInequality.Profile
import Canon.Lemmas.FurtherProofs.CassonInequality.QuadraticPolynomial
import Canon.Lemmas.FurtherProofs.PrintedClaims.AndersenKashaev

/-!
# Partition functions of the form of Andersen and Kashaev

## Main results

* `FurtherProofs.CassonInequality.exists_profile_of_isIdealInvariant`: the first clause of the
  conjecture of Andersen and Kashaev makes the partition functions of every ideal triangulation
  Laplace transforms of the same functions.
-/

noncomputable section

open Complex MeasureTheory QuantumTeichmuller
open scoped Manifold Real

namespace FurtherProofs.CassonInequality

variable {X : OrderedTriangulation}

/-- The formula for the partition functions of Andersen and Kashaev in terms of `ℏ` and a polynomial
of degree at most two gives a profile. -/
theorem exists_profile {f : ℂ → ℝ → ℂ} {l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ}
    {p : MvPolynomial (X.Tet × Fin 3) ℝ} (hp : p.totalDegree ≤ 2)
    (h : ∀ b : ℂ, 0 < b.re → (b + b⁻¹).im = 0 → let ħ : ℝ := ((b + b⁻¹).re ^ 2)⁻¹
      ∀ α : X.Shape, α.IsFullyBalanced →
        Integrable (fun x : ℝ => f b x * Real.exp (-(x * l α.angle) / √ħ)) ∧
        α.HasPartitionValue b (exp (I * (MvPolynomial.eval (fun s => α.angle s.1 s.2) p : ℝ) / ħ) *
          ∫ x : ℝ, f b x * Real.exp (-(x * l α.angle) / √ħ))) :
    ∃ P : Profile X, P.wave = f ∧ P.form = l := by
  obtain ⟨B, L, c, hB, he⟩ := exists_bilin_eval_eq hp
  let u : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] X.Tet × Fin 3 → ℝ :=
    { toFun v s := v s.1 s.2
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine ⟨⟨f, l, B.compl₁₂ u u, L ∘ₗ u, c, fun v w => hB _ _, fun b Q hQ hb α hα => ?_⟩, rfl, rfl⟩
  obtain ⟨h1, h2⟩ := h b (_root_.AndersenKashaev.parameter_cases hQ hb).1 (by simp [hb]) α hα
  have hx : ∀ x : ℝ, ((Real.exp (-(x * l α.angle) / √((Q ^ 2)⁻¹)) : ℝ) : ℂ) =
      exp (-(x * (l α.angle : ℝ) * Q)) := fun x => by
    rw [Real.sqrt_inv, Real.sqrt_sq hQ.le, div_inv_eq_mul]
    push_cast
    ring_nf
  simp only [hb, ofReal_re, hx] at h1 h2
  refine ⟨h1, ?_⟩
  unfold laplace
  convert h2 using 3
  have e : MvPolynomial.eval (fun s => α.angle s.1 s.2) p =
      (B.compl₁₂ u u) α.angle α.angle + (L ∘ₗ u) α.angle + c := he (u α.angle)
  rw [e]
  push_cast
  rw [div_inv_eq_mul]
  ring

variable {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {J : ℝ → ℝ → ℂ}

/-- The first clause of the conjecture of Andersen and Kashaev gives every ideal triangulation of
the complement a profile with the same functions. -/
theorem exists_profile_of_isIdealInvariant (h : AndersenKashaev.IsIdealInvariant o K J)
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {T : TuraevViro.GluedTetrahedra ↥S}
    {φ : X.Tet ≃ T.Tet} (hS : K.IsCompactComplement S) (hT : T.IsIdeal)
    (hX : X.IsTriangulationOf o T φ) :
    ∃ P : Profile X, P.wave = fun b => J (AndersenKashaev.planckConstant b) := by
  obtain ⟨l, p, -, hp, hZ⟩ := h X S T φ hS hT hX
  obtain ⟨P, hP, -⟩ := exists_profile (f := fun b => J (AndersenKashaev.planckConstant b)) (l := l)
    hp hZ
  exact ⟨P, hP⟩

end FurtherProofs.CassonInequality

end
