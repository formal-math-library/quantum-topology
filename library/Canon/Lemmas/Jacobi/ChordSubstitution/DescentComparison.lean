/-
The comparison modulo the one-term relation.
-/
import Canon.Jacobi.KnotCorrectedSeries
import Canon.Lemmas.Jacobi.ChordSubstitution.Clauses
import Canon.Lemmas.Jacobi.ChordSubstitution.Descent

/-!
# The comparison modulo the one-term relation from the comparison before it

The two clauses of Poirier's comparison that live on the series modulo the one-term relation
follow from the comparison on series of closed diagrams: the substitution is descended by
`Jacobi.oneTermDescent`, and a series whose symmetrization is an anomaly that vanishes modulo
the relation in the degrees at least two has no terms there.

## Main result

* `Jacobi.oneTerm_comparison_of_comparison`
-/

open scoped Manifold

open StatementNotions

noncomputable section

namespace Jacobi

/-- **The descent has the values of the endomorphism on the deframed series of chord diagrams.** -/
theorem oneTermDescent_deframed
    (Φ : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.circle) →ₗ[ℂ]
      GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.circle))
    (y : ChordDiagram.Completed ℂ 1) (x : ChordDiagram.Space.Completed ℂ 1)
    (hx : ∀ d, (x d : ChordDiagram.Space ℂ 1) = ChordDiagram.unframedSection ℂ 1 (y d)) :
    oneTermDescent ℂ Φ (fun n => oneTermPart ℂ n (ofCompletedChordSpace ℂ x)) =
      fun n => oneTermPart ℂ n (Φ (ofCompletedChordSpace ℂ x)) := by
  refine oneTermDescent_oneTermParts fun d => ?_
  have h : GradedCompletion.component
      (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.circle) d (ofCompletedChordSpace ℂ x) =
      ofChordSpace ℂ (x d : ChordDiagram.Space ℂ 1) :=
    PowerSeries.coeff_mk (R := ClosedSpace ℂ) d fun e =>
      ofChordSpace ℂ (x e : ChordDiagram.Space ℂ 1)
  rw [h, hx d, removeChord_ofChordSpace_unframedSection]

open Classical in
/-- **The comparison descends to the series modulo the one-term relation.** -/
theorem oneTerm_comparison_of_comparison
    (hcore :
      (∃ β : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk),
        IsTwoLegged ℂ β ∧ completedSymmetrization ℂ β = bottTaubesAnomaly ℂ ∧
        ∀ Φ, IsPerChordSubstitution ℂ β Φ →
          ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
            K.IsotopicB K' → K'.IsMorse → anomalyCorrectedSeries ℂ K =
              Φ (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0)))) :
    (∃ ψ : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk) →
        (((n : ℕ) → ClosedSpace.FIQuotient ℂ n) →ₗ[ℂ] ((n : ℕ) → ClosedSpace.FIQuotient ℂ n)),
      (∀ (β : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk))
        (hβ : IsTwoLegged ℂ β),
        Function.Bijective (ψ β) ∧
        (∀ N x, (∀ d < N, x d = 0) → (∀ d < N, ψ β x d = 0) ∧ ψ β x N = x N) ∧
        ((∀ i, 2 ≤ i → GradedCompletion.component
            (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk) i β = 0) →
          ψ β = LinearMap.id) ∧
        ∀ Φ, IsPerChordSubstitution ℂ (openStrut ℂ + (higherPart ℂ β hβ).1) Φ →
          ∀ (y : ChordDiagram.Completed ℂ 1) (x : ChordDiagram.Space.Completed ℂ 1),
            (∀ d, (x d : ChordDiagram.Space ℂ 1) = ChordDiagram.unframedSection ℂ 1 (y d)) →
              ψ β (fun n => oneTermPart ℂ n (ofCompletedChordSpace ℂ x)) =
                fun n => oneTermPart ℂ n (Φ (ofCompletedChordSpace ℂ x))) ∧
      ∃ β, IsTwoLegged ℂ β ∧ completedSymmetrization ℂ β = bottTaubesAnomaly ℂ ∧
        ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          K.IsotopicB K' → K'.IsMorse →
            (fun n => oneTermPart ℂ n (anomalyCorrectedSeries ℂ K)) =
              ψ β fun n => oneTermPart ℂ n
                (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0))) ∧
    ((∀ i, 2 ≤ i → oneTermPart ℂ i (bottTaubesAnomaly ℂ) = 0) →
      ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' → K'.IsMorse → ∀ n, oneTermPart ℂ n (anomalyCorrectedSeries ℂ K) =
          oneTermPart ℂ n (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0))) := by
  choose F hF hgr hid using fun (β) (hβ : IsTwoLegged ℂ β) =>
    exists_substitution_openStrut_add (higherPart ℂ β hβ)
  set ψ := fun β : GradedCompletion
      (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk) =>
    if h : IsTwoLegged ℂ β then oneTermDescent ℂ (F β h) else LinearMap.id with hψdef
  have hψ : ∀ β (hβ : IsTwoLegged ℂ β), ψ β = oneTermDescent ℂ (F β hβ) := fun β hβ => dif_pos hβ
  obtain ⟨β₀, hβ₀, hsym, hval⟩ := hcore
  have hF₀ := hF β₀ hβ₀
  rw [openStrut_add_higherPart hβ₀ (component_one_eq_strut hsym)] at hF₀
  refine ⟨⟨ψ, fun β hβ => ?_, β₀, hβ₀, hsym, fun K K' hK hK' => ?_⟩,
    fun hvan K K' hK hK' n => ?_⟩
  · rw [hψ β hβ]
    refine ⟨oneTermDescent_bijective (hgr β hβ), oneTermDescent_graded (hgr β hβ), fun hz => ?_,
      fun Φ hΦ y x hx => ?_⟩
    · rw [hid β hβ (higherPart_eq_zero hβ hz), oneTermDescent_id]
    · rw [(hF β hβ).unique hΦ]
      exact oneTermDescent_deframed _ y x hx
  · rw [hψ β₀ hβ₀, oneTermDescent_kontsevich _ K' hK', hval _ hF₀ K K' hK hK']
  · have hz : ∀ i, 2 ≤ i → GradedCompletion.component
        (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk) i β₀ = 0 := fun i hi =>
      component_eq_zero_of_oneTermPart_completedSymmetrization ℂ hβ₀ hi (hsym ▸ hvan i hi)
    rw [hval _ hF₀ K K' hK hK', hid β₀ hβ₀ (higherPart_eq_zero hβ₀ hz), LinearMap.id_apply]

end Jacobi

end
