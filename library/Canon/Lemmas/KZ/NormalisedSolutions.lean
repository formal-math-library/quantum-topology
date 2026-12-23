import Canon.KZ.ReducedEquation
import Canon.Lemmas.KZAssociator.Solutions

/-!
# Existence and uniqueness of the normalised solutions of the reduced KZ equation

The two solutions `KZAssociator.kzG0` and `KZAssociator.kzG1` of the reduced
Knizhnik–Zamolodchikov equation, built as convergent series in the completed free algebra on the
two letters, are the solutions normalised at `0` and at `1` in the sense of `KZ.IsSolutionAtZero`
and `KZ.IsSolutionAtOne`, and every such solution agrees with them on the domain.

## Main results

* `KZ.exists_isSolutionAtZero`, `KZ.exists_isSolutionAtOne`: each of the two normalised solutions
  exists and is unique on the domain; the values of the second are invertible there.
-/

namespace KZ

open KZAssociator

/-- The series solution `kzG0` in the two letters is a solution normalised at `0`. -/
theorem isSolutionAtZero_kzG0 :
    IsSolutionAtZero (kzG0 (letter (0 : Fin 2)) (letter 1)) :=
  ⟨fun _ hz w => free_hasDerivAt_kzG0 (letter 0) (letter 1) hz w,
    free_asymptotics_kzG0 (letter 0) (letter 1)⟩

/-- The series solution `kzG1` in the two letters is a solution normalised at `1`. -/
theorem isSolutionAtOne_kzG1 :
    IsSolutionAtOne (kzG1 (letter (0 : Fin 2)) (letter 1)) :=
  ⟨fun _ hz w => free_hasDerivAt_kzG1 (letter 0) (letter 1) hz w,
    free_asymptotics_kzG1 (letter 0) (letter 1)⟩

/-- A solution normalised at `0` is the series solution `kzG0` on the domain. -/
theorem IsSolutionAtZero.eq_kzG0 {G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (h : IsSolutionAtZero G) {z : ℂ} (hz : z ∈ lens) :
    G z = kzG0 (letter (0 : Fin 2)) (letter 1) z :=
  free_eq_kzG0 (letter 0) (letter 1) h.1 h.2 z hz

/-- A solution normalised at `1` is the series solution `kzG1` on the domain. -/
theorem IsSolutionAtOne.eq_kzG1 {G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}
    (h : IsSolutionAtOne G) {z : ℂ} (hz : z ∈ lens) :
    G z = kzG1 (letter (0 : Fin 2)) (letter 1) z :=
  free_eq_kzG1 (letter 0) (letter 1) h.1 h.2 z hz

/-- The reduced Knizhnik–Zamolodchikov equation has a solution normalised at `0`, and every
solution normalised at `0` agrees with it on the domain. -/
theorem exists_isSolutionAtZero :
    ∃ G₀ : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)), IsSolutionAtZero G₀ ∧
      ∀ G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)), IsSolutionAtZero G →
        ∀ z ∈ lens, G z = G₀ z :=
  ⟨_, isSolutionAtZero_kzG0, fun _ h _ hz => h.eq_kzG0 hz⟩

/-- The reduced Knizhnik–Zamolodchikov equation has a solution normalised at `1`; its values on
the domain are invertible series, and every solution normalised at `1` agrees with it on the
domain. -/
theorem exists_isSolutionAtOne :
    ∃ G₁ : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)), IsSolutionAtOne G₁ ∧
      (∀ z ∈ lens, IsUnit (G₁ z)) ∧
      ∀ G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)), IsSolutionAtOne G →
        ∀ z ∈ lens, G z = G₁ z :=
  ⟨_, isSolutionAtOne_kzG1, fun z _ =>
    GradedCompletion.isUnit_of_component_zero_eq_one _ (component_zero_kzG1 _ _ z),
    fun _ h _ hz => h.eq_kzG1 hz⟩

end KZ
