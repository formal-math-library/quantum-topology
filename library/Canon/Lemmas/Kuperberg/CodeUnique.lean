/-
All codes of one Heegaard diagram have the same value under Kuperberg's rule.
-/
import Canon.Lemmas.Kuperberg.Relabel
import Canon.Lemmas.Manifold3.CodeUnique

/-!
# The value of a Heegaard diagram does not depend on its code

A code of a Heegaard diagram in an oriented manifold names the crossings and hides, for every
crossing, two angles and a straightening map. Two codes of one diagram differ by a bijection of
the names (`Manifold3.IsHeegaardCode.exists_equiv`), and Kuperberg's rule does not see the names
(`Kuperberg.codeValue_map_equiv`). So all codes of a diagram have the same value.

## Main results

* `Kuperberg.codeValue_eq_of_isHeegaardCode`: two codes of one Heegaard diagram have the same
  value.
-/

open scoped Manifold ContDiff

namespace Kuperberg

open IsValue (codeValue)

variable {k A : Type*} [CommSemiring k] [Semiring A] [HopfAlgebra k A]
  {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [T2Space M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Two codes of one Heegaard diagram of an oriented manifold modelled on a normed space have
the same value under Kuperberg's rule, for every basis, every element on the lower circles and
every linear form on the upper circles. -/
theorem codeValue_eq_of_isHeegaardCode {o : Manifold.Orientation 𝓘(ℝ, E) M} {g : ℕ}
    {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {lower upper : Fin g → List X} {ε : X → ℤˣ}
    {lower' upper' : Fin g → List Y} {ε' : Y → ℤˣ}
    (h : Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε)
    (h' : Manifold3.IsHeegaardCode o H₁ H₂ α β lower' upper' ε') {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k A) (Λ : A) (μ : A →ₗ[k] k) :
    codeValue b Λ μ (List.ofFn lower') (List.ofFn upper') ε' =
      codeValue b Λ μ (List.ofFn lower) (List.ofFn upper) ε := by
  obtain ⟨e, hl, hu, hε⟩ := h.exists_equiv h'
  have h1 : List.ofFn lower' = (List.ofFn lower).map (List.map e) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext hl)
  have h2 : List.ofFn upper' = (List.ofFn upper).map (List.map e) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext hu)
  rw [h1, h2, codeValue_map_equiv]
  exact congrArg _ (funext hε)

end Kuperberg
