/-
The sign of two families of curves on a Heegaard surface when the handlebodies change places.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.Diagram
import Canon.Lemmas.Hennings.SignOrder.Positive
import Canon.Lemmas.Hennings.SignOrder.PairSign

/-!
# The sign and the exchange of the two handlebodies

When the two handlebodies of a Heegaard splitting change places, the lower circles become the upper
ones, and the Heegaard surface gets the opposite orientation. The order of the circles stays
positive or stays not positive.

## Main results

* `AdditionalLemmas.SignOrder.pairSign_swap`: the sign for the exchanged splitting.
-/

open Kuperberg Set HeegaardFloer AdditionalLemmas.Hennings
open scoped Manifold ContDiff Matrix

namespace AdditionalLemmas.SignOrder

/-- The sign of the transposed matrix, whose kernels are matched the other way round. -/
theorem hasKernelSign_transpose_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    {N N' : Set ((ι → ℝ) × (ι → ℝ))} {η : ℝ} (hN : ∀ u v, (u, v) ∈ N' ↔ (v, u) ∈ N) :
    HasKernelSign Aᵀ N' η ↔ HasKernelSign A N η := by
  have key : ∀ {A : Matrix ι ι ℝ} {N N' : Set ((ι → ℝ) × (ι → ℝ))},
      (∀ u v, (u, v) ∈ N' ↔ (v, u) ∈ N) → HasKernelSign A N η → HasKernelSign Aᵀ N' η := by
    rintro A N N' hN ⟨K, U, V, hUV, hK, hd⟩
    refine ⟨K, V, U, by rwa [mul_comm V.det], fun i hi => (hN _ _).2 (hK i hi), ?_⟩
    have h1 : V * Aᵀ * Uᵀ = (U * A * Vᵀ)ᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1]
    exact hd.trans_eq (Matrix.det_transpose _).symm
  refine ⟨fun h => ?_, key hN⟩
  have h1 := key (fun u v => (hN v u).symm) h
  rwa [Matrix.transpose_transpose] at h1

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {g c : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M} {lower upper : Fin g → List (Fin c)} {ε : Fin c → ℤˣ}

/-- A code of the exchanged diagram. -/
theorem HasSmoothCode.exchange (h : HasSmoothCode o H₁ H₂ α β lower upper ε) :
    HasSmoothCode o H₂ H₁ β α upper lower ε := by
  obtain ⟨⟨S, _, _, _, ι, hι⟩, a, b, ha, hb, hαa, hβb, hc⟩ := h
  rw [inter_comm] at hαa hβb
  exact ⟨⟨_, _, _, inferInstance, _, Conjugation.isSurfaceComplexStructure_toConj hι⟩, b, a, hb, ha,
    hβb, hαa, hc.symm⟩

/-- The order of the circles stays positive when the two handlebodies change places. -/
theorem isPositivePair_exchange_iff :
    IsPositivePair o H₂ H₁ β α ↔ IsPositivePair o H₁ H₂ α β := by
  have key : ∀ {H₁ H₂ : Set M} {α β : Fin g → Circle → M}, IsPositivePair o H₁ H₂ α β →
      IsPositivePair o H₂ H₁ β α := by
    rintro H₁ H₂ α β ⟨c, lower, upper, ε, h, hs⟩
    refine ⟨c, upper, lower, ε, h.exchange, ?_⟩
    have h1 : intersectionMatrix upper lower ε = (intersectionMatrix lower upper ε)ᵀ := by
      ext i j
      simp [intersectionMatrix, and_comm]
    rw [h1, inter_comm]
    refine (hasKernelSign_transpose_iff fun u v => ?_).2 hs
    exact ⟨fun h f a b hf ha hb => (h f b a hf hb ha).symm,
      fun h f a b hf ha hb => (h f b a hf hb ha).symm⟩
  exact ⟨key, key⟩

/-- **The sign when the two handlebodies change places.** -/
theorem pairSign_swap (o : Manifold.Orientation (𝓡 3) M) (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M) : pairSign o H₂ H₁ β α = pairSign o H₁ H₂ α β :=
  pairSign_eq_of_iff isPositivePair_exchange_iff

end AdditionalLemmas.SignOrder
