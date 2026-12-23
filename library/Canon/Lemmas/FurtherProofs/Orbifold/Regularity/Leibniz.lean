/-
Derivatives of all orders of products of sections over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Leibniz
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.OrderSize

/-!
# Derivatives of products over an orbifold

## Main result

* `FurtherProofs.Orbifold.IsParallelPairing.exists_orderSize_le`.
-/

open scoped ENNReal NNReal

noncomputable section

universe u

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- **Derivatives of products.**  When the derivatives of the order `i` of the factors grow at most
like `R ^ i`, so do those of the product. -/
theorem IsParallelPairing.exists_orderSize_le {V V' V'' : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
    [FiniteDimensional ℝ V''] {F : MetricBundle T V} {F' : MetricBundle T V'}
    {F'' : MetricBundle T V''} {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} (hB : IsParallelPairing F F' F'' B)
    (m : ℕ) : ∃ C : ℝ≥0, ∀ f g, F.IsSmooth f → F'.IsSmooth g → ∀ (x : X) (R P Q : ℝ≥0∞), 1 ≤ R →
      (∀ i ≤ m, F.orderSize i f x ≤ P * R ^ i) → (∀ i ≤ m, F'.orderSize i g x ≤ Q * R ^ i) →
        F''.orderSize m (fun y => B (f y) (g y)) x ≤ C * P * Q * R ^ m := by
  obtain ⟨C, hC⟩ := InstantonKnot.IsParallelPairing.exists_orderSize_le hB m
  refine ⟨C, fun f g hf hg x R P Q hR hP hQ => ?_⟩
  simp only [hf.orderSize_eq, hg.orderSize_eq] at hP hQ
  rw [(hB.isSmooth hf hg).orderSize_eq]
  exact hC _ _ hf hg _ R P Q hR hP hQ

end FurtherProofs.Orbifold
