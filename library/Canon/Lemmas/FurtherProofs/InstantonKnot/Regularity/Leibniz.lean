/-
Covariant derivatives of all orders of products.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.BoundedSection

/-!
# Covariant derivatives of products

The covariant derivatives of all orders of a product of two sections, such as a wedge product, are
bounded by those of the factors.

## Main result

* `FurtherProofs.InstantonKnot.IsParallelPairing.exists_orderSize_le`
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold

noncomputable section

universe u

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

private theorem enorm_apply_le {V V' V'' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
    (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') {v : V} {w : V'} {P Q : ℝ≥0∞} (hv : ‖v‖ₑ ≤ P) (hw : ‖w‖ₑ ≤ Q) :
    ‖B v w‖ₑ ≤ ‖B.toContinuousBilinearMap‖₊ * P * Q := by
  have h : ‖B v w‖ₑ ≤ ‖B.toContinuousBilinearMap‖₊ * ‖v‖ₑ * ‖w‖ₑ := by
    simp only [enorm_eq_nnnorm]
    exact_mod_cast B.toContinuousBilinearMap.le_opNorm₂ v w
  exact h.trans (mul_le_mul' (mul_le_mul' le_rfl hv) hw)

/-- **Derivatives of products.**  When the derivatives of the order `i` of the factors grow at most
like `R ^ i`, so do those of the product. -/
theorem IsParallelPairing.exists_orderSize_le {V V' V'' : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
    [FiniteDimensional ℝ V''] {F : MetricBundle T V} {F' : MetricBundle T V'}
    {F'' : MetricBundle T V''} {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} (hB : IsParallelPairing F F' F'' B)
    (m : ℕ) : ∃ C : ℝ≥0, ∀ f g, F.IsSmooth f → F'.IsSmooth g → ∀ (x : M) (R P Q : ℝ≥0∞), 1 ≤ R →
      (∀ i ≤ m, F.orderSize i f x ≤ P * R ^ i) → (∀ i ≤ m, F'.orderSize i g x ≤ Q * R ^ i) →
        F''.orderSize m (fun y => B (f y) (g y)) x ≤ C * P * Q * R ^ m := by
  induction m generalizing V V' V'' with
  | zero =>
    refine ⟨‖B.toContinuousBilinearMap‖₊, fun f g _ _ x R P Q _ hf hg => ?_⟩
    rw [pow_zero, mul_one]
    exact enorm_apply_le B (by simpa [MetricBundle.orderSize_zero] using hf 0 le_rfl)
      (by simpa [MetricBundle.orderSize_zero] using hg 0 le_rfl)
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih hB.forms
    obtain ⟨D, hD⟩ := ih hB.flip.forms
    refine ⟨‖B.toContinuousBilinearMap‖₊ + C + D, fun f g hf hg x R P Q hR hP hQ => ?_⟩
    have h1 : F''.gradient (fun y => B (f y) (g y)) = fun y =>
        mapForm n (B (f y)) (F'.gradient g y) + mapForm n (B.flip (g y)) (F.gradient f y) :=
      funext fun y => hB.gradient (hf.isDiffAt y) (hg.isDiffAt y)
    have h2 := MetricBundle.isSmooth_gradient hf
    have h3 := MetricBundle.isSmooth_gradient hg
    have hf' (i : ℕ) (hi : i ≤ m) : F.forms.orderSize i (F.gradient f) x ≤ P * R * R ^ i := by
      rw [mul_assoc, ← pow_succ']
      exact le_add_self.trans (hP (i + 1) (Nat.succ_le_succ hi))
    have hg' (i : ℕ) (hi : i ≤ m) : F'.forms.orderSize i (F'.gradient g) x ≤ Q * R * R ^ i := by
      rw [mul_assoc, ← pow_succ']
      exact le_add_self.trans (hQ (i + 1) (Nat.succ_le_succ hi))
    have h4 := enorm_apply_le B (v := f x) (w := g x) (P := P) (Q := Q)
      (by simpa [MetricBundle.orderSize_zero] using hP 0 (Nat.zero_le _))
      (by simpa [MetricBundle.orderSize_zero] using hQ 0 (Nat.zero_le _))
    have h5 : (1 : ℝ≥0∞) ≤ R ^ (m + 1) := one_le_pow₀ hR
    rw [MetricBundle.orderSize_succ, h1]
    refine (add_le_add (h4.trans (le_mul_of_one_le_right' h5)) ((MetricBundle.orderSize_add_le m
      (hB.forms.isSmooth hf h3) (hB.flip.forms.isSmooth hg h2) x).trans (add_le_add
        (hC f _ hf h3 x R P (Q * R) hR (fun i hi => hP i (hi.trans m.le_succ)) hg')
        (hD g _ hg h2 x R Q (P * R) hR (fun i hi => hQ i (hi.trans m.le_succ)) hf')))).trans_eq ?_
    push_cast
    ring

end FurtherProofs.InstantonKnot
