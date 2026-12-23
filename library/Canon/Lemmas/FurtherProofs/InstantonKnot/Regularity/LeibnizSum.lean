/-
Covariant derivatives of products as sums of products.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Leibniz

/-!
# Covariant derivatives of products

The covariant derivatives of a product of two sections up to the order `m` are bounded by products
of derivatives of the factors whose orders add up to `m`.

## Main result

* `FurtherProofs.InstantonKnot.IsParallelPairing.exists_orderSize_le_sum`
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold

noncomputable section

universe u

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- A bound of a product at a point. -/
private theorem enorm_apply_le {V V' V'' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
    [NormedAddCommGroup V''] [NormedSpace ℝ V''] (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') (p : V) (q : V') :
    ‖B p q‖ₑ ≤ ‖B.toContinuousBilinearMap‖₊ * (‖p‖ₑ * ‖q‖ₑ) := by
  simp only [enorm_eq_nnnorm]
  rw [← mul_assoc]
  exact_mod_cast B.toContinuousBilinearMap.le_opNorm₂ p q

/-- **Derivatives of products** are bounded by products of derivatives of the factors. -/
theorem IsParallelPairing.exists_orderSize_le_sum {V V' V'' : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
    [FiniteDimensional ℝ V''] {F : MetricBundle T V} {F' : MetricBundle T V'}
    {F'' : MetricBundle T V''} {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} (hB : IsParallelPairing F F' F'' B)
    (m : ℕ) : ∃ C : ℝ≥0, ∀ f g, F.IsSmooth f → F'.IsSmooth g → ∀ x : M,
      F''.orderSize m (fun y => B (f y) (g y)) x ≤
        C * ∑ j ∈ Finset.range (m + 1), F.orderSize j f x * F'.orderSize (m - j) g x := by
  induction m generalizing V V' V'' with
  | zero =>
    refine ⟨‖B.toContinuousBilinearMap‖₊, fun f g _ _ x => ?_⟩
    simpa [MetricBundle.orderSize_zero] using enorm_apply_le B (f x) (g x)
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih hB.forms
    obtain ⟨D, hD⟩ := ih hB.flip.forms
    refine ⟨‖B.toContinuousBilinearMap‖₊ + (C + D), fun f g hf hg x => ?_⟩
    have h1 : F''.gradient (fun y => B (f y) (g y)) = fun y =>
        mapForm n (B (f y)) (F'.gradient g y) + mapForm n (B.flip (g y)) (F.gradient f y) :=
      funext fun y => hB.gradient (hf.isDiffAt y) (hg.isDiffAt y)
    have h2 := MetricBundle.isSmooth_gradient hf
    have h3 := MetricBundle.isSmooth_gradient hg
    set S := ∑ j ∈ Finset.range (m + 1 + 1), F.orderSize j f x * F'.orderSize (m + 1 - j) g x
    have h4 : F.orderSize 0 f x * F'.orderSize 0 g x ≤ S :=
      (mul_le_mul' le_rfl (MetricBundle.orderSize_le_orderSize (Nat.zero_le _))).trans
        (Finset.single_le_sum (f := fun j => F.orderSize j f x * F'.orderSize (m + 1 - j) g x)
          (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.succ_pos _)))
    have h5 : ∑ j ∈ Finset.range (m + 1), F.orderSize j f x *
        F'.forms.orderSize (m - j) (F'.gradient g) x ≤ S := by
      refine le_trans (Finset.sum_le_sum fun j hj => mul_le_mul' le_rfl ?_)
        (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.le_succ _)))
      rw [Nat.succ_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
      exact le_add_self
    have h6 : ∑ j ∈ Finset.range (m + 1), F'.orderSize j g x *
        F.forms.orderSize (m - j) (F.gradient f) x ≤ S := by
      have h7 : S = ∑ j ∈ Finset.range (m + 1 + 1), F'.orderSize j g x *
          F.orderSize (m + 1 - j) f x := by
        refine (Finset.sum_flip _).symm.trans (Finset.sum_congr rfl fun j hj => ?_)
        rw [Nat.sub_sub_self (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), mul_comm]
      rw [h7]
      refine le_trans (Finset.sum_le_sum fun j hj => mul_le_mul' le_rfl ?_)
        (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.le_succ _)))
      rw [Nat.succ_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
      exact le_add_self
    rw [MetricBundle.orderSize_succ, h1, ENNReal.coe_add, ENNReal.coe_add, add_mul, add_mul]
    exact add_le_add ((enorm_apply_le B (f x) (g x)).trans (mul_le_mul' le_rfl h4))
      ((MetricBundle.orderSize_add_le m (hB.forms.isSmooth hf h3) (hB.flip.forms.isSmooth hg h2)
        x).trans (add_le_add ((hC f _ hf h3 x).trans (mul_le_mul' le_rfl h5))
          ((hD g _ hg h2 x).trans (mul_le_mul' le_rfl h6))))

end FurtherProofs.InstantonKnot
