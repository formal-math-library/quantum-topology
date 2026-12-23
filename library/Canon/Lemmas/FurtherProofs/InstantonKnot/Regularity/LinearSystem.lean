/-
Combinations of the solutions of a linear system of differential equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Difference
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Series
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.StripSize

/-!
# Linear systems of differential equations with smooth coefficients

Let the covariant derivatives of some bounded sections be their combinations, where the coefficients
are smooth one-forms.  Then all covariant derivatives of the sections, and of combinations of them
with smooth coefficients, are bounded on compact sets.  The sections need not be defined everywhere.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_orderSize_sum_le`: the bounds.
-/

open Set Manifold Filter Topology
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] [FiniteDimensional ℝ V'']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''}
  {ι : Type*} [Fintype ι] {O K : Set M} {s : ι → M → V} {c : ι → ι → M → PiLp 2 fun _ : Fin n => ℝ}

omit [FiniteDimensional ℝ V''] in
/-- Combinations of bounded sections with smooth coefficients are bounded. -/
private theorem exists_enorm_sum_le (hK : IsCompact K) (h1 : ∀ i, ∀ x ∈ O, ‖s i x‖ ≤ 1)
    (B : V' →ₗ[ℝ] V →ₗ[ℝ] V'') {f : ι → M → V'} (hf : ∀ i, F'.IsSmooth (f i)) :
    ∃ C : ℝ≥0, ∀ x ∈ K, x ∈ O → ‖∑ i, B (f i x) (s i x)‖ₑ ≤ C := by
  choose C hC using fun i => (hf i).exists_orderSize_le_of_isCompact hK 0
  refine ⟨∑ i, ‖B.toContinuousBilinearMap‖₊ * C i, fun x hxK hxO => ?_⟩
  push_cast
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← ENNReal.coe_mul]
  refine enorm_le_coe.2
    (((B.toContinuousBilinearMap (f i x)).le_opNorm_of_le (h1 i x hxO)).trans ?_)
  rw [mul_one]
  exact B.toContinuousBilinearMap.le_opNorm_of_le (enorm_le_coe.1 (hC i x hxK))

/-- **Combinations of the solutions** of a linear system of differential equations with smooth
coefficients have bounded covariant derivatives of all orders. -/
theorem exists_orderSize_sum_le (hO : IsOpen O) (hK : IsCompact K)
    (h1 : ∀ i, ∀ x ∈ O, ‖s i x‖ ≤ 1) (hd : ∀ i, ∀ x ∈ O, F.IsDiffAt (s i) x)
    (hc : ∀ i j, (trivial T ℝ).forms.IsSmooth (c i j))
    (hs : ∀ i μ, ∀ x ∈ O, F.deriv μ (s i) x = ∑ j, c i j x μ • s j x)
    {B : V' →ₗ[ℝ] V →ₗ[ℝ] V''} (hB : IsParallelPairing F' F F'' B) {f : ι → M → V'}
    (hf : ∀ i, F'.IsSmooth (f i)) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ x ∈ K, x ∈ O → F''.orderSize m (fun y => ∑ i, B (f i y) (s i y)) x ≤ C := by
  induction m generalizing V' V'' with
  | zero => exact exists_enorm_sum_le hK h1 B hf
  | succ m ih =>
    obtain ⟨C, hC⟩ := exists_enorm_sum_le hK h1 B hf
    set g : ι → M → PiLp 2 fun _ : Fin n => V' := fun k x =>
      F'.gradient (f k) x + ∑ j, WithLp.toLp 2 fun μ => c j k x μ • f j x
    have hg (k : ι) : F'.forms.IsSmooth (g k) := (isSmooth_gradient (hf k)).add
      (isSmooth_sum _ fun j => F'.isParallelPairing_smul.flip.forms.flip.isSmooth (hc j k) (hf j))
    obtain ⟨D, hD⟩ := ih hB.flip.forms.flip hg
    refine ⟨C + D, fun x hxK hxO => ?_⟩
    have h2 : F''.gradient (fun y => ∑ i, B (f i y) (s i y)) =ᶠ[𝓝 x]
        fun y => ∑ i, (mapForm n ∘ₗ B.flip).flip (g i y) (s i y) := by
      filter_upwards [hO.mem_nhds hxO] with y hy
      refine PiLp.ext fun μ => ?_
      have h3 (i : ι) : F''.deriv μ (fun y => B (f i y) (s i y)) y =
          B (F'.deriv μ (f i) y) (s i y) + ∑ j, c i j y μ • B (f i y) (s j y) := by
        rw [hB.deriv ((hf i).isDiffAt y) (hd i y hy), hs i μ y hy, map_sum]
        simp only [map_smul]
      rw [gradient_apply,
        (deriv_finsetSum _ fun i _ => hB.isDiffAt ((hf i).isDiffAt y) (hd i y hy)).2]
      have h4 (i : ι) : (mapForm n ∘ₗ B.flip).flip (g i y) (s i y) μ =
          B (F'.deriv μ (f i) y) (s i y) + ∑ j, c j i y μ • B (f j y) (s i y) := by
        change B ((F'.gradient (f i) y + ∑ j, WithLp.toLp 2 fun μ => c j i y μ • f j y) μ)
          (s i y) = _
        simp only [PiLp.add_apply, gradient_apply, WithLp.ofLp_sum, Finset.sum_apply, map_add,
          LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, h3, h4, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
    rw [orderSize_succ, orderSize_congr_of_eventuallyEq m h2]
    push_cast
    exact add_le_add (hC x hxK hxO) (hD x hxK hxO)

end FurtherProofs.InstantonKnot.MetricBundle
