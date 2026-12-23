/-
Cut-offs with small derivatives on manifolds of linear volume growth.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Exhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Coclosed

/-!
# Cut-offs with small derivatives

On a manifold with an invariant exhaustion whose sublevels have a volume which grows linearly, for
example one with cylindrical ends, there are invariant cut-offs with compact support whose
derivatives tend to zero in `L²`: their derivatives are at most `C / n` on a set of volume `C n`.

## Main result

* `FurtherProofs.PropertyP.IsExhaustion.exists_isSlowCutoff`: the cut-offs.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {G : Type*} [Group G] [MulAction G M]

/-- **Cut-offs with small derivatives** exist on manifolds of linear volume growth. -/
theorem IsExhaustion.exists_isSlowCutoff (h : IsExhaustion e τ)
    (hτ : ∀ (g : G) (x : M), τ (g • x) = τ x) {C : ℝ≥0}
    (hC : ∀ R : ℝ≥0, 1 ≤ R → frameVolume e {x | τ x ≤ R} ≤ C * R) :
    ∃ χ : ℕ → M → ℝ, IsSlowCutoff e G χ := by
  obtain ⟨ψ, K, hK, hψ, -, hc, hb, h0, h1⟩ := h.exists_cutoffs
  refine ⟨fun n x => ψ n (τ x), fun n => (hψ n).contMDiff.comp h.contMDiff, fun n =>
    h.hasCompactSupport_comp (h0 n), fun n g x => by simp only [hτ], fun n x => (hb n x).1,
    fun x => ?_, fun i => ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (τ x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (h1 n _ (by
      have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      linarith)).symm
  · have hle : ∀ n : ℕ, eLpNorm (frameDeriv e i fun x => ψ n (τ x)) 2 (frameVolume e) ≤
        ENNReal.ofReal (√(2 * C) * K * (√(n + 1))⁻¹) := fun n => by
      set R : ℝ≥0 := 2 * (n + 1) with hR
      have hR1 : 1 ≤ R := by
        rw [hR]
        exact one_le_two.trans (le_mul_of_one_le_right' (le_add_of_nonneg_left zero_le))
      have hRr : (R : ℝ) = 2 * (n + 1) := by simp [hR]
      have hS : IsClosed {x | τ x ≤ R} := isClosed_le h.contMDiff.continuous continuous_const
      have hts : tsupport (fun x => ψ n (τ x)) ⊆ {x | τ x ≤ R} :=
        closure_minimal (fun y (hy : ψ n (τ y) ≠ 0) =>
          not_lt.1 fun h2 => hy (h0 n _ (hRr.symm.trans_le h2.le))) hS
      have hsupp : Function.support (frameDeriv e i fun x => ψ n (τ x)) ⊆ {x | τ x ≤ R} :=
        fun x hx => by_contra fun hx' =>
          hx (frameDeriv_eq_zero_of_notMem_tsupport e i fun h2 => hx' (hts h2))
      rw [← eLpNorm_restrict_eq_of_support_subset hsupp]
      refine (eLpNorm_le_of_ae_bound (ae_of_all _ fun x => (hb n x).2 i)).trans ?_
      rw [Measure.restrict_apply_univ]
      refine (mul_le_mul' (ENNReal.rpow_le_rpow (hC R hR1) (by simp)) le_rfl).trans (le_of_eq ?_)
      have hn : (0 : ℝ) < n + 1 := by positivity
      rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg
        (NNReal.coe_nonneg _) (by simp), ← ENNReal.ofReal_mul (by positivity), NNReal.coe_mul, hRr,
        ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow,
        show (C : ℝ) * (2 * (n + 1)) = 2 * C * (n + 1) by ring, Real.sqrt_mul (by positivity)]
      congr 1
      have h2 := Real.mul_self_sqrt hn.le
      field_simp
      rw [sq, h2]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hle
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h2 : Tendsto (fun n : ℕ => (√((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa using h2.const_mul (√(2 * C) * K)

end FurtherProofs.PropertyP
