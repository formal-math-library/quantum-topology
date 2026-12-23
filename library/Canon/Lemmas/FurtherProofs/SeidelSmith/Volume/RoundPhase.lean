import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Pauli
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.BundleAt
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.LinearPhase
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.Parameters

/-!
# Squared phases of bundles of round spheres

Near a double locus the squared phases of the bundles of spheres that are round for a metric are
nearly those of the base, multiplied by a constant.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Matrix Module Polynomial SymplecticKhovanov
open FurtherProofs.SeidelSmith
open scoped ComplexOrder Matrix.Norms.Frobenius Topology

noncomputable section

namespace SeidelSmith

/-- **The squared phases of bundles of round spheres.** -/
theorem eventually_phase_linearChart {n : ℕ} (hn : 1 ≤ n) {c₀ : Fin (2 * n) → ℂ}
    (hc₀ : Function.Injective c₀) (h0 : ∀ k, c₀ k ≠ 0) (k₀ : Fin (2 * n)) (t₀ : ℂ) {Q₀ : Slice n}
    (hQ₀ : Q₀ ∈ fibre n c₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ((Fin (2 * n) → ℂ) × ℂ) × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) in
      𝓝 ((c₀, t₀), Q₀, 0), ∀ {A S h u}, Function.Injective x.1.1 → A ⊆ fibre n x.1.1 → x.2.1 ∈ A →
        h.PosDef → (h * x.2.2).IsHermitian → x.2.2.trace = 0 → x.2.2 ≠ 0 →
        IsBundleAt (linearChart (place x.1.1) (x.1.1 k₀) (rootWeight x.1.1 k₀) x.1.2) A S
          {m | (h * m).IsHermitian ∧ m.trace = 0 ∧ (x.2.2 * m).trace = 0} x.2 →
        HasSquaredPhase (fibreVolume n x.2.1) (tangent A x.2.1) u →
        ∀ {y}, y = linearChart (place x.1.1) (x.1.1 k₀) (rootWeight x.1.1 k₀) x.1.2 x.2 →
          ∃ τ : ℝ, |τ| ≤ ε ∧ HasSquaredPhase (fibreVolume (n + 1) y) (tangent S y)
            (productPhase n * u * Circle.exp (2 * Real.pi * τ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let Ψ : (Fin (2 * (k + 1)) → ℂ) × ℂ → Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ → Slice (k + 2) :=
    fun p => linearChart (place p.1) (p.1 k₀) (rootWeight p.1 k₀) p.2
  let g : (Fin (2 * (k + 1)) → ℂ) × ℂ → Fin (2 * (k + 1) - 1 + 2) → ℂ := fun p =>
    toFn _ (∏ j, (X - C (p.1 j + place p.1)))
  have hκ : ContinuousAt (fun p : (Fin (2 * (k + 1)) → ℂ) × ℂ => rootWeight p.1 k₀) (c₀, t₀) :=
    ContinuousAt.comp (g := (rootWeight · k₀)) (f := Prod.fst) (continuousAt_rootWeight hc₀ k₀)
      continuousAt_fst
  have hw : ContinuousAt (fun p : (Fin (2 * (k + 1)) → ℂ) × ℂ =>
      (place p.1, p.1 k₀, rootWeight p.1 k₀, p.2)) (c₀, t₀) :=
    (continuous_place.comp continuous_fst).continuousAt.prodMk
      (((continuous_apply k₀).comp continuous_fst).continuousAt.prodMk
        (hκ.prodMk continuousAt_snd))
  have hg : Continuous g := (continuous_toFn_prod Finset.univ).comp continuous_fst
  have hr := linearChart_core (e := place c₀) (d := c₀ k₀) (κ := rootWeight c₀ k₀) (t := t₀)
    (Q := Q₀) (by
      rw [det_shifted hn hQ₀, eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
      simpa using h0 j)
  rw [det_shifted hn hQ₀] at hr
  have h1 := eventually_exists_phase (Ψ := Ψ) (p₀ := (c₀, t₀)) (e := place c₀) (g := g)
    (B := fun _ => 1) (continuousAt_fderiv_right contDiff_linearChart hw _)
    (continuousAt_right contDiff_linearChart hw _) (differentiable_linearChart _ _ _ _ _)
    (fun Q => by simp only [Ψ, linearChart, linearModel_zero]) hc₀ hQ₀ hg.continuousAt
    continuousAt_const hr (by norm_num) hε
  filter_upwards [h1] with ⟨⟨c, t⟩, Q, m⟩ hx A S h u hc hA hQ hh hm hm0 hm1 hS hu y hy
  obtain ⟨v, rfl : metricPauli h v = m⟩ := exists_metricPauli_eq hh hm hm0
  have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 fun hv => hm1 (by simp [hv, metricPauli])
  let N := ‖v‖⁻¹ • metricPauli h v
  have hN : metricPauli h v = ‖v‖ • N := (smul_inv_smul₀ hv _).symm
  have hN0 : N.trace = 0 := by rw [Matrix.trace_smul, hm0, smul_zero]
  have hN1 : N * N = 1 := by
    have h2 : ‖v‖⁻¹ * ‖v‖⁻¹ * ‖v‖ ^ 2 = 1 := by field_simp
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_self_fin_two, hm0, det_metricPauli hh, zero_smul,
      zero_sub, neg_smul, neg_neg, Complex.coe_smul, smul_smul, smul_smul, h2, one_smul]
  have hN2 : (h * N).IsHermitian := by
    rw [Matrix.mul_smul]
    exact hm.smul (IsSelfAdjoint.all _)
  obtain ⟨b, hb, r, hr, hbr⟩ := exists_selfAdjoint_frame (h := h) (P := (1 / 2 : ℂ) • (1 + N))
    hh.isHermitian hh.det_pos.ne'.isUnit (by
      rw [Matrix.mul_smul, mul_add, mul_one]
      exact (hh.isHermitian.add hN2).smul (by simp [IsSelfAdjoint])) (by
      rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_add, hN1]
      simp only [mul_one, one_mul]
      module) (by
      rw [Matrix.trace_smul, Matrix.trace_add, hN0, Matrix.trace_one]
      simp)
  refine hy ▸ hx hc hA hQ hS hu (m := b) (M := N) (s := 2 * r) (t := -2 * ‖v‖) (fun i => ?_)
    ?_ ?_ ?_
  · obtain ⟨h2, h3, h4⟩ := hb i
    refine ⟨h2, h3, ?_⟩
    rw [Matrix.smul_mul, Matrix.trace_smul, add_mul, one_mul, Matrix.trace_add, h3, zero_add] at h4
    change (metricPauli h v * b i).trace = 0
    rw [hN, Matrix.smul_mul, Matrix.trace_smul, (smul_eq_zero.1 h4).resolve_left (by norm_num),
      smul_zero]
  · exact mul_ne_zero two_ne_zero hr
  · have h2 := det_sumElim matrixBasis b ![(1 / 2 : ℂ) • (1 + N), 1 - (1 / 2 : ℂ) • (1 + N)]
      !![1, 1; -1, 1]
    rw [hbr, Matrix.det_fin_two_of] at h2
    refine Eq.trans (congrArg _ (congrArg _ ?_)) (h2.trans ?_)
    · funext j
      fin_cases j
      · simp [Fin.sum_univ_two]
        module
      · simp [Fin.sum_univ_two]
    · push_cast
      ring
  · have h2 := fderiv_adjointQuotient_linearChart (t := t) hc (hA hQ) k₀ hN0 hN1 ‖v‖
    rw [← hN, det_shifted hn (hA hQ)] at h2
    exact h2

end SeidelSmith
