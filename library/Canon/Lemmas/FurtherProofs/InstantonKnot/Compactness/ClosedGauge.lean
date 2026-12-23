/-
Lowest eigensections and bounds for one-forms on closed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.HarmonicGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ValuesParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ProdSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Pairs

/-!
# Eigensections and one-forms on closed four-manifolds

This is what harmonic gauges need on a closed four-manifold: sections of a metric bundle have a
lowest eigensection, and one-forms are bounded by their norms in `L²`, their divergence and their
exterior derivative.  Here the operator of Dirac type is `(d*, d⁺)` together with its adjoint.

## Main results

* `FurtherProofs.InstantonKnot.isLaplaceSymbol_doubleSymbol`: an operator and its adjoint.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_isLowestEigensection_four`: eigensections.
* `FurtherProofs.InstantonKnot.MetricFrame.exists_hasFormBound_four`: one-forms.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsDiracSymbol doubleSymbol)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Double

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin n → V →L[ℝ] W}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M n} {U : Type*} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {G : MetricBundle T U} {F : MetricBundle T V} {F' : MetricBundle T W}
  {L : U →L[ℝ] W}

/-- The formal adjoint followed by the operator is the Laplacian on the sections of a subbundle. -/
theorem isLaplaceSymbol_doubleSymbol (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
    (hL : IsParallel G F' (L : U →ₗ[ℝ] W)) (hL1 : ∀ p q, ⟪L p, L q⟫ = ⟪p, q⟫)
    (hL2 : ∀ i j, i ≠ j → ∀ p q, ⟪ContinuousLinearMap.adjoint (γ i) (L p),
      ContinuousLinearMap.adjoint (γ j) (L q)⟫ = 0) :
    IsLaplaceSymbol G (F.prod F') (doubleSymbol γ)
      ((WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm ∘L .inr ℝ V W ∘L L) where
  isParallelSymbol := by
    have h1 : IsParallel (F'.prod F) (F.prod F') (LinearIsometryEquiv.withLpProdComm 2 ℝ W
        V).toContinuousLinearEquiv.toContinuousLinearMap := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
    exact h1.comp_symbol (h.prod h.adjoint)
  inner_symbol i p q := PropertyP.doubleSymbol_skew γ i p q
  symbol_symbol i j p := PropertyP.doubleSymbol_anticomm hγ i j p
  isParallel :=
    { turn := fun {k x} hk p =>
        WithLp.ofLp_injective 2 (Prod.ext (map_zero (F.turn k x)) (hL.turn hk p))
      form := fun {k x} hk i p =>
        WithLp.ofLp_injective 2 (Prod.ext (map_zero (F.form k i x)) (hL.form hk i p)) }
  inner_map p q := by
    show ⟪(0 : V), 0⟫ + ⟪L p, L q⟫ = _
    rw [inner_zero_left, zero_add, hL1]
  inner_symbol_map i j hij p q := by
    show ⟪-ContinuousLinearMap.adjoint (γ i) (L p), -ContinuousLinearMap.adjoint (γ j) (L q)⟫ +
      ⟪γ i 0, γ j 0⟫ = 0
    rw [inner_neg_neg, hL2 i j hij, map_zero, inner_zero_left, add_zero]

end Double

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The lowest eigensection** over a closed four-manifold. -/
theorem MetricBundle.exists_isLowestEigensection_four [Nontrivial V] [Nonempty M]
    (F : MetricBundle T V) : ∃ μ f, F.IsLowestEigensection μ f := by
  obtain ⟨L, hL, hL'⟩ := F.exists_isParallel_single
  have h1 (i : Fin 4) (p : V) : ContinuousLinearMap.adjoint (valueSymbol V i) (L p) =
      WithLp.toLp 2 (Pi.single i p) := ext_inner_right ℝ fun a => by
    rw [ContinuousLinearMap.adjoint_inner_left, hL', PiLp.inner_apply, PiLp.inner_apply,
      Finset.sum_eq_single 0 (fun m _ hm => by simp [hm]) (by simp),
      Finset.sum_eq_single i (fun m _ hm => by simp [hm]) (by simp)]
    fin_cases i <;> simp [valueSymbol_apply, symbolMatrix, Fin.sum_univ_four]
  have h2 (i j : Fin 4) (p q : V) : ⟪(WithLp.toLp 2 (Pi.single i p) : PiLp 2 fun _ : Fin 4 => V),
      WithLp.toLp 2 (Pi.single j q)⟫ = if i = j then ⟪p, q⟫ else 0 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i (fun m _ hm => by simp [hm]) (by simp)]
    split_ifs with h
    · simp [h]
    · simp [h]
  exact (isLaplaceSymbol_doubleSymbol F.isParallelSymbol_valueSymbol isDiracSymbol_valueSymbol hL
    (fun p q => by rw [hL', hL', h2, if_pos rfl]) fun i j hij p q => by
      rw [h1, h1, h2, if_neg hij]).exists_isLowestEigensection

omit [T2Space M] in
/-- **Closed four-manifolds** have bounds for one-forms. -/
theorem MetricFrame.exists_hasFormBound_four (T : MetricFrame I M 4) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ C, 0 < C ∧ T.HasFormBound V C := by
  obtain ⟨C, hC, h⟩ := MetricBundle.exists_norm_le_of_valueSymbol T V
  refine ⟨4 * C, by positivity, fun F a r K m ha hr hr1 hK hm x => ?_⟩
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm x).1
  have h1 := h F a r K (4 * m) ha hr hr1 hK (fun x => ⟨by linarith [(hm x).1], ?_⟩) x
  · have h2 : 0 ≤ (r ^ 2)⁻¹ * √(∫ x, ‖a x‖ ^ 2 ∂T.volume) := by positivity
    refine h1.trans ?_
    rw [mul_comm 4 C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    have h2 (i : Fin 3) : ‖F.extDeriv a 0 i.succ x + F.extDeriv a (i + 1).succ (i + 2).succ x‖ ^ 2 ≤
        (2 * m) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by
      linarith [(hm x).2.2 0 i.succ, (hm x).2.2 (i + 1).succ (i + 2).succ])) 2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, F.sum_valueSymbol_deriv_zero]
    simp only [F.sum_valueSymbol_deriv_succ]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hm x).2.1 2
    refine (add_le_add h3 (Finset.sum_le_sum fun i _ => h2 i)).trans ?_
    simp
    nlinarith

end FurtherProofs.InstantonKnot
