/-
Monopoles are regular if the linearised equations have an estimate.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CylinderOperator
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Linearisation
import Canon.Lemmas.SeibergWitten.Cylinder.EndPersistence

/-!
# Regular monopoles from an estimate

The linearised Seiberg-Witten equations at a monopole and a condition have an estimate in mean
square on the sections with compact support.  If the dimension is not negative, then the monopole is
regular.  So are the monopoles near it, for all equations with small perturbations.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.isRegular_of_forall_le`
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.exists_isRegular`
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {u : M → PairSpace}
  {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- **The linearised equations** for a metric with the same frames. -/
theorem linearisation_stretch_of_eq_one {G : T.Stretch} (hG : ∀ x, G.toFun x = 1)
    {w : M → PairSpace} (hw : S.pairs.IsSmooth w) :
    (S.stretch G).linearisation u w = S.linearisation u w := by
  obtain ⟨Q, -, -, h1, h2⟩ :=
    (S.isChange_stretch isCompact_empty fun x _ => hG x).exists_gradient_eq
  funext x
  have h3 := h2 w x hw
  simp only [hG, matrixMap_one, h1 x (notMem_empty x), zero_apply, add_zero] at h3
  refine congrArg (· + _) (Finset.sum_congr rfl fun k _ => congrArg (pairSymbol k) ?_)
  refine (congrArg (fun a : PiLp 2 fun _ : Fin 4 => PairSpace => a k) h3).trans ?_
  simp [MetricBundle.gradientMap_apply, Matrix.one_apply]

/-- The linearised equations for the metric itself, as an operator. -/
theorem isEquationDeriv_one (hu : S.theory.IsField u) {G : T.Stretch} (hG : ∀ x, G.toFun x = 1) :
    S.IsEquationDeriv G u
      (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ (memLp_pairProduct hu))) := by
  have h1 (v : M → PairSpace) : stretchPair G v = v := funext fun x => by
    rw [← matrixMap_apply, hG, matrixMap_one, ContinuousLinearMap.id_apply]
  intro J w hJ
  have h2 := hJ.coeFn_diracOperator_fieldMulL pairSymbol (memLp_pairProduct hu) 0
  rw [add_zero] at h2
  rw [h1, h1, linearisation_stretch_of_eq_one hG hJ.isSmooth]
  filter_upwards [h2, Lp.coeFn_zero PairSpace 2 T.volume] with x h3 h4
  rw [h3, zero_apply, h4]
  exact congrArg (_ + ·) (add_zero _)

/-- The linearised problem in the direction of the pairs, for the metric itself. -/
private theorem Family.fst_apply_eq {P : S.Family Unit} {C : Unit → (M → PairSpace) → Φ}
    (hu : S.theory.IsField u) (hP : ∀ x, (P.metric ()).toFun x = 1)
    {B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume} (hB : P.IsTermDeriv () u B)
    {L : Unit × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : (P.problem C).IsLinearization ((), u) L) (J : S.pairs.jets) : (L (0, J)).1 =
      S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ (memLp_pairProduct hu)) J +
        B (S.pairs.jetValue J) :=
  Family.fst_linearization_apply hL hu (isEquationDeriv_one hu hP) hB J

/-- **Monopoles are regular** if the linearised equations and the condition `C` have an estimate,
and if their index is not negative. -/
theorem Family.isRegular_of_forall_le [CompleteSpace Φ] {P : S.Family Unit}
    {C : Unit → (M → PairSpace) → Φ} (hu : S.theory.IsField u)
    (hP : ∀ x, (P.metric ()).toFun x = 1) (hB : P.IsTermDeriv () u 0) {d : ℤ}
    (hd : (P.problem C).HasDimension ((), u) d) (hd0 : 0 ≤ d) {K : ℝ}
    (h : ∀ w, S.pairs.IsSmooth w → HasCompactSupport w → ∀ a,
      HasDerivAt (fun s : ℝ => C () (u + s • w)) a 0 → √(∫ x, ‖w x‖ ^ 2 ∂T.volume) ≤
        K * (√(∫ x, ‖S.linearisation u w x‖ ^ 2 ∂T.volume) + ‖a‖)) :
    (P.problem C).IsRegular ((), u) := by
  obtain ⟨L, hL, hF, rfl⟩ := hd
  have h0 (J : S.pairs.jets) := Family.fst_apply_eq hu hP hB hL J
  have h1 (J : S.pairs.jets) : ‖S.pairs.jetValue J‖ ≤
      K * (‖(L (0, J)).1‖ + ‖(L (0, J)).2‖) := by
    refine MetricBundle.jets_induction (P := fun J => ‖S.pairs.jetValue J‖ ≤
      K * (‖(L (0, J)).1‖ + ‖(L (0, J)).2‖))
      (isClosed_le (by fun_prop) (by fun_prop)) (fun J w hw hJ => ?_) J
    have h2 := hJ.coeFn_diracOperator_fieldMulL pairSymbol (memLp_pairProduct hu) 0
    rw [add_zero] at h2
    have h3 : (L (0, J)).1 =ᵐ[T.volume] S.linearisation u w := by
      rw [show (L (0, J)).1 = _ from h0 J, zero_apply, add_zero]
      filter_upwards [h2, Lp.coeFn_zero PairSpace 2 T.volume] with x h3 h4
      rw [h3, zero_apply, h4]
      exact congrArg (_ + ·) (add_zero _)
    have h4 {f : Lp PairSpace 2 T.volume} {v : M → PairSpace} (hf : f =ᵐ[T.volume] v) :
        ‖f‖ = √(∫ x, ‖v x‖ ^ 2 ∂T.volume) := by
      rw [← PropertyP.norm_sq_eq_integral hf, Real.sqrt_sq (norm_nonneg f)]
    rw [h4 (f := S.pairs.jetValue J) hJ.fst_ae_eq, h4 h3]
    exact h w hJ.isSmooth hw _ (hL 0 J w hJ).2
  have h3 : Function.Injective L := (injective_iff_map_eq_zero L).2 fun p hp => by
    refine Prod.ext (Subsingleton.elim _ _) (S.pairs.injective_jetValue ?_)
    have h2 : L (0, p.2) = 0 := (congrArg L (Prod.ext (Subsingleton.elim _ _) rfl)).trans hp
    have h3 := h1 p.2
    rw [h2, Prod.fst_zero, Prod.snd_zero, norm_zero, norm_zero, add_zero, mul_zero] at h3
    exact (norm_le_zero_iff.1 h3).trans (map_zero _).symm
  have h4 : L.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.2 h3
  have h5 : FiniteDimensional ℝ ((Lp PairSpace 2 T.volume × Φ) ⧸ L.toLinearMap.range) :=
    hF.finite_coker
  rw [LinearMap.index_of_injective (f := L.toLinearMap) h3] at hd0
  have h6 : Module.finrank ℝ ((Lp PairSpace 2 T.volume × Φ) ⧸ L.toLinearMap.range) = 0 := by omega
  have h7 : L.toLinearMap.range = ⊤ :=
    Submodule.Quotient.subsingleton_iff.1 (Module.finrank_zero_iff.1 h6)
  exact ⟨L, hL, .ofBijective L h4 h7, rfl⟩

/-- **Pairs near a regular one are regular**, also for equations whose perturbation has a small
derivative, if the derivative of the condition is the same at all pairs. -/
theorem Family.exists_isRegular {P : S.Family Unit} {C : Unit → (M → PairSpace) → Φ}
    (hC : S.theory.IsCondition C) (hu : S.theory.IsField u) (hP : ∀ x, (P.metric ()).toFun x = 1)
    (hB : P.IsTermDeriv () u 0) (h : (P.problem C).IsRegular ((), u))
    (hCv : ∀ v w a, S.theory.IsField v → S.pairs.IsSmooth w → HasCompactSupport w →
      HasDerivAt (fun s : ℝ => C () (u + s • w)) a 0 →
        HasDerivAt (fun s : ℝ => C () (v + s • w)) a 0) :
    ∃ δ > 0, ∀ {P' : S.Family Unit} {v : M → PairSpace}
      {B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume}, S.theory.IsField v →
      (∀ x, ‖v x - u x‖ ≤ δ) → (∀ x, (P'.metric ()).toFun x = 1) → P'.IsTermDeriv () v B →
      ‖B‖ ≤ δ → (P'.problem C).IsRegular ((), v) := by
  obtain ⟨L, hL, A, rfl⟩ := h
  obtain ⟨r, hr, hA⟩ := Metric.mem_nhds_iff.1 A.nhds
  obtain ⟨c, hc, hcv⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ p q, ‖pairProduct p q‖ ≤ c * ‖p‖ * ‖q‖ :=
    ⟨_, norm_nonneg _, pairProduct.toContinuousBilinearMap.le_opNorm₂⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ‖S.pairs.jetValue‖ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ ContinuousLinearMap.opNorm_nonneg _
  have hδ0 : 0 < r / (2 * ((c + 1) * (N + 1))) := by positivity
  refine ⟨_, hδ0, fun {P' v B} hv hvu hP' hB' hBδ => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = r / (2 * ((c + 1) * (N + 1))) := ⟨_, rfl⟩
  rw [← hδ] at hvu hBδ hδ0
  obtain ⟨L', hL'⟩ := Family.exists_isLinearization hC hv hB'
  refine ⟨L', hL', hA (mem_ball_iff_norm.2 ?_)⟩
  obtain ⟨m, hm⟩ : ∃ m, m = fieldMulL T.volume _ (memLp_pairProduct hv) -
    fieldMulL T.volume _ (memLp_pairProduct hu) + B := ⟨_, rfl⟩
  have h1 : ‖m‖ ≤ (c + 1) * δ := by
    refine (congrArg norm hm).trans_le ((ContinuousLinearMap.opNorm_add_le _ _).trans ?_)
    rw [add_mul, one_mul]
    refine add_le_add (SeibergWitten.Cylinder.norm_fieldMulL_sub_le _ _ (by positivity)
      (ae_of_all _ fun x => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_)) hBδ
    show ‖pairProduct (v x) p - pairProduct (u x) p‖ ≤ _
    rw [← LinearMap.sub_apply, ← map_sub]
    exact (hcv _ p).trans (by gcongr; exact hvu x)
  have h2 (J : S.pairs.jets) : L' (0, J) - A (0, J) = (m (S.pairs.jetValue J), 0) := by
    refine Prod.ext ?_ ?_
    · refine (congrArg₂ (· - ·) (Family.fst_apply_eq hv hP' hB' hL' J)
        (Family.fst_apply_eq hu hP hB hL J)).trans ?_
      rw [MetricBundle.diracOperator_eq_add (B := fieldMulL _ _ (memLp_pairProduct hv)),
        MetricBundle.diracOperator_eq_add (B := fieldMulL _ _ (memLp_pairProduct hu)), hm]
      simp only [add_apply, sub_apply, zero_apply]
      abel
    · refine MetricBundle.jets_induction (P := fun J => (L' (0, J) - A (0, J)).2 = 0)
        (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w hw hJ => ?_) J
      exact sub_eq_zero.2 ((hL' 0 J w hJ).2.unique
        (hCv _ w _ hv hJ.isSmooth hw (hL 0 J w hJ).2))
  refine (ContinuousLinearMap.opNorm_le_bound _ (M := (c + 1) * δ * N) (by positivity)
    fun p => ?_).trans_lt ?_
  · rw [sub_apply, show p = (0, p.2) from Prod.ext (Subsingleton.elim _ _) rfl]
    refine (congrArg norm (h2 p.2)).trans_le ?_
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), Prod.norm_mk, mul_assoc]
    refine (m.le_of_opNorm_le h1 _).trans ?_
    gcongr
    refine (S.pairs.jetValue.le_opNorm _).trans ?_
    rw [← hN]
    gcongr
    exact le_max_right _ _
  · rw [hδ]
    have h3 : (c + 1) * (r / (2 * ((c + 1) * (N + 1)))) * N = r / 2 * (N / (N + 1)) := by
      field_simp
    rw [h3]
    have h4 : N / (N + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith

end FurtherProofs.MonopoleKnot.SpincBundle
