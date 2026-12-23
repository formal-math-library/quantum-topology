/-
Operators on sections given by their values on smooth sections with compact support.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Change
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FarOut
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.TestJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Embedding
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Decay

/-!
# Operators given on smooth sections with compact support

A linear map on the smooth sections with compact support which is bounded for the norms of `L²` and
of `L²_1` is an operator on the sections of both classes.  Operators of order zero are compact on
the sections of class `L²_1` if they are small far out, or if they are given by a field of linear
maps of class `L⁴`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_operator`: the operators.
* `FurtherProofs.InstantonKnot.MetricBundle.isCompactOperator_of_testSections`: operators which
  are small far out.
* `FurtherProofs.InstantonKnot.MetricBundle.isCompactOperator_fieldMulL_of_memLp_four`: fields of
  class `L⁴`.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (coeFn_lpSmul contDiff_stepCutoff exists_isCompact_eLpNorm_compl_le
  lpSmul stepCutoff stepCutoff_eq_one stepCutoff_eq_zero)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Linear maps on a dense subspace which are bounded for two norms. -/
private theorem exists_extensions {A X X' Y Y' : Type*} [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup Y']
    [NormedSpace ℝ Y'] [CompleteSpace Y'] {i : X →L[ℝ] X'} (hi : DenseRange i) {j : Y →L[ℝ] Y'}
    {e : A →ₗ[ℝ] X} (he : DenseRange e) {f : A →ₗ[ℝ] Y} {C : ℝ}
    (h0 : ∀ a, ‖j (f a)‖ ≤ C * ‖i (e a)‖) (h1 : ∀ a, ‖f a‖ ≤ C * ‖e a‖) :
    ∃ (B : X' →L[ℝ] Y') (b : X →L[ℝ] Y), (∀ x, j (b x) = B (i x)) ∧ ∀ a, b (e a) = f a := by
  have hb (a : A) : f.extendOfNorm e (e a) = f a := LinearMap.extendOfNorm_eq he ⟨C, h1⟩ a
  have hB (a : A) : (j.toLinearMap ∘ₗ f).extendOfNorm (i.toLinearMap ∘ₗ e) (i (e a)) = j (f a) :=
    LinearMap.extendOfNorm_eq (f := j.toLinearMap ∘ₗ f) (e := i.toLinearMap ∘ₗ e)
      (hi.comp he i.continuous) ⟨C, h0⟩ a
  exact ⟨_, _, fun x => he.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun a =>
    (congrArg j (hb a)).trans (hB a).symm, hb⟩

namespace MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W}

/-- **Linear maps on smooth sections with compact support** which are bounded for the norms of `L²`
and of `L²_1` act on the sections of both classes. -/
theorem exists_operator (A : F.testSections →ₗ[ℝ] F'.jets) {C : ℝ}
    (h0 : ∀ w, ‖F'.jetValue (A w)‖ ≤ C * ‖F.jetValue (F.toJet (F.testJet w))‖)
    (h1 : ∀ w, ‖A w‖ ≤ C * ‖F.toJet (F.testJet w)‖) :
    ∃ (B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume) (b : F.jets →L[ℝ] F'.jets),
      (∀ J, F'.jetValue (b J) = B (F.jetValue J)) ∧ ∀ w, b (F.toJet (F.testJet w)) = A w :=
  exists_extensions F.denseRange_jetValue (e := F.toJet.toLinearMap ∘ₗ F.testJet)
    F.denseRange_toJet_testJet h0 h1

/-- **Operators which are small far out** on smooth sections are compact on sections of class
`L²_1`. -/
theorem isCompactOperator_of_testSections (F : MetricBundle T V) {τ : M → ℝ}
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hτ' : ∀ R, IsCompact {x | τ x ≤ R})
    {B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume} (hB : ∀ ε > 0, ∃ R, ∀ w : F.testSections,
      (∀ x, τ x ≤ R → w.1 x = 0) → ‖B (F.jetValue (F.toJet (F.testJet w)))‖ ≤
        ε * ‖F.jetValue (F.toJet (F.testJet w))‖) : IsCompactOperator (B ∘L F.jetValue) := by
  refine F.isCompactOperator_comp_jetValue hτ hτ' fun ε hε => ?_
  obtain ⟨R, hR⟩ := hB ε hε
  have h : ContMDiff I 𝓘(ℝ) ∞ fun x => stepCutoff R (τ x) :=
    (contDiff_stepCutoff R).contMDiff.comp hτ
  have hc : HasCompactSupport fun x => stepCutoff R (τ x) :=
    .intro (hτ' (R + 1)) fun x hx => stepCutoff_eq_zero (not_le.1 hx).le
  have hθ := isBoundedCutoff_of_hasCompactSupport T h hc
  have key (f : Lp V 2 T.volume) : ‖B (f - lpSmul V hθ f)‖ ≤ ε * ‖f - lpSmul V hθ f‖ := by
    refine (F.denseRange_jetValue.comp F.denseRange_toJet_testJet
      F.jetValue.continuous).induction_on (p := fun f => ‖B (f - lpSmul V hθ f)‖ ≤
        ε * ‖f - lpSmul V hθ f‖) f (isClosed_le (by fun_prop) (by fun_prop)) fun w => ?_
    have hw : F.IsSmooth fun x => stepCutoff R (τ x) • w.1 x := w.2.1.smul h
    set v : F.testSections := w - ⟨_, hw, hc.smul_right⟩
    have h1 : F.jetValue (F.toJet (F.testJet v)) = F.jetValue (F.toJet (F.testJet w)) -
        lpSmul V hθ (F.jetValue (F.toJet (F.testJet w))) := by
      refine Lp.ext ((isSecondJet_testJet v).fst.fst_ae_eq.trans ?_)
      filter_upwards [(isSecondJet_testJet w).fst.fst_ae_eq,
        coeFn_lpSmul hθ (F.jetValue (F.toJet (F.testJet w))),
        Lp.coeFn_sub (F.jetValue (F.toJet (F.testJet w)))
          (lpSmul V hθ (F.jetValue (F.toJet (F.testJet w))))] with x h1 h2 h3
      have h4 : F.jetValue (F.toJet (F.testJet w)) x = w.1 x := h1
      rw [h3, Pi.sub_apply, h2, h4]
      rfl
    refine h1 ▸ hR v fun x hx => ?_
    show w.1 x - stepCutoff R (τ x) • w.1 x = 0
    rw [stepCutoff_eq_one hx, one_smul, sub_self]
  refine ⟨R + 1, fun f hf => ?_⟩
  have h1 : lpSmul V hθ f = 0 := by
    refine Lp.ext ?_
    filter_upwards [hf, coeFn_lpSmul hθ f, Lp.coeFn_zero V 2 T.volume] with x h1 h2 h3
    rw [h2, h3]
    rcases le_total (τ x) (R + 1) with hx | hx
    · rw [h1 hx, smul_zero]
      rfl
    · rw [stepCutoff_eq_zero hx, zero_smul]
      rfl
  simpa only [h1, sub_zero] using key f

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ W] in
/-- The norm of a field of class `L⁴` on sections of class `L²_1`. -/
theorem norm_fieldMulL_comp_jetValue_le {C δ : ℝ≥0} (hC : F.IsEmbedded C) {Y : M → V →L[ℝ] W}
    (hY : MemLp Y ∞ T.volume) (hδ : eLpNorm Y 4 T.volume ≤ δ) :
    ‖fieldMulL T.volume Y hY ∘L F.jetValue‖ ≤ δ * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun J => ?_
  have h442 : ENNReal.HolderTriple 4 4 2 := SeibergWitten.holderTriple_four
  have h1 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 4) (q := 4) (r := 2) hY.1
    (Lp.aestronglyMeasurable (F.jetValue J)) (fun (A : V →L[ℝ] W) v => A v) 1
      (ae_of_all _ fun x => by
        rw [one_mul]
        exact (Y x).le_opNNNorm _)
  rw [ENNReal.coe_one, one_mul, ← eLpNorm_congr_ae (coeFn_fieldMulL hY (F.jetValue J)),
    ← Lp.enorm_def] at h1
  have h2 : ‖fieldMulL T.volume Y hY (F.jetValue J)‖ₑ ≤ (δ * C * ‖J‖₊ : ℝ≥0) := by
    rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc]
    exact h1.trans (mul_le_mul' hδ (hC J))
  exact_mod_cast h2

/-- **Fields of class `L⁴`** are compact on sections of class `L²_1`. -/
theorem isCompactOperator_fieldMulL_of_memLp_four {C : ℝ≥0} (hC : F.IsEmbedded C)
    {Y : M → V →L[ℝ] W} (hY : MemLp Y ∞ T.volume) (hY4 : MemLp Y 4 T.volume) :
    IsCompactOperator (fieldMulL T.volume Y hY ∘L F.jetValue) := by
  refine isClosed_setOfPred_isCompactOperator.closure_subset
    ((Metric.mem_closure_iff (α := F.jets →L[ℝ] Lp W 2 T.volume)).2 fun ε hε => ?_)
  lift ε to ℝ≥0 using hε.le
  obtain ⟨K, hK, hKε⟩ := exists_isCompact_eLpNorm_compl_le hY4 (by simp) (by simp)
    (ε := (ε / (C + 1) : ℝ≥0)) (by simpa using hε.ne')
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.compl] at hKε
  have h0 {s : Set M} (hs : MeasurableSet s) : MemLp (s.indicator Y) ∞ T.volume :=
    hY.mono (hY.1.indicator hs) (ae_of_all _ fun _ => norm_indicator_le_norm_self _ _)
  have h1 := h0 hK.measurableSet
  have h2 := h0 hK.measurableSet.compl
  refine ⟨fieldMulL T.volume _ h1 ∘L F.jetValue,
    F.isCompactOperator_fieldMulL h1 hK fun x hx => indicator_of_notMem hx _, ?_⟩
  have h3 : fieldMulL T.volume Y hY ∘L F.jetValue = fieldMulL T.volume _ h1 ∘L F.jetValue +
      fieldMulL T.volume _ h2 ∘L F.jetValue := by
    refine ContinuousLinearMap.ext fun J => Lp.ext ?_
    filter_upwards [Lp.coeFn_add (fieldMulL T.volume _ h1 (F.jetValue J))
      (fieldMulL T.volume _ h2 (F.jetValue J)), coeFn_fieldMulL hY (F.jetValue J),
      coeFn_fieldMulL h1 (F.jetValue J), coeFn_fieldMulL h2 (F.jetValue J)] with x h3 h4 h5 h6
    refine h4.trans (Eq.trans ?_ h3.symm)
    rw [Pi.add_apply, h5, h6]
    by_cases hx : x ∈ K <;> simp [hx]
  refine (dist_eq_norm (fieldMulL T.volume Y hY ∘L F.jetValue)
    (fieldMulL T.volume _ h1 ∘L F.jetValue)).trans_lt ?_
  rw [h3, add_sub_cancel_left]
  refine (norm_fieldMulL_comp_jetValue_le hC h2 hKε).trans_lt ?_
  rw [NNReal.coe_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  push_cast
  linarith

end MetricBundle

end FurtherProofs.InstantonKnot
