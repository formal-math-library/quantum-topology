/-
Operators over orbifolds which are small far out on smooth sections with compact support.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.FarOut
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.TestJets
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.TestSections

/-!
# Operators which are small far out on smooth sections with compact support

Operators of order zero over an orbifold are compact on the sections of class `L²_1` if they are
small far out.  It is enough to know this on smooth sections with compact support.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.isCompactOperator_of_testSections`
-/

open MeasureTheory
open FurtherProofs.PropertyP (coeFn_lpSmul contDiff_stepCutoff lpSmul stepCutoff
  stepCutoff_eq_one stepCutoff_eq_zero)

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Operators which are small far out** on smooth sections are compact on sections of class
`L²_1`. -/
theorem isCompactOperator_of_testSections (F : MetricBundle T V) {τ : M → ℝ}
    (hτ : IsSmoothFunction I τ) (hτ' : ∀ R, IsCompact {x | τ x ≤ R})
    {B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume} (hB : ∀ ε > 0, ∃ R, ∀ w : F.testSections,
      (∀ x, τ x ≤ R → w.1 x = 0) → ‖B (F.jetValue (F.toJet (F.testJet w)))‖ ≤
        ε * ‖F.jetValue (F.toJet (F.testJet w))‖) : IsCompactOperator (B ∘L F.jetValue) := by
  refine F.isCompactOperator_comp_jetValue hτ hτ' fun ε hε => ?_
  obtain ⟨R, hR⟩ := hB ε hε
  have h : IsSmoothFunction I fun x => stepCutoff R (τ x) :=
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

end FurtherProofs.Orbifold.MetricBundle
