/-
Lower bounds for the adjoint of the linearised equation on manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckHalves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.DualCutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.IdentifiedDualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.RegularDualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Gap
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RestrictedMajorant
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Stretching

/-!
# Dual bounds on long necks

Let the adjoint of the linearised equation be bounded below on both halves of a four-manifold with a
long neck, up to a time near the other end of the neck.  Then it is bounded below on the whole
manifold, with a constant that does not depend on the length of the neck.  So if the solutions on
longer and longer necks have regular limits on the halves, then there is one such constant for all
of them.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsHalfProblem.deformation_add_deriv_eq`: the linearised
  equation on the left half.
* `FurtherProofs.InstantonKnot.LongNeck.IsHalfProblem.hasDualBound`: bounds on the left half.
* `FurtherProofs.InstantonKnot.LongNeck.IsGluedProblem.hasDualBound`: bounds on both halves.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_hasDualBound`: all solutions on longer
  and longer necks.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace neckLeft neckLeft_eq_one neckLeft_eq_zero
  contDiff_neckLeft lateTime lateTime_of_ge)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] {T' : MetricFrame I₁ L 4} {s : L → ℝ}

namespace LongNeck

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T'' : MetricFrame I₂ R 4} {s' : R → ℝ}

section One

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {r : ℝ} {X : LongNeck T' s T'' s' T r}
  {P : Perturbation F} {A a : M → FormSpace} {C : ℝ≥0}

/-- The part of a section on the left half. -/
private theorem eLpNorm_neckLeft_smul_le (X : LongNeck T' s T'' s' T r) {S : ℝ}
    (h : P.HasDualBound A {y | X.time y < S} C) (hS : r / 2 < S) (hA : F.IsConnection A)
    (hP : ∀ a, F.IsConnection a → HasCompactSupport a →
      P.deriv A (fun y => neckLeft (X.time y / r) • a y) =
        fun y => neckLeft (X.time y / r) • P.deriv A a y) {η p : M → FormSpace}
    (hη : F.values.IsSmooth η) (hη0 : ∀ x i, (η x i).re = 0) (hηc : HasCompactSupport η)
    (hp : MemLp p 2 T.volume) (hηp : ∀ a, F.IsConnection a → HasCompactSupport a →
      ∫ x, ⟪F.deformation A a x + P.deriv A a x, η x⟫ ∂T.volume = ∫ x, ⟪a x, p x⟫ ∂T.volume) :
    eLpNorm (fun y => neckLeft (X.time y / r) • η y) 2 T.volume ≤
      C * (eLpNorm p 2 T.volume + ENNReal.ofReal (neckSlope / r) * eLpNorm η 2 T.volume) := by
  have h0 : 0 ≤ neckSlope / r := div_nonneg neckSlope_nonneg X.pos.le
  refine (h.eLpNorm_smul_le hA X.isSharedCutoff.contMDiff' (D := ⟨neckSlope / r, h0⟩)
    (X.isNeckTime.sum_sq_frameDeriv_comp_le X.pos contDiff_neckLeft abs_deriv_neckLeft_le) hP hη
      hη0 hηc (fun y hy => ?_) hp hηp).trans ?_
  · refine lt_of_le_of_lt (closure_minimal (t := {y | X.time y ≤ r / 2})
      (Function.support_subset_iff'.2 fun y hy => ?_)
        (isClosed_le X.isNeckTime.contMDiff.continuous continuous_const) hy) hS
    rw [neckLeft_eq_zero, zero_smul]
    rw [le_div_iff₀ X.pos]
    linarith [not_le.1 (show ¬X.time y ≤ r / 2 from hy)]
  · gcongr
    · refine eLpNorm_mono fun y => ?_
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
    · exact (ENNReal.ofReal_eq_coe_nnreal h0).ge
    · exact eLpNorm_indicator_le η

variable [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L]
  [BorelSpace L] [T2Space L] [SigmaCompactSpace L] {F' : QuaternionBundle T'} {P' : Perturbation F'}
  {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] {c : Λ → (M → FormSpace) → Φ} {c' : Λ' → (L → FormSpace) → Φ'}
  {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'} {B : L → FormSpace} {x : L}

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The perturbation on a long neck depends on the slices of the neck only. -/
private theorem IsHalfProblem.toFun_congr
    (h : X.IsHalfProblem ((P.family Λ).problem c) ((P'.family Λ').problem c') π ϖ)
    {A' : M → FormSpace} (hA : F.IsConnection A) (hA' : F.IsConnection A') (hx : s x < 2 * r)
    (hAA' : ∀ y, max 0 (s y) = max 0 (s x) → A (X.left y) = A' (X.left y)) :
    P.toFun A (X.left x) = P.toFun A' (X.left x) := by
  obtain ⟨B, hB, hBA⟩ := exists_isConnection_left (X := X) h.isIdentification hA
    (max_lt (mul_pos two_pos X.pos) hx)
  have h1 (y : L) (hy : max 0 (s y) = max 0 (s x)) : A (X.left y) = B y :=
    (hBA y (hy ▸ le_max_right 0 (s y))).eq_of_nhds.symm
  have h2 := h.term_eq 0 hA hB hx h1
  have h3 := h.term_eq 0 hA' hB hx fun y hy => (hAA' y hy).symm.trans (h1 y hy)
  simpa only [Family.problem_term, Perturbation.family_term] using h2.trans h3.symm

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The derivative of the perturbation commutes with functions which are constant on the slice of
the neck. -/
private theorem IsHalfProblem.deriv_smul_apply
    (h : X.IsHalfProblem ((P.family Λ).problem c) ((P'.family Λ').problem c') π ϖ)
    (hA : F.IsConnection A) (ha : F.IsConnection a) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (hx : s x < 2 * r) (hψx : ∀ y, max 0 (s y) = max 0 (s x) → ψ (X.left y) = ψ (X.left x))
    (hax : P.majorant.toFun (fun y => ‖a y‖ₑ) (X.left x) ≠ ⊤)
    (hax' : P.majorant.toFun (fun y => ‖ψ y • a y‖ₑ) (X.left x) ≠ ⊤) :
    P.deriv A (fun y => ψ y • a y) (X.left x) = ψ (X.left x) • P.deriv A a (X.left x) := by
  have ha' : F.IsConnection fun y => ψ y • a y := ha.smul hψ
  have h1 : P.majorant.toFun (fun y => ‖(ψ (X.left x) • a) y‖ₑ) (X.left x) ≠ ⊤ := by
    rw [show (fun y => ‖(ψ (X.left x) • a) y‖ₑ) = fun y => ‖ψ (X.left x)‖₊ * ‖a y‖ₑ from
      funext fun y => enorm_smul (ψ (X.left x)) (a y),
      congrFun (P.majorant.smul _ ha.1.stronglyMeasurable.enorm) _]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hax
  refine ((Perturbation.hasDerivAt_toFun hA ha' _ hax').unique ((Perturbation.hasDerivAt_toFun hA
    (ha.const_smul (ψ (X.left x))) _ h1).congr_of_eventuallyEq (.of_forall fun t => ?_))).trans
      (congrFun (P.deriv_smul (ψ (X.left x)) hA ha) _)
  refine h.toFun_congr (hA.add (ha'.const_smul t)) (hA.add ((ha.const_smul _).const_smul t)) hx
    fun y hy => ?_
  simp only [Pi.add_apply, Pi.smul_apply, hψx y hy]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The derivative of the perturbation on the left half commutes with functions of the time which
are constant before the neck. -/
private theorem IsHalfProblem.deriv_smul_of_lt
    (h : X.IsHalfProblem ((P.family Λ).problem c) ((P'.family Λ').problem c') π ϖ)
    (hA : F.IsConnection A) (ha : F.IsConnection a) {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hq0 : ∀ t ≤ -r, q t = q (-r)) {y : M} (hy : X.time y < r)
    (hay : P.majorant.toFun (fun y => ‖a y‖ₑ) y ≠ ⊤)
    (hay' : P.majorant.toFun (fun y => ‖q (X.time y) • a y‖ₑ) y ≠ ⊤) :
    P.deriv A (fun y => q (X.time y) • a y) y = q (X.time y) • P.deriv A a y := by
  have h1 : y ∈ X.left.target := X.isNeckHalf_left.target_eq ▸ hy
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ X.left.source, X.left x = y :=
    ⟨_, X.left.map_target h1, X.left.right_inv h1⟩
  rw [X.isNeckHalf_left.source_eq] at hx
  have hx : s x < 2 * r := hx
  refine h.deriv_smul_apply hA ha (hq.contMDiff.comp X.isNeckTime.contMDiff) hx (fun y hy => ?_) hay
    hay'
  have h2 : s y < 2 * r :=
    (le_max_right 0 _).trans_lt (hy.trans_lt (max_lt (by linarith [X.pos]) hx))
  rw [X.isNeckHalf_left.apply_eq y h2, X.isNeckHalf_left.apply_eq x hx]
  rcases le_or_gt (s x) 0 with h3 | h3
  · rw [max_eq_left h3, max_eq_left_iff] at hy
    exact (hq0 _ (by linarith)).trans (hq0 _ (by linarith)).symm
  · rw [max_eq_right h3.le] at hy
    rcases max_choice 0 (s y) with h4 | h4
    · exact absurd (hy.symm.trans h4) h3.ne'
    · rw [← hy, h4]

variable [BoundarylessManifold I₁ L]

/-- **The linearised equation on the left half.** -/
theorem IsHalfProblem.deformation_add_deriv_eq
    (h : X.IsHalfProblem ((P.family Λ).problem c) ((P'.family Λ').problem c') π ϖ)
    (hA : F.IsConnection A) (ha : F.IsConnection a) (hB : F'.IsConnection B) {b : L → FormSpace}
    (hb : F'.IsConnection b) {S : ℝ} (hS : 0 < S) (hSr : S < 2 * r)
    (hAB : ∀ x, s x < S → B x = A (X.left x)) (hab : ∀ x, s x < S → b x = a (X.left x))
    (hx : s x < S) : F.deformation A a (X.left x) + P.deriv A a (X.left x) =
      F'.deformation B b x + P'.deriv B b x := by
  have hj (x : L) (hx : s x < S) : x ∈ X.left.source := by
    rw [X.isNeckHalf_left.source_eq]
    exact lt_trans hx hSr
  have hSo : IsOpen {x | s x < S} := isOpen_lt X.isNeckTime_left.contMDiff.continuous
    continuous_const
  refine congrArg₂ (· + ·) (QuaternionBundle.deformation_comp h.isIdentification (hj x hx)
    (ha.1.isDiffAt _) (hAB x hx) (by filter_upwards [hSo.mem_nhds hx] with y hy using hab y hy))
      (Perturbation.deriv_eq_of_forall h.isIdentification hSo hj hA ha hB hb (fun t x hx => ?_) hx)
  have h2 := h.term_eq 0 (hA.add (ha.const_smul t)) (hB.add (hb.const_smul t)) (lt_trans hx hSr)
    fun y hy => ?_
  · simpa only [Family.problem_term, Perturbation.family_term] using h2
  · have h3 : s y < S := (le_max_right 0 _).trans_lt (hy.trans_lt (max_lt hS hx))
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hAB y h3, hab y h3]

/-- **Dual bounds on the left half** are bounds on the manifold. -/
theorem IsHalfProblem.hasDualBound
    (h : X.IsHalfProblem ((P.family Λ).problem c) ((P'.family Λ').problem c') π ϖ)
    (hA : F.IsConnection A) (hB : F'.IsConnection B) {S : ℝ} (hS : 0 < S) (hSr : S < 2 * r)
    (hAB : ∀ x, s x < S → B x = A (X.left x)) (hC : P'.HasDualBound B {x | s x < S} C) :
    P.HasDualBound A {y | X.time y < S - r} C := by
  have hs : ContMDiff I₁ 𝓘(ℝ) ∞ s := X.isNeckTime_left.contMDiff
  have hj (x : L) : x ∈ X.left.source ↔ s x < 2 * r := by rw [X.isNeckHalf_left.source_eq]; rfl
  have hjS (x : L) (hx : x ∈ X.left.source) (hxS : X.time (X.left x) < S - r) : s x < S := by
    rw [X.isNeckHalf_left.apply_eq x ((hj x).1 hx)] at hxS
    linarith
  have h0 : 0 < r - S / 2 := by linarith
  set ψ : L → ℝ := fun x => Real.smoothTransition ((r + S / 2 - s x) / (r - S / 2))
  have hψ1 (x : L) (hx : s x < S) : ψ x = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div₀ h0).2 (by linarith))
  refine hC.of_isIdentification h.isIdentification hA (fun y hy => ?_) hjS fun K _ hKj hKS =>
    ⟨ψ, ?_, fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_,
      fun a a' ha _ ha' _ haa' => ?_⟩
  · rw [X.isNeckHalf_left.target_eq]
    exact (show X.time y < S - r from hy).trans (by linarith)
  · exact Real.smoothTransition.contDiff.contMDiff.comp ((contMDiff_const.sub hs).div_const _)
  · refine (closure_minimal (t := {x | s x ≤ r + S / 2}) (Function.support_subset_iff'.2
      fun x hx => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ h0.le))
        (isClosed_le hs.continuous continuous_const)).trans fun x hx => (hj x).2 ?_
    · linarith [not_le.1 (show ¬s x ≤ r + S / 2 from hx)]
    · exact (show s x ≤ _ from hx).trans_lt (by linarith)
  · refine .of_forall fun x hxK => h.deformation_add_deriv_eq hA ha hB ha' hS hSr hAB
      (fun y hy => ?_) (hjS x (hKj hxK) (hKS hxK))
    rw [haa' y ((hj y).2 (hy.trans hSr)), hψ1 y hy, one_smul]

variable [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] [SigmaCompactSpace R] {F'' : QuaternionBundle T''}
  {P'' : Perturbation F''} {Λ'' Φ'' : Type*} [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']
  [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ''] {c₀ : Λ' × Λ'' → (M → FormSpace) → Φ' × Φ''}
  {c'' : Λ'' → (R → FormSpace) → Φ''}

omit [BoundarylessManifold I₁ L] [SigmaCompactSpace M] in
/-- **The derivative of the perturbation** commutes with functions of the time of the neck. -/
theorem IsGluedProblem.deriv_smul
    (h : X.IsGluedProblem ((P.family (Λ' × Λ'')).problem c₀) ((P'.family Λ').problem c')
      ((P''.family Λ'').problem c'')) (hA : F.IsConnection A) (ha : F.IsConnection a)
    (hac : HasCompactSupport a) {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (hq0 : ∀ t ≤ -r, q t = q (-r))
    (hq1 : ∀ t, r ≤ t → q t = q r) :
    P.deriv A (fun y => q (X.time y) • a y) = fun y => q (X.time y) • P.deriv A a y := by
  have hψ : ContMDiff I 𝓘(ℝ) ∞ fun y => q (X.time y) := hq.contMDiff.comp X.isNeckTime.contMDiff
  have ha' : F.IsConnection fun y => q (X.time y) • a y := ha.smul hψ
  have hae {b : M → FormSpace} (hb : F.IsConnection b) (hbc : HasCompactSupport b) :
      ∀ᵐ y ∂T.volume, P.majorant.toFun (fun y => ‖b y‖ₑ) y ≠ ⊤ :=
    Perturbation.ae_majorant_ne_top (P := P) hb.1 (hb.1.memLp 2 hbc).2.ne
  have h1 : ∀ᵐ y ∂T.volume, P.deriv A (fun y => q (X.time y) • a y) y =
      q (X.time y) • P.deriv A a y := by
    filter_upwards [hae ha hac, hae ha' (hac.smul_left (f := fun y => q (X.time y)))] with y h2 h3
    rcases lt_or_ge (X.time y) r with hy | hy
    · exact h.left.deriv_smul_of_lt hA ha hq hq0 hy h2 h3
    · have h4 := h.right.deriv_smul_of_lt (q := fun t => q (-t)) hA ha (hq.comp contDiff_neg)
        (fun t ht => by rw [neg_neg]; exact hq1 _ (by linarith)) (y := y)
        (by rw [swap_time]; linarith [X.pos]) h2 (by simpa using h3)
      simpa using h4
  have h2 := ((P.isSmooth_deriv hA ha').sub ((P.isSmooth_deriv hA ha).smul hψ)).continuous_norm
  exact funext fun x => sub_eq_zero.1 (norm_eq_zero.1 (congrFun
    ((h2.ae_eq_iff_eq T.volume continuous_const).1 (h1.mono fun x hx => by simp [hx])) x))

/-- **Dual bounds on both halves** of a manifold with a long neck give one on the whole. -/
theorem IsGluedProblem.hasDualBound [BoundarylessManifold I₂ R]
    (h : X.IsGluedProblem ((P.family (Λ' × Λ'')).problem c₀) ((P'.family Λ').problem c')
      ((P''.family Λ'').problem c'')) (hA : F.IsConnection A) {B' : R → FormSpace}
    (hAB : X.HasHalves F' F'' A B B') {D : ℝ} (hD : 2 * D < r) (hD1 : 1 ≤ D)
    (hC : 4 * C * neckSlope ≤ r) (hB : P'.HasDualBound B {x | s x < 2 * r - D} C)
    (hB' : P''.HasDualBound B' {x | s' x < 2 * r - D} C) : P.HasDualBound A univ (4 * C) := by
  have hr := X.pos
  have h1 := h.left.hasDualBound hA hAB.isConnection_left (by linarith) (by linarith)
    (fun x hx => (hAB.eventuallyEq_left x (by linarith)).eq_of_nhds) hB
  have h2 := h.right.hasDualBound hA hAB.isConnection_right (by linarith) (by linarith)
    (fun x hx => (hAB.eventuallyEq_right x (by linarith)).eq_of_nhds) hB'
  have hq : ContDiff ℝ ∞ fun t => neckLeft (t / r) :=
    contDiff_neckLeft.comp (contDiff_id.div_const r)
  have hq0 (t : ℝ) (ht : t ≤ -r) : neckLeft (t / r) = 1 :=
    neckLeft_eq_one (by rw [div_le_iff₀ hr]; linarith)
  have hq1 (t : ℝ) (ht : r ≤ t) : neckLeft (t / r) = 0 :=
    neckLeft_eq_zero (by rw [le_div_iff₀ hr]; linarith)
  intro η p hη hη0 hηc _ hp hηp
  refine X.eLpNorm_le_of_neckLeft (hη.memLp 2 hηc)
    (eLpNorm_neckLeft_smul_le X h1 (by linarith) hA (fun a ha hac => h.deriv_smul hA ha hac hq
      (fun t ht => (hq0 t ht).trans (hq0 _ le_rfl).symm)
      fun t ht => (hq1 t ht).trans (hq1 _ le_rfl).symm) hη hη0 hηc hp hηp)
    (eLpNorm_neckLeft_smul_le X.swap h2 (by linarith) hA (fun a ha hac => h.deriv_smul hA ha hac
      (q := fun t => neckLeft (-t / r)) (hq.comp contDiff_neg)
      (fun t ht => (hq1 _ (by linarith)).trans (hq1 _ (by linarith)).symm)
      fun t ht => (hq0 _ (by linarith)).trans (hq0 _ (by linarith)).symm) hη hη0 hηc hp hηp) ?_
  rw [← mul_assoc, mul_div_assoc', div_le_one hr]
  exact hC

end One

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {σ : ℝ} {ε : κ → ℝ} {ε' : κ' → ℝ}

/-- The part before a time on the neck. -/
private theorem mem_beforeOn {F' : QuaternionBundle T'}
    {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s) {t : ℝ} (ht : 3 ≤ t) {x : L}
    (hx : s x < t - 3) : x ∈ W'.beforeOn (range Sum.inl) t := by
  rintro _ ⟨k, rfl⟩ ⟨hxk, hxt⟩
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (W'.endAt (.inl k)).map.source, (W'.endAt (.inl k)).map p = x :=
    ⟨_, (W'.endAt (.inl k)).map.map_target hxk, (W'.endAt (.inl k)).map.right_inv hxk⟩
  have h1 : t ≤ σ * p.1 := (show t ≤ W'.time _ from hxt).trans_eq (W'.isEndSystem.apply_map _ p hp)
  have h2 : s ((W'.endAt (.inl k)).map p) = lateTime (σ * p.1 - 1) := hs.apply_map k p hp
  rw [h2, lateTime_of_ge (by linarith)] at hx
  linarith

variable [T2Space L] [SigmaCompactSpace L] [BoundarylessManifold I₁ L] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R] [T2Space R]
  [SigmaCompactSpace R] [BoundarylessManifold I₂ R] {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {P' : Perturbation F'} {P'' : Perturbation F''}
  {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, BoundarylessManifold I (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {P : ∀ i, Perturbation (F i)}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] {c' : Λ' → (L → FormSpace) → Φ'} {c'' : Λ'' → (R → FormSpace) → Φ''}
  {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''} [J.Boundaryless] [Finite η] [Finite κ]
  [Finite κ'] [∀ k, ConnectedSpace (K k).Slice] [∀ k, ConnectedSpace (N k).Slice]
  [∀ k, ConnectedSpace (N' k).Slice]

/-- **One dual bound for all solutions on longer and longer necks**, if they have regular limits on
both halves. -/
theorem IsStretching.exists_hasDualBound
    (h : IsStretching l X W' W'' W (P'.family Λ') (P''.family Λ'')
      (fun i => (P i).family (Λ' × Λ'')) c' c'' c) (hK : ∀ k, (K k).term.IsRegular)
    (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ k, (N' k).term.IsRegular)
    {S : ∀ i, Set (M i → FormSpace)} (hS : ∀ i, ∀ A ∈ S i, (F i).IsConnection A)
    (hS' : W'.HasLimitsBefore l P' (range Sum.inl) (fun i => 2 * r i) fun i =>
      {B | ∃ A ∈ S i, ∃ B', (X i).HasHalves F' F'' A B B'})
    (hS'' : W''.HasLimitsBefore l P'' (range Sum.inl) (fun i => 2 * r i) fun i =>
      {B' | ∃ A ∈ S i, ∃ B, (X i).HasHalves F' F'' A B B'}) :
    ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ A ∈ S i, (P i).HasDualBound A univ C := by
  have hc : ∀ k, ConnectedSpace (Sum.elim K N k).Slice
    | .inl k => inferInstanceAs (ConnectedSpace (K k).Slice)
    | .inr k => inferInstanceAs (ConnectedSpace (N k).Slice)
  have hc' : ∀ k, ConnectedSpace (Sum.elim K N' k).Slice
    | .inl k => inferInstanceAs (ConnectedSpace (K k).Slice)
    | .inr k => inferInstanceAs (ConnectedSpace (N' k).Slice)
  obtain ⟨R₁, h₁⟩ := h.isCylindrical_left.isAdapted
  obtain ⟨R₂, h₂⟩ := h.isCylindrical_right.isAdapted
  obtain ⟨B₁, hB₁⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨B₂, hB₂⟩ := W''.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨C₁, D₁, h3⟩ := hS'.exists_hasDualBound h₁ (Sum.rec hK hN) hc
    (F'.imaginaryForms.isEmbedded hB₁)
  obtain ⟨C₂, D₂, h4⟩ := hS''.exists_hasDualBound h₂ (Sum.rec hK hN') hc'
    (F''.imaginaryForms.isEmbedded hB₂)
  set D := |D₁| + |D₂| + 4
  have hD₁ := le_abs_self D₁
  have hD₂ := le_abs_self D₂
  have h₃ := abs_nonneg D₁
  have h₄ := abs_nonneg D₂
  refine ⟨4 * max C₁ C₂, ?_⟩
  filter_upwards [h3, h4, h.tendsto.eventually_gt_atTop (2 * D),
    h.tendsto.eventually_ge_atTop (4 * (max C₁ C₂ : ℝ≥0) * neckSlope)] with i h5 h6 h7 h8 A hA
  obtain ⟨B, B', hB⟩ := exists_hasHalves (X := X i) (h.joinsEnds i).isIdentification_left
    (h.joinsEnds i).isIdentification_right (hS i A hA)
  refine (h.isGluedProblem i).hasDualBound (hS i A hA) hB h7 (by linarith) h8
    ((h5 B ⟨A, hA, B', hB⟩).mono (fun x hx => ?_) (le_max_left _ _))
    ((h6 B' ⟨A, hA, B, hB⟩).mono (fun x hx => ?_) (le_max_right _ _))
  · exact mem_beforeOn (h.joinsEnds i).isEndTime_left (by linarith)
      ((show s x < 2 * r i - D from hx).trans_le (by linarith))
  · exact mem_beforeOn (h.joinsEnds i).isEndTime_right (by linarith)
      ((show s' x < 2 * r i - D from hx).trans_le (by linarith))

end LongNeck

end FurtherProofs.InstantonKnot
