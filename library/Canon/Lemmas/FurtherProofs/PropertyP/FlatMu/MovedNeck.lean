/-
The term of a neck near a peak, in another frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LineRigidity
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.NeckFamily
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.PeakHessian
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SectionSegment
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Curvature
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.MovedTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SectionFrame

/-!
# The term of a neck in another frame

The frame `f'` of the metric may be another than the frame `f` of the neck.  The term with the same
function has the same peaks.  Near a peak its function is controlled by the curvature, if the
section of the neck vanishes somewhere on the slice.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.exists_isPeak_moved`: the peaks.
* `FurtherProofs.PropertyP.IsFramedNeck.exists_function_sub_le`: the distance from the peak.
* `FurtherProofs.PropertyP.IsFramedNeck.exists_neg_integral_inner_deriv_le`: the second
  derivative.
-/

open scoped ContDiff Manifold Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open InstantonFloer.Closed (Form OrientedFrame matForm)
open FarTopology.InstantonClosed (contMDiff_transition matForm_transition_symm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {f f' : OrientedFrame o}

/-- The second derivative of the function of a term in another frame. -/
theorem SliceTerm.integral_inner_deriv_moved {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
    (S : SliceTerm f.isFrame q) (ht : IsTwist f.toFun q) (ht' : IsTwist f'.toFun q) (B a : Form N) :
    ∫ y, ∑ i, ⟪(S.moved ht ht').deriv B a i y, a i y⟫ ∂frameVolume f'.toFun =
      ∫ y, ∑ i, ⟪S.deriv (matForm (f'.transition f) B) (matForm (f'.transition f) a) i y,
        matForm (f'.transition f) a i y⟫ ∂frameVolume f.toFun := by
  rw [moved_deriv]
  exact l2Inner_matForm_cofactorField f f' _ a

variable [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {ν : Type*} [Fintype ν] {γ : ν → PathSystem f.toFun (Fin 2 → ℤˣ) (up (0, ringPoint))}
  {w : ν → N → ℝ} {σ : ℤˣ}

namespace IsFramedNeck

variable (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low) (ht' : IsTwist f'.toFun pairTwist)

/-- **The peaks of the term** in another frame. -/
theorem exists_isPeak_moved (σ : ℤˣ) : ∃ C > 0, ∀ κ (hκ : IsLoopProfile κ) (ε : ℝ) (B : Form N),
    0 ≤ ε → (∀ k t r, σ • κ k t r ∈ Icc (-ε) 0) → IsNeckPeak f.isFrame σ up B →
      ((hN.term f.isFrame hκ).moved hN.isTwist ht').IsPeak (matForm (f.transition f') B) (C * ε) ∧
        ∀ A, IsConnection (𝓡 3) pairTwist A →
          ((hN.term f.isFrame hκ).moved hN.isTwist ht').function (matForm (f.transition f') B) -
            ((hN.term f.isFrame hκ).moved hN.isTwist ht').function A ≤ C * ε := by
  obtain ⟨C, h⟩ := SliceTerm.exists_isPeak_moved hN.isTwist ht'
  have hv : 0 ≤ (frameVolume f.toFun).real univ := measureReal_nonneg
  refine ⟨1 + |C| * 4 + 4 * (frameVolume f.toFun).real univ, by positivity,
    fun κ hκ ε B hε hκε hB => ?_⟩
  have hF := hB.isFlatFamily hN hκ hε hκε
  have hS : ∀ A, (hN.term f.isFrame hκ).toFun A = ∑ k, (hN.layer f.isFrame hκ k).term A :=
    fun A => by
      rw [Fin.sum_univ_two]
      rfl
  refine ⟨(h _ B _ (hF.isPeak hN.isTwist hS)).mono ?_, fun A hA => ?_⟩
  · have h1 : C * (2 * (Fintype.card (Fin 2) : ℝ) * ε) ≤ |C| * 4 * ε := by
      rw [Fintype.card_fin]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hε]
    nlinarith [mul_nonneg hv hε]
  · have hA' : IsConnection (𝓡 3) pairTwist (matForm (f'.transition f) A) :=
      hA.matForm (contMDiff_transition f' f) (ht'.transition_smul hN.isTwist)
    have h1 := hF.function_sub_le_mul hN.isTwist hS hA'
    rw [← SliceTerm.moved_function _ hN.isTwist ht', ← SliceTerm.moved_function _ hN.isTwist ht',
      matForm_transition_symm] at h1
    refine h1.trans ?_
    rw [Fintype.card_fin]
    push_cast
    nlinarith [mul_nonneg (abs_nonneg C) hε]

/-- **The distance from the peak** at a connection whose section vanishes somewhere. -/
theorem exists_function_sub_le (hs : IsNeckSection f.isFrame σ up low d d' γ w) : ∃ C > 0,
    ∀ κ (hκ : IsLoopProfile κ) (ε : ℝ) (B : Form N), 0 ≤ ε → (∀ k t r, σ • κ k t r ∈ Icc (-ε) 0) →
      IsNeckPeak f.isFrame σ up B → ∀ A, IsConnection (𝓡 3) pairTwist A →
        ∀ y ∈ neckSlice (Fin 2 → ℤˣ) up low,
          transportSum pairTwist γ w (matForm (f'.transition f) A) y = 0 →
            ∀ s, (∀ i k y, ‖curvature f'.isFrame A i k y‖ ≤ s) →
              ((hN.term f.isFrame hκ).moved hN.isTwist ht').function (matForm (f.transition f') B) -
                ((hN.term f.isFrame hκ).moved hN.isTwist ht').function A ≤ C * ε * s ^ 2 := by
  obtain ⟨C, hC, h⟩ := hN.exists_norm_holonomy_add_one_le_section f.isFrame hs
  obtain ⟨C', hC', h'⟩ := exists_norm_curvature_matForm_le f' f
  have hv : 0 ≤ (frameVolume f.toFun).real univ := measureReal_nonneg
  refine ⟨1 + (frameVolume f.toFun).real univ * (C * C') ^ 2, by positivity,
    fun κ hκ ε B hε hκε hB A hA y hy hy0 s hs' => ?_⟩
  have hF := hB.isFlatFamily hN hκ hε hκε
  have hS : ∀ A, (hN.term f.isFrame hκ).toFun A = ∑ k, (hN.layer f.isFrame hκ k).term A :=
    fun A => by
      rw [Fin.sum_univ_two]
      rfl
  have hA' : IsConnection (𝓡 3) pairTwist (matForm (f'.transition f) A) :=
    hA.matForm (contMDiff_transition f' f) (ht'.transition_smul hN.isTwist)
  have h1 := hF.function_sub_le hN.isTwist hS hA' (r := C * (C' * s)) fun k z hz => by
    have h2 := h κ hκ _ (C' * s) hA' (mul_nonneg hC' ((norm_nonneg _).trans (hs' 0 0 y)))
      (h' A (fun i => ⟨(hA i).1, (hA i).2.1⟩) s hs') y hy k z hz
    rw [hy0, norm_zero, add_zero] at h2
    rwa [norm_sub_coe_neg_sign]
  rw [← SliceTerm.moved_function _ hN.isTwist ht', ← SliceTerm.moved_function _ hN.isTwist ht',
    matForm_transition_symm] at h1
  refine h1.trans ?_
  rw [Fintype.card_fin]
  push_cast
  nlinarith [mul_nonneg hε (sq_nonneg s)]

/-- **The second derivative at a peak** in a direction in which the segment between the derivatives
of the section vanishes. -/
theorem exists_neg_integral_inner_deriv_le (hs : IsNeckSection f.isFrame σ up low d d' γ w) :
    ∃ C > 0, ∀ B, IsNeckPeak f.isFrame σ up B → ∀ k l, ∃ p r : ℍ[ℝ], ‖p‖ = 1 ∧ ‖r‖ = 1 ∧
      ∀ κ (hκ : IsLoopProfile κ) (ε : ℝ) (a : Form N) (δ t : ℝ) (ζ : ℂ), 0 ≤ ε →
        (∀ k t r, σ • κ k t r ∈ Icc (-ε) 0) → IsConnection (𝓡 3) pairTwist a →
        (∀ i j y, ‖covExtDeriv f'.isFrame (matForm (f.transition f') B) a i j y‖ ≤ δ) →
        t ∈ Icc (0 : ℝ) 1 → (1 - t) • (p * sectionDeriv f.isFrame σ low d d' γ w B
          (matForm (f'.transition f) a) k ζ * r) + t • sectionDeriv f.isFrame σ low d d' γ w B
            (matForm (f'.transition f) a) l ζ = 0 →
        -∫ y, ∑ i, ⟪((hN.term f.isFrame hκ).moved hN.isTwist ht').deriv
          (matForm (f.transition f') B) a i y, a i y⟫ ∂frameVolume f'.toFun ≤ C * ε * δ ^ 2 ∧
            ‖ζ‖ ≤ C * δ := by
  obtain ⟨C, hC, h⟩ := hN.exists_norm_le_of_add_eq_zero hs
  obtain ⟨C', hC', h'⟩ := exists_norm_covExtDeriv_matForm_le f' f
  have hv : 0 ≤ (frameVolume f.toFun).real univ := measureReal_nonneg
  refine ⟨1 + 2 * (frameVolume f.toFun).real univ * (C * C') ^ 2 + C * C', by positivity,
    fun B hB k l => ?_⟩
  obtain ⟨p, r, hp, hr, h1⟩ := h B hB k l
  refine ⟨p, r, hp, hr, fun κ hκ ε a δ t ζ hε hκε ha hδ ht h0 => ?_⟩
  have ha' : IsConnection (𝓡 3) pairTwist (matForm (f'.transition f) a) :=
    ha.matForm (contMDiff_transition f' f) (ht'.transition_smul hN.isTwist)
  have hδ' := h' _ a (fun i => (ha i).1) δ hδ
  rw [matForm_transition_symm] at hδ'
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 0 (up 0))
  obtain ⟨h2, h3⟩ := h1 κ hκ _ _ t ζ ha' hδ' ht h0
  have hF := hB.isFlatFamily hN hκ hε hκε
  have h4 := hF.neg_integral_inner_deriv_le hN.isTwist (S := hN.term f.isFrame hκ)
    (fun A a => by
      rw [Fin.sum_univ_two]
      rfl) ha' h2
  refine ⟨?_, h3.trans ?_⟩
  · rw [SliceTerm.integral_inner_deriv_moved, matForm_transition_symm]
    refine h4.trans ?_
    rw [Fintype.card_fin]
    push_cast
    nlinarith [mul_nonneg hε (sq_nonneg δ),
      mul_nonneg (mul_nonneg hC hC') (mul_nonneg hε (sq_nonneg δ))]
  · nlinarith [mul_nonneg hv (mul_nonneg (sq_nonneg (C * C')) hδ0)]

end IsFramedNeck

end FurtherProofs.PropertyP
