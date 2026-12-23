/-
Connections on a framed four-manifold, replaced by a given solution far out on a product end.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.TwistedExtension
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Defect
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTime
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Interpolation

/-!
# Cutting at a quiet place of a product end

On a product end let the solution `A` of the perturbed equation of anti-self-duality be close to a
given solution `X` for a while, up to a gauge transformation.  Then `A` can be replaced by a
transform of `X` from there on.  The result solves the equation up to an error which is bounded by
the distance of `A` and `X`, and the gauge transformation does not depend on the time far out.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.exists_heldGauge`: a gauge transformation is stopped in
  time.
* `FurtherProofs.PropertyP.exists_interpolate`: a connection between two solutions.
* `FurtherProofs.PropertyP.toFun_eq_of_gaugeTransform`: the perturbation of a transform far out.
* `FurtherProofs.PropertyP.IsProductEnd.exists_quietCut`: the replacement.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- A change of the time which stops at `c + 3 / 4`. -/
private def holdTime (c t : ℝ) : ℝ :=
  t - (t - (c + 3 / 4)) * Real.smoothTransition (8 * (t - (c + 3 / 4)))

private theorem contDiff_holdTime (c : ℝ) : ContDiff ℝ ∞ (holdTime c) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => t - (c + 3 / 4) := contDiff_id.sub contDiff_const
  exact contDiff_id.sub (h.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul h)))

private theorem holdTime_of_le {c t : ℝ} (h : t ≤ c + 3 / 4) : holdTime c t = t := by
  rw [holdTime, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero]

private theorem holdTime_of_ge {c t : ℝ} (h : c + 7 / 8 ≤ t) : holdTime c t = c + 3 / 4 := by
  rw [holdTime, Real.smoothTransition.one_of_one_le (by linarith), mul_one, sub_sub_cancel]

private theorem holdTime_mem {c t : ℝ} (h : c - 1 < t) : holdTime c t ∈ Ioo (c - 1) (c + 1) := by
  rcases le_or_gt t (c + 3 / 4) with h1 | h1
  · rw [holdTime_of_le h1]
    exact ⟨h, by linarith⟩
  · rcases le_or_gt (c + 7 / 8) t with h2 | h2
    · rw [holdTime_of_ge h2]
      constructor <;> linarith
    · have h3 := Real.smoothTransition.nonneg (8 * (t - (c + 3 / 4)))
      have h4 := Real.smoothTransition.le_one (8 * (t - (c + 3 / 4)))
      rw [holdTime]
      constructor <;> nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] {τ : M → ℝ} {q : G → ℍ[ℝ]}

/-- **The distance of a form from the transform of another form** by the inverse function. -/
theorem norm_toForm_sub_of_eq_gaugeTransform_inv {e : Fin 4 → (x : M) → TangentSpace I x}
    {A B X : Fin 4 → M → ℍ[ℝ]} {u : M → ℍ[ℝ]} {x : M} (hd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) u x)
    (hu : ‖u x‖ = 1) (hB : ∀ i, B i x = gaugeTransform e (fun y => (u y)⁻¹) X i x) :
    ‖toForm (A - B) x‖ = ‖toForm (gaugeTransform e u A - X) x‖ := by
  have h0 : u x ≠ 0 := norm_ne_zero_iff.1 (by simp [hu])
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
  show ‖A i x - B i x‖ = ‖gaugeTransform e u A i x - X i x‖
  have h1 : defect e X A (fun y => (u y)⁻¹) i x = -((u x)⁻¹ * defect e A X u i x * (u x)⁻¹) := by
    have h2 : ∀ Z : ℍ[ℝ], (u x)⁻¹ * (u x * Z) = Z := fun Z => by
      rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    simp only [defect, frameDeriv_inv hd h0, mul_sub, mul_add, sub_mul, add_mul, mul_assoc, h2,
      mul_inv_cancel₀ h0, mul_one]
    abel
  rw [hB, norm_sub_rev, norm_gaugeTransform_sub (by rw [norm_inv, hu, inv_one]),
    norm_gaugeTransform_sub hu, h1, norm_neg, norm_mul, norm_mul, norm_inv, hu, inv_one, one_mul,
    mul_one]

section Gauge

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction G N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **Gauge transformations which stop in time.**  A gauge transformation on a piece of a product
end is continued behind the piece so that it does not depend on the time there. -/
theorem IsProductEnd.exists_heldGauge (h : IsProductEnd G f e τ R j)
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hτg : ∀ (g : G) x, τ (g • x) = τ x) (hq : ∀ g, q g ≠ 0)
    {w : M → ℍ[ℝ]} (hw : IsTwisted q w) {c : ℝ} (hc : 1 ≤ c)
    (hw1 : ∀ x, τ x ∈ Ioo (c - 1) (c + 1) → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ‖w x‖ = 1) :
    ∃ (u : M → ℍ[ℝ]) (v : N → ℍ[ℝ]), IsTwisted q u ∧ v ∈ gaugeGroup J q ∧
      ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ u {x | c - 1 < τ x} ∧ (∀ x, c - 1 < τ x → ‖u x‖ = 1) ∧
      (∀ x, τ x ≤ c + 3 / 4 → u x = w x) ∧ ∀ x, c + 7 / 8 ≤ τ x → u x = v (j.symm x).2 := by
  classical
  have hj : ∀ {x}, 0 < τ x → x ∈ j.target := fun {x} hx => by rwa [h.target_eq]
  have hj1 : ∀ {x}, 0 < τ x → j.symm x = (τ x, (j.symm x).2) := fun {x} hx => by
    obtain ⟨y, hy⟩ := h.exists_eq hx
    have h1 := j.left_inv (x := (τ x, y)) (h.mem_source hx)
    rw [hy] at h1
    rw [h1]
  have hj2 : ∀ (g : G) {x}, 0 < τ x → (j.symm (g • x)).2 = g • (j.symm x).2 := fun g {x} hx => by
    have h1 : g • x = j (τ x, g • (j.symm x).2) := by
      rw [h.smul g _ _ hx, ← hj1 hx, j.right_inv (hj hx)]
    rw [h1, j.left_inv (h.mem_source hx)]
  have hpos : ∀ {t}, 0 < t → 0 < holdTime c t := fun {t} ht => by
    rcases le_or_gt t (c + 3 / 4) with h1 | h1
    · rwa [holdTime_of_le h1]
    · exact (sub_nonneg.2 hc).trans_lt (holdTime_mem (by linarith)).1
  have hmem : ∀ {t} (y : N), c - 1 < t → τ (j (holdTime c t, y)) ∈ Ioo (c - 1) (c + 1) :=
    fun {t} y ht => by
      rw [h.height _ (hpos ((sub_nonneg.2 hc).trans_lt ht))]
      exact holdTime_mem ht
  set u : M → ℍ[ℝ] := fun x => if 0 < τ x then w (j (holdTime c (τ x), (j.symm x).2)) else w x
    with hu
  have hu1 : ∀ {x}, 0 < τ x → u x = w (j (holdTime c (τ x), (j.symm x).2)) := fun hx => if_pos hx
  have hc0 : ∀ {x}, c - 1 < τ x → 0 < τ x := fun hx => (sub_nonneg.2 hc).trans_lt hx
  have hc34 : (0 : ℝ) < c + 3 / 4 := by linarith
  have hv1 : ∀ y : N, τ (j (c + 3 / 4, y)) ∈ Ioo (c - 1) (c + 1) := fun y => by
    rw [h.height (c + 3 / 4, y) hc34]
    constructor <;> linarith
  refine ⟨u, fun y => w (j (c + 3 / 4, y)), fun g x => ?_,
    ⟨fun y => ?_, fun y => ?_, fun g y => ?_⟩,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hx : 0 < τ x
    · rw [hu1 hx, hu1 (by rwa [hτg]), hτg, hj2 g hx, h.smul g _ _ (hpos hx), hw]
    · simp only [hu, hτg, if_neg hx, hw g x]
  · exact (hw1 _ (hv1 y)).1.comp y ((h.contMDiffAt (p := (c + 3 / 4, y)) hc34).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id))
  · exact (hw1 _ (hv1 y)).2
  · show w (j (c + 3 / 4, g • y)) * q g = q g * w (j (c + 3 / 4, y))
    rw [h.smul g _ _ hc34, hw, mul_assoc, inv_mul_cancel₀ (hq g), mul_one]
  · have hx0 := hc0 hx
    have h1 : ContMDiffAt I (𝓘(ℝ, ℝ).prod J) ∞ (fun x => (holdTime c (τ x), (j.symm x).2)) x :=
      ((contDiff_holdTime c).contMDiff.comp hτ x).prodMk (contMDiffAt_snd.comp x
        (h.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds (hj hx0))))
    have h2 := (hw1 _ (hmem (j.symm x).2 hx)).1.comp x
      ((h.contMDiffAt (p := (holdTime c (τ x), (j.symm x).2)) (hpos hx0)).comp x h1)
    refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(isOpen_lt continuous_const hτ.continuous).mem_nhds hx0] with y hy using hu1 hy
  · rw [hu1 (hc0 hx)]
    exact (hw1 _ (hmem _ hx)).2
  · by_cases hx0 : 0 < τ x
    · rw [hu1 hx0, holdTime_of_le hx, ← hj1 hx0, j.right_inv (hj hx0)]
    · exact if_neg hx0
  · have hx' : c - 1 < τ x := by linarith
    rw [hu1 (hc0 hx'), holdTime_of_ge hx]

end Gauge

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {P : Perturbation (I := I) e q}

/-- **A connection between two solutions** which are close to each other on a piece of an end.  It
changes from `A` to `B` between the times `c` and `c + 1 / 2`. -/
theorem exists_interpolate (ht : IsTwist e q) (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hτg : ∀ (g : G) x, τ (g • x) = τ x) (hτD : ∀ i x, 0 < τ x → |frameDeriv e i τ x| ≤ 1)
    (hP : P.IsLocalOver fun x => max 0 (τ x)) {A B : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)
    (hB : IsConnection I q B) {c : ℝ} (hc : 1 ≤ c)
    (hA0 : ∀ i x, τ x ∈ Ioo (c - 1) (c + 1) → selfDualCurvature he A i x + P.toFun A i x = 0)
    (hB0 : ∀ i x, c ≤ τ x → selfDualCurvature he B i x + P.toFun B i x = 0) {ε : ℝ≥0}
    (hAB : ∀ x, τ x ∈ Icc c (c + 1 / 2) → ‖toForm (A - B) x‖ ≤ ε) :
    ∃ φ : M → ℝ, (∀ x, φ x ∈ Icc 0 1) ∧ (∀ x, τ x ≤ c → φ x = 1) ∧
      (∀ x, c + 1 / 2 ≤ τ x → φ x = 0) ∧ IsConnection I q (interpolate φ B A) ∧
      (∀ i x, τ x < c → selfDualCurvature he (interpolate φ B A) i x +
        P.toFun (interpolate φ B A) i x = selfDualCurvature he A i x + P.toFun A i x) ∧
      (∀ i x, c + 1 / 2 < τ x → selfDualCurvature he (interpolate φ B A) i x +
        P.toFun (interpolate φ B A) i x = 0) ∧
      (∀ x, c ≤ τ x → ‖selfDualForm (selfDualCurvature he (interpolate φ B A) +
        P.toFun (interpolate φ B A)) x‖ ≤ (12 * (4 + ε) + 8 * P.majorant.bound) * ε) ∧
      ∀ i k x, τ x ∈ Icc c (c + 1 / 2) → ‖curvature he (interpolate φ B A) i k x‖ ≤
        ‖curvature he B i k x‖ + ‖curvature he A i k x‖ + 2 * (4 + ε) * ε := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  set ψ : ℝ → ℝ := fun t => stepCutoff (2 * c) (2 * t)
  set φ : M → ℝ := fun x => ψ (τ x) with hφd
  have hψ : ContDiff ℝ ∞ ψ := (contDiff_stepCutoff _).comp (contDiff_const.mul contDiff_id)
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := hψ.comp_contMDiff hτ
  have hφg : ∀ (g : G) x, φ (g • x) = φ x := fun g x => by simp only [hφd, hτg]
  have hφ01 : ∀ x, φ x ∈ Icc 0 1 := fun x => ⟨stepCutoff_nonneg _ _, stepCutoff_le_one _ _⟩
  have hφ1 : ∀ x, τ x ≤ c → φ x = 1 := fun x hx => stepCutoff_eq_one (by linarith)
  have hφ0 : ∀ x, c + 1 / 2 ≤ τ x → φ x = 0 := fun x hx => stepCutoff_eq_zero (by linarith)
  have hD : ∀ x, c ≤ τ x → ∀ i, |frameDeriv e i φ x| ≤ (4 : ℝ≥0) := fun x hx i => by
    have h1 : deriv ψ (τ x) = deriv Real.smoothTransition (2 * c + 1 - 2 * τ x) * -(2 * 1) := by
      have h2 := ((Real.smoothTransition.contDiffAt (n := 1)).differentiableAt (by simp) :
        DifferentiableAt ℝ Real.smoothTransition (2 * c + 1 - 2 * τ x)).hasDerivAt
      exact (h2.comp (h := fun t : ℝ => 2 * c + 1 - 2 * t) (τ x)
        (((hasDerivAt_id (τ x)).const_mul 2).const_sub _)).deriv
    have h2 : 0 ≤ deriv Real.smoothTransition (2 * c + 1 - 2 * τ x) :=
      Real.smoothTransition.monotone.deriv_nonneg
    rw [frameDeriv_comp_real (hψ.differentiable (by simp) _) (hτ.mdifferentiableAt (by simp)),
      abs_mul, h1, mul_neg, abs_neg, abs_of_nonneg (by positivity)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (Real.deriv_smoothTransition_le_two _)
      (by norm_num)) (hτD i x (hc0.trans_le hx)) (abs_nonneg _) (by norm_num)).trans_eq ?_
    norm_num
  set A' : Fin 4 → M → ℍ[ℝ] := interpolate φ B A
  have hA' : IsConnection I q A' := hB.add ((hA.sub hB).fun_smul hφ hφg)
  -- the equation before and behind the change
  have hcongr : ∀ C : Fin 4 → M → ℍ[ℝ], IsConnection I q C → ∀ x, (∀ᶠ y in 𝓝 x, ∀ i,
      A' i y = C i y) → (∀ y, max 0 (τ y) = max 0 (τ x) → ∀ i, A' i y = C i y) → ∀ i,
      selfDualCurvature he A' i x + P.toFun A' i x = selfDualCurvature he C i x + P.toFun C i x :=
    fun C hC x h1 h2 i => by
      rw [hP.toFun_eq hA' hC h2]
      simp only [selfDualCurvature, selfDual, curvature_congr he fun i => h1.mono fun y hy => hy i]
  have hbefore : ∀ i x, τ x < c →
      selfDualCurvature he A' i x + P.toFun A' i x = selfDualCurvature he A i x + P.toFun A i x :=
    fun i x hx => by
      refine hcongr A hA x ?_ (fun y hy i => interpolate_eq_left (hφ1 y ?_) i) i
      · filter_upwards [(isOpen_lt hτ.continuous continuous_const).mem_nhds hx] with y hy i
          using interpolate_eq_left (hφ1 y (le_of_lt hy)) i
      · exact (le_max_right 0 (τ y)).trans (hy.trans_le (max_le hc0.le hx.le))
  have hbehind : ∀ i x, c + 1 / 2 < τ x → selfDualCurvature he A' i x + P.toFun A' i x = 0 :=
    fun i x hx => by
      rw [hcongr B hB x ?_ (fun y hy i => interpolate_eq_right (hφ0 y ?_) i) i,
        hB0 i x (by linarith)]
      · filter_upwards [(isOpen_lt continuous_const hτ.continuous).mem_nhds hx] with y hy i
          using interpolate_eq_right (hφ0 y (le_of_lt hy)) i
      · rw [max_eq_right (b := τ x) (by linarith)] at hy
        by_contra h3
        exact (max_lt (by linarith) (not_le.1 h3)).not_gt (hx.trans_eq hy.symm)
  refine ⟨φ, hφ01, hφ1, hφ0, hA', hbefore, hbehind, ?_, fun i k x hx => ?_⟩
  · -- the error
    set S : Set M := {x | τ x ∈ Icc c (c + 1 / 2)}
    set b : M → FormSpace := S.indicator (toForm (A - B))
    have hb : Measurable (formSize (components b)) := Finset.measurable_fun_sum _ fun i _ => by
      have h1 : components b i = S.indicator ((A - B) i) := by
        funext y
        by_cases hy : y ∈ S
        · simp [components, b, indicator_of_mem hy]
        · simp [components, b, indicator_of_notMem hy]
      simp only [h1, enorm_indicator_eq_indicator_enorm]
      exact ((hA.sub hB) i).1.continuous.enorm.measurable.indicator
        (hτ.continuous.measurable measurableSet_Icc)
    have hbε : ∀ x, ‖b x‖ₑ ≤ ε := fun x => by
      rw [enorm_le_coe]
      by_cases hx : x ∈ S
      · rw [show b x = toForm (A - B) x from indicator_of_mem hx _]
        exact hAB x hx
      · rw [show b x = 0 from indicator_of_notMem hx _, nnnorm_zero]
        exact bot_le
    have h0 : ∀ x, (∀ i, selfDualCurvature he A' i x + P.toFun A' i x = 0) →
        selfDualForm (selfDualCurvature he A' + P.toFun A') x = 0 := fun x hx => by
      ext i : 1
      exact Fin.cases rfl hx i
    have key : ∀ x, c - 1 < τ x → ‖selfDualForm (selfDualCurvature he A' + P.toFun A') x‖ₑ ≤
        (12 * (4 + ε) : ℝ≥0) * ‖b x‖ₑ + 2 * P.majorant.toFun (formSize (components b)) x :=
      fun x hx0 => by
        by_cases hx : x ∈ S
        · refine (enorm_selfDualForm_interpolate_le (D := 4) ht hB hA hφ hφg hφ01 (hD x hx.1)
            (hAB x hx) (fun i => hB0 i x hx.1) fun i => hA0 i x
              ⟨hx0, by linarith [hx.2]⟩).trans_eq ?_
          rw [show b x = toForm (A - B) x from indicator_of_mem hx _,
            hP (formSize (A - B)) (formSize (components b)) x fun y hy => ?_]
          have h1 : τ y = τ x := by
            have hx0 : 0 < τ x := hc0.trans_le hx.1
            have hy' : max 0 (τ y) = max 0 (τ x) := hy
            rw [max_eq_right hx0.le] at hy'
            rcases le_total (τ y) 0 with h0 | h0
            · rw [max_eq_left h0] at hy'
              exact absurd hy' hx0.ne
            · rwa [max_eq_right h0] at hy'
          have h2 : b y = toForm (A - B) y :=
            indicator_of_mem (s := S) (show τ y ∈ Icc c (c + 1 / 2) by rw [h1]; exact hx) _
          simp only [formSize, components, h2]
          rfl
        · rw [h0 x fun i => ?_, enorm_zero]
          · exact bot_le
          · rcases lt_or_ge (τ x) c with h1 | h1
            · rw [hbefore i x h1, hA0 i x ⟨hx0, by linarith⟩]
            · exact hbehind i x (not_le.1 fun h => hx ⟨h1, h⟩)
    have h1 : ∀ᵐ x ∂frameVolume e, P.majorant.toFun (formSize (components b)) x ≤
        P.majorant.bound * (4 * ε) := by
      have h2 := (P.majorant.eLpNorm_le hb le_top).trans (mul_le_mul_right
        ((eLpNorm_formSize_le b ⊤ (frameVolume e)).trans (mul_le_mul_right
          ((eLpNorm_exponent_top (f := b)).trans_le (essSup_le_of_ae_le _ (ae_of_all _ hbε))) _)) _)
      rw [eLpNorm_exponent_top] at h2
      filter_upwards [enorm_ae_le_eLpNormEssSup (P.majorant.toFun (formSize (components b)))
        (frameVolume e)] with x hx
      exact (enorm_eq_self _).symm.trans_le (hx.trans h2)
    have h2 : ∀ᵐ x ∂frameVolume e, x ∈ {x | τ x ≤ c - 1} ∪
        {x | ‖selfDualForm (selfDualCurvature he A' + P.toFun A') x‖ ≤
          (12 * (4 + ε) + 8 * P.majorant.bound) * ε} := by
      filter_upwards [h1] with x hx
      refine or_iff_not_imp_left.2 fun hx0 => ?_
      have h3 := (key x (not_le.1 hx0)).trans
        (add_le_add (mul_le_mul_right (hbε x) _) (mul_le_mul_right hx 2))
      have h4 : ((12 * (4 + ε) : ℝ≥0) : ℝ≥0∞) * ε + 2 * (P.majorant.bound * (4 * ε)) =
          ((12 * (4 + ε) + 8 * P.majorant.bound) * ε : ℝ≥0) := by
        push_cast
        ring
      rw [h4, enorm_le_coe] at h3
      exact_mod_cast h3
    have h3 : Continuous (selfDualForm (selfDualCurvature he A' + P.toFun A')) :=
      continuous_selfDualForm fun i => by
        have h4 := fun k l => (contMDiff_curvature he (fun i => (hA' i).1) k l).continuous
        exact ((h4 _ _).add (h4 _ _)).add (P.contMDiff i hA').continuous
    have := isOpenPosMeasure_frameVolume he
    have h4 := ((isClosed_le hτ.continuous continuous_const).union (isClosed_le h3.norm
      continuous_const)).closure_eq.symm.trans (Measure.dense_of_ae h2).closure_eq
    exact fun x hx => (eq_univ_iff_forall.1 h4 x).resolve_left
      (show ¬ τ x ≤ c - 1 by linarith)
  · have h1 := norm_curvature_interpolate_sub_le (he := he) (D := 4) hB hA hφ (hφ01 x) (hD x hx.1)
      (hAB x hx) i k
    have h2 : ‖(1 - φ x) • curvature he B i k x + φ x • curvature he A i k x‖ ≤
        ‖curvature he B i k x‖ + ‖curvature he A i k x‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
      · exact mul_le_of_le_one_left (norm_nonneg _)
          (abs_le.2 ⟨by linarith [(hφ01 x).2], by linarith [(hφ01 x).1]⟩)
      · exact mul_le_of_le_one_left (norm_nonneg _)
          (abs_le.2 ⟨by linarith [(hφ01 x).1], (hφ01 x).2⟩)
    refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add h2 (h1.trans ?_))
    gcongr
    · simp
    · exact hAB x hx

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] in
/-- An invariant cut-off between two times. -/
private theorem exists_timeCutoff (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hτg : ∀ (g : G) x, τ (g • x) = τ x) {a b : ℝ} (hab : a < b) : ∃ χ : M → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ χ ∧ (∀ (g : G) x, χ (g • x) = χ x) ∧ tsupport χ ⊆ {x | a < τ x} ∧
        ∀ x, b ≤ τ x → χ x = 1 := by
  have hd : 0 < (b - a) / 2 := by linarith
  refine ⟨fun x => Real.smoothTransition ((τ x - (a + b) / 2) / ((b - a) / 2)),
    (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)).comp_contMDiff hτ,
    fun g x => by simp only [hτg], (closure_minimal (fun x hx => ?_)
      (isClosed_le continuous_const hτ.continuous)).trans fun x (hx : (a + b) / 2 ≤ τ x) => ?_,
    fun x hx => Real.smoothTransition.one_of_one_le ?_⟩
  · by_contra h1
    have h2 : τ x < (a + b) / 2 := not_le.1 h1
    exact hx (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le))
  · show a < τ x
    linarith
  · rw [one_le_div hd]
    linarith

omit [BoundarylessManifold I M] in
/-- **A perturbation which is local in time** only depends on the class of the connection far
out. -/
theorem toFun_eq_of_gaugeTransform (hP : P.IsLocalOver fun x => max 0 (τ x))
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hτg : ∀ (g : G) x, τ (g • x) = τ x) {a : ℝ} (ha : 0 ≤ a)
    {A A' : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) (hA' : IsConnection I q A')
    {u : M → ℍ[ℝ]} (hu : IsTwisted q u) (h : ∀ x, a < τ x →
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧ ‖u x‖ = 1 ∧ ∀ i, A' i x = gaugeTransform e u A i x)
    {x : M} (hx : a < τ x) (i : Fin 3) :
    P.toFun A' i x = (u x)⁻¹ * P.toFun A i x * u x := by
  obtain ⟨χ, hχ, hχg, hχO, hχ1⟩ := exists_timeCutoff (G := G) hτ hτg (b := (a + τ x) / 2)
    (show a < (a + τ x) / 2 by linarith)
  have hu0 : ∀ y, a < τ y → u y ≠ 0 := fun y hy =>
    norm_ne_zero_iff.1 ((h y hy).2.1 ▸ one_ne_zero)
  set f : M → ℍ[ℝ] := fun y => χ y • u y
  have hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f := contMDiff_of_tsupport fun y hy =>
    (hχ y).smul (h y (hχO (tsupport_smul_subset_left _ _ hy))).1
  have hft : IsTwisted q f := fun g y => by
    show χ (g • y) • u (g • y) = q g * (χ y • u y) * (q g)⁻¹
    rw [hχg, hu, mul_smul_comm, smul_mul_assoc]
  have h1 := P.formSize_mul_sub_le x hA hA' hf hft
  have h2 : P.majorant.toFun (formSize fun i y => frameDeriv e i f y + A i y * f y - f y * A' i y)
      x = 0 := by
    refine hP.majorant_eq_zero (a := fun i y => frameDeriv e i f y + A i y * f y - f y * A' i y)
      fun y hy i => ?_
    have hyx : τ y = τ x := by
      have hx0 : 0 < τ x := ha.trans_lt hx
      have hy' : max 0 (τ y) = max 0 (τ x) := hy
      rw [max_eq_right hx0.le] at hy'
      rcases le_total (τ y) 0 with h0 | h0
      · rw [max_eq_left h0] at hy'
        exact absurd hy' hx0.ne
      · rwa [max_eq_right h0] at hy'
    have hya : a < τ y := hyx ▸ hx
    have h3 : f =ᶠ[𝓝 y] u := by
      filter_upwards [(isOpen_lt continuous_const hτ.continuous).mem_nhds
        (show (a + τ x) / 2 < τ y by linarith)] with z hz
      show χ z • u z = u z
      rw [hχ1 z (le_of_lt hz), one_smul]
    have h4 : frameDeriv e i f y = frameDeriv e i u y := by
      simp only [frameDeriv, h3.mfderiv_eq]
      rfl
    rw [h4, h3.eq_of_nhds, (h y hya).2.2]
    exact defect_gaugeTransform (hu0 y hya) i
  rw [h2, nonpos_iff_eq_zero] at h1
  have h3 := Finset.sum_eq_zero_iff.1 h1 i (Finset.mem_univ i)
  have h4 : f x = u x := by
    show χ x • u x = u x
    rw [hχ1 x (by linarith), one_smul]
  rw [enorm_eq_zero, sub_eq_zero, h4] at h3
  rw [mul_assoc, ← h3, ← mul_assoc, inv_mul_cancel₀ (hu0 x hx), one_mul]

variable [T2Space M]

/-- **Gauge transforms of solutions on an end**, extended to the manifold. -/
theorem exists_isConnection_eq_gaugeTransform (ht : IsTwist e q) (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hτg : ∀ (g : G) x, τ (g • x) = τ x) (hP : P.IsLocalOver fun x => max 0 (τ x)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) {u : M → ℍ[ℝ]} (hu : IsTwisted q u)
    (hus : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ u {x | a < τ x}) (hu1 : ∀ x, a < τ x → ‖u x‖ = 1)
    {X : Fin 4 → M → ℍ[ℝ]} (hX : IsConnection I q X)
    (hX0 : ∀ i x, a < τ x → selfDualCurvature he X i x + P.toFun X i x = 0) :
    ∃ B : Fin 4 → M → ℍ[ℝ], IsConnection I q B ∧
      (∀ i x, b ≤ τ x → B i x = gaugeTransform e u X i x) ∧
      ∀ i x, b < τ x → selfDualCurvature he B i x + P.toFun B i x = 0 := by
  have hO : IsOpen {x | a < τ x} := isOpen_lt continuous_const hτ.continuous
  obtain ⟨χ, hχ, hχg, hχO, hχ1⟩ := exists_timeCutoff (G := G) hτ hτg hab
  have hχO' : ∀ x, χ x ≠ 0 → a < τ x := fun x hx => hχO (subset_tsupport _ hx)
  have hud : ∀ x, a < τ x → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x := fun x hx =>
    hus.contMDiffAt (hO.mem_nhds hx)
  set B : Fin 4 → M → ℍ[ℝ] := fun i x => χ x • gaugeTransform e u X i x with hBd
  have hB : IsConnection I q B := fun i => by
    refine ⟨contMDiff_smul_gaugeTransform he hO hus hu1 hχ hχO (fun i => (hX i).1) i, fun x => ?_,
      fun g x => ?_⟩
    · by_cases hx : χ x = 0
      · simp [hBd, hx]
      · show (χ x • gaugeTransform e u X i x).re = 0
        rw [Quaternion.re_smul, re_gaugeTransform_of_contMDiffOn hO hus hu1 (hχO' x hx) i
          ((hX i).2.1 x), smul_zero]
    · by_cases hx : χ x = 0
      · simp [hBd, hx, hχg]
      · have h1 := ht.gaugeTransform_conj (x := x) (i := i) (f := u)
          ((hud x (hχO' x hx)).mdifferentiableAt (by simp)) (hX i).2.2 g
        have h2 : (fun y => q g * u (g⁻¹ • y) * (q g)⁻¹) = u := funext fun y => by
          rw [← hu, smul_inv_smul]
        rw [h2] at h1
        show χ (g • x) • gaugeTransform e u X i (g • x) = q g * (χ x • gaugeTransform e u X i x) * _
        rw [hχg, h1, mul_smul_comm, smul_mul_assoc]
  have hBu : ∀ i x, b ≤ τ x → B i x = gaugeTransform e u X i x := fun i x hx => by
    show χ x • gaugeTransform e u X i x = _
    rw [hχ1 x hx, one_smul]
  refine ⟨B, hB, hBu, fun i x hx => ?_⟩
  have hxa : a < τ x := hab.trans hx
  have h1 : ∀ k l, curvature he B k l x = (u x)⁻¹ * curvature he X k l x * u x := fun k l => by
    rw [← curvature_gaugeTransform_of_contMDiffOn he hO hus hu1 hxa (fun i => (hX i).1)]
    refine curvature_congr he (fun i => ?_) k l
    filter_upwards [(isOpen_lt continuous_const hτ.continuous).mem_nhds hx] with z hz
      using hBu i z (le_of_lt hz)
  have h2 := toFun_eq_of_gaugeTransform hP hτ hτg (ha.trans hab.le) hX hB hu
    (fun y hy => ⟨hud y (hab.trans hy), hu1 y (hab.trans hy), fun i => hBu i y hy.le⟩) hx i
  have h3 : selfDualCurvature he B i x = (u x)⁻¹ * selfDualCurvature he X i x * u x := by
    simp only [selfDualCurvature, selfDual, h1, mul_add, add_mul]
  rw [h2, h3, ← add_mul, ← mul_add, hX0 i x hxa, mul_zero, zero_mul]

section Cut

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction G N]
  {f : Fin 3 → (y : N) → TangentSpace J y}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **Cutting at a quiet place of a product end.**  Let the solution `A` be close to the solution
`X` for a while, up to a gauge transformation.  Then `A` can be replaced by a transform of `X` from
there on, by a gauge transformation which does not depend on the time. -/
theorem IsProductEnd.exists_quietCut (h : IsProductEnd G f e τ R j) (hs : IsNeckTimeFunction G e τ)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) {P : Perturbation (I := I) e q}
    (hP : P.IsLocalOver fun x => max 0 (τ x)) {X : Fin 4 → M → ℍ[ℝ]} (hX : IsConnection I q X)
    (hX0 : ∀ i x, 0 < τ x → selfDualCurvature he X i x + P.toFun X i x = 0)
    {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) {c : ℝ}
    (hA0 : ∀ i x, τ x < c + 1 → selfDualCurvature he A i x + P.toFun A i x = 0)
    {w : M → ℍ[ℝ]} (hw : IsTwisted q w) (hc : 1 ≤ c) {ε : ℝ≥0} (hε : ε ≤ 1)
    (hwA : ∀ x, τ x ∈ Ioo (c - 1) (c + 1) → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ‖w x‖ = 1 ∧
      ‖toForm (gaugeTransform e w A - X) x‖ ≤ ε) :
    ∃ (A' : Fin 4 → M → ℍ[ℝ]) (v : N → ℍ[ℝ]), IsConnection I q A' ∧ v ∈ gaugeGroup J q ∧
      (∀ i x, τ x ≤ c → A' i x = A i x) ∧
      (∀ i x, c + 1 ≤ τ x → A' i x = gaugeTransform e (fun x => v (j.symm x).2) X i x) ∧
      (∀ x, τ x ∉ Icc c (c + 1) → selfDualForm (selfDualCurvature he A' + P.toFun A') x = 0) ∧
      ∀ x, ‖selfDualForm (selfDualCurvature he A' + P.toFun A') x‖ ≤
        (60 + 8 * P.majorant.bound) * ε := by
  obtain ⟨u, v, hut, hv, hus, hu1, huw, huv⟩ := h.exists_heldGauge hs.contMDiff hs.smul ht.ne_zero
    hw hc fun x hx => ⟨(hwA x hx).1, (hwA x hx).2.1⟩
  have hO : IsOpen {x | c - 1 < τ x} := isOpen_lt continuous_const hs.contMDiff.continuous
  have hu0 : ∀ x, c - 1 < τ x → u x ≠ 0 := fun x hx => norm_ne_zero_iff.1 (by simp [hu1 x hx])
  obtain ⟨B, hB, hBX, hB0⟩ := exists_isConnection_eq_gaugeTransform (he := he) ht hs.contMDiff
    hs.smul hP (a := c - 1) (b := c - 1 / 4) (sub_nonneg.2 hc) (by linarith) hut.inv
    (fun x hx => (contMDiffAt_inv (hus.contMDiffAt (hO.mem_nhds hx)) (hu0 x hx)).contMDiffWithinAt)
    (fun x hx => by rw [norm_inv, hu1 x hx, inv_one]) hX
    fun i x hx => hX0 i x ((sub_nonneg.2 hc).trans_lt hx)
  have hAB : ∀ x, τ x ∈ Icc c (c + 1 / 2) → ‖toForm (A - B) x‖ ≤ ε := fun x hx => by
    have h1 : c - 1 < τ x := by linarith [hx.1]
    have h2 : u =ᶠ[𝓝 x] w := by
      filter_upwards [(isOpen_lt hs.contMDiff.continuous continuous_const).mem_nhds
        (show τ x < c + 3 / 4 by linarith [hx.2])] with y hy using huw y (le_of_lt hy)
    have h3 : toForm (gaugeTransform e u A - X) x = toForm (gaugeTransform e w A - X) x := by
      ext i : 1
      exact congrArg (· - X i x) (gaugeTransform_congr h2 i)
    rw [norm_toForm_sub_of_eq_gaugeTransform_inv ((hus.contMDiffAt
      (hO.mem_nhds h1)).mdifferentiableAt (by simp)) (hu1 x h1)
      fun i => hBX i x (by linarith [hx.1]), h3]
    exact (hwA x ⟨h1, by linarith [hx.2]⟩).2.2
  obtain ⟨φ, -, hφ1, hφ0, hA', h1, h2, h3, -⟩ := exists_interpolate ht hs.contMDiff hs.smul
    (fun i x _ => hs.abs_frameDeriv_le i x) hP hA hB hc (fun i x hx => hA0 i x hx.2)
    (fun i x hx => hB0 i x (by linarith)) hAB
  have h4 : ∀ x, τ x ∉ Icc c (c + 1 / 2) → selfDualForm (selfDualCurvature he (interpolate φ B A) +
      P.toFun (interpolate φ B A)) x = 0 := fun x hx => by
    ext i : 1
    refine Fin.cases rfl (fun i => ?_) i
    rcases lt_or_ge (τ x) c with h | h
    · exact (h1 i x h).trans (hA0 i x (by linarith))
    · exact h2 i x (not_le.1 fun h' => hx ⟨h, h'⟩)
  refine ⟨_, fun y => (v y)⁻¹, hA', inv_mem_gaugeGroup hv,
    fun i x hx => interpolate_eq_left (hφ1 x hx) i, fun i x hx => ?_,
    fun x hx => h4 x fun h => hx ⟨h.1, by linarith [h.2]⟩, fun x => ?_⟩
  · have h4 : (fun y => (u y)⁻¹) =ᶠ[𝓝 x] fun y => (v (j.symm y).2)⁻¹ := by
      filter_upwards [(isOpen_lt continuous_const hs.contMDiff.continuous).mem_nhds
        (show c + 7 / 8 < τ x by linarith)] with y hy
      rw [huv y (le_of_lt hy)]
    rw [interpolate_eq_right (hφ0 x (by linarith)), hBX i x (by linarith), gaugeTransform_congr h4]
  · rcases lt_or_ge (τ x) c with h | h
    · rw [h4 x fun h' => h.not_ge h'.1, norm_zero]
      positivity
    · refine (h3 x h).trans ?_
      gcongr
      have h5 : (ε : ℝ) ≤ 1 := hε
      linarith

end Cut

end FurtherProofs.PropertyP
