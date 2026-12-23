/-
The perturbed equation of anti-self-duality for connections which are cut off near an orbit.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Cut
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.HoleGauge

/-!
# Perturbations and connections which are cut off

If a connection is cut off near an orbit, then the term of a perturbation changes by a small amount:
the gauge, cut off a little farther from the orbit, carries the old connection to the new one up to
the derivative of the cut-off.

## Main results

* `FurtherProofs.PropertyP.exists_eLpNorm_perturbed_cutTransform_le`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Metric MeasureTheory Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

open Local

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {p : E₄ → M} {r : M → E₄} {R θ ρ : ℝ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] in
/-- The derivatives of a function along the frame are bounded by those in an adapted chart. -/
theorem IsFrameChart.sum_abs_frameDeriv_le (h : IsFrameChart he p r R θ) (hθ : θ ≤ 1 / 8) {y : E₄}
    (hy : y ∈ ball 0 R) {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f (p y)) :
    ∑ i, |frameDeriv e i f (p y)| ≤ 8 * ‖fderiv ℝ (f ∘ p) y‖ := by
  have hp : MDifferentiableAt 𝓘(ℝ, E₄) I p y :=
    (h.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp)
  have h1 (j : Fin 4) : fderiv ℝ (f ∘ p) y (EuclideanSpace.single j 1) =
      ∑ i, frameCoeff he p y i j • frameDeriv e i f (p y) := by
    have h2 := mfderiv_comp y hf hp
    rw [mfderiv_eq_fderiv] at h2
    refine (DFunLike.congr_fun h2 _).trans ?_
    refine (congrArg (mfderiv I 𝓘(ℝ) f (p y)) (eq_sum_coeff he _)).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have h2 (j : Fin 4) : |frameDeriv e j f (p y)| ≤ ‖fderiv ℝ (f ∘ p) y‖ +
      1 / 8 * ∑ i, |frameDeriv e i f (p y)| := by
    have h3 := norm_sum_smul_sub_le (c := fun i => frameCoeff he p y i j) (k := j)
      (fun i => by simpa only [Matrix.one_apply] using h.abs_sub_le y hy i j)
      fun i => frameDeriv e i f (p y)
    rw [← h1] at h3
    have h4 := (fderiv ℝ (f ∘ p) y).le_opNorm (EuclideanSpace.single j 1)
    rw [PiLp.norm_single, norm_one, mul_one] at h4
    have h5 := norm_le_norm_add_norm_sub (fderiv ℝ (f ∘ p) y (EuclideanSpace.single j 1))
      (frameDeriv e j f (p y))
    have h6 := mul_le_mul_of_nonneg_right hθ (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      norm_nonneg (frameDeriv e i f (p y)))
    simp only [Real.norm_eq_abs] at h3 h4 h5 h6 ⊢
    linarith
  have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h2 j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  push_cast at h3
  linarith

variable (I M) in
omit [FiniteDimensional ℝ E] in
/-- **Cut-offs with bounded derivatives** near an orbit. -/
theorem exists_invariant_cutoff [T2Space M] : ∃ C : ℝ, 0 < C ∧
    ∀ {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {p : E₄ → M}
      {r : M → E₄} {R θ ρ : ℝ} {G : Type*} [Group G] [MulAction G M] [Finite G] {q : G → ℍ[ℝ]},
    IsFrameChart he p r R θ → θ ≤ 1 / 8 → IsTwist e q →
    (∀ g : G, ∀ y ∈ p '' ball 0 R, g • y ∈ p '' ball 0 R → g = 1) → 0 < ρ → 2 * ρ < R →
    ∃ Y : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ Y ∧ (∀ (g : G) x, Y (g • x) = Y x) ∧
      (∀ y, ‖y‖ ≤ ρ → Y (p y) = 0) ∧
      (∀ x, (∀ g : G, g • x ∉ p '' ball 0 (2 * ρ)) → Y x = 1 ∧ ∀ i, frameDeriv e i Y x = 0) ∧
      ∀ x, ∑ i, |frameDeriv e i Y x| ≤ C / ρ := by
  let b : ContDiffBump (0 : E₄) := ⟨1, 3 / 2, by norm_num, by norm_num⟩
  obtain ⟨K, hK⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (b.contDiff.continuous_fderiv one_ne_zero)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ⟨8 * (K + 1), by positivity, ?_⟩
  intro e he p r R θ ρ G _ _ _ q hp hθ ht hV hρ hρR
  set χ : E₄ → ℝ := fun y => 1 - b (ρ⁻¹ • y) with hχ
  have hχs : ContDiff ℝ ∞ χ := contDiff_const.sub (b.contDiff.comp (contDiff_const_smul ρ⁻¹))
  have hn (y : E₄) : ‖ρ⁻¹ • y‖ = ‖y‖ / ρ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_eq_div]
  obtain ⟨Y, hY, hYs, hYp, hY1⟩ := hp.exists_invariant_extension ht hV (ρ := 3 / 2 * ρ)
    (by linarith) hχs fun y hy => by
      rw [hχ]
      beta_reduce
      rw [b.zero_of_le_dist (by rwa [dist_zero_right, hn, le_div_iff₀ hρ]), sub_zero]
  have hone (x : M) (hx : ∀ g : G, g • x ∉ p '' ball 0 (2 * ρ)) :
      Y x = 1 ∧ ∀ i, frameDeriv e i Y x = 0 := by
    have h1 : Y =ᶠ[𝓝 x] fun _ => 1 :=
      (hp.eventually_smul_notMem ht (ρ := 3 / 2 * ρ) (by linarith) fun g hg =>
        hx g (image_mono (closedBall_subset_ball (by linarith)) hg)).mono fun z hz =>
          hY1 z fun g hg => hz g (image_mono ball_subset_closedBall hg)
    refine ⟨h1.eq_of_nhds, fun i => ?_⟩
    rw [← frameDeriv_fun_const e i (1 : ℝ) x]
    simp only [frameDeriv, h1.mfderiv_eq]
    rfl
  refine ⟨Y, hY, hYs, fun y hy => ?_, hone, fun x => ?_⟩
  · rw [hYp y (mem_ball_zero_iff.2 (by linarith)), hχ]
    beta_reduce
    rw [b.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff, hn, div_le_one hρ]), sub_self]
  · by_cases hx : ∃ g : G, g • x ∈ p '' ball 0 (2 * ρ)
    · obtain ⟨g, y, hy, hyx⟩ := hx
      have hyR : y ∈ ball (0 : E₄) R := ball_subset_ball hρR.le hy
      have h1 (i : Fin 4) : frameDeriv e i Y x = frameDeriv e i Y (p y) := by
        have h2 := (ht.isFrameIdentification g).frameDeriv_comp (x := x) (mem_univ _) i (f := Y)
          (hY.mdifferentiable (by simp) _)
        rw [hyx]
        exact (congrArg (frameDeriv e i · x) (funext fun z => hYs g z)).symm.trans h2
      have h2 : Y ∘ p =ᶠ[𝓝 y] χ := by
        filter_upwards [isOpen_ball.mem_nhds hyR] with z hz using hYp z hz
      have h3 : ‖fderiv ℝ χ y‖ ≤ K / ρ := by
        rw [hχ, fderiv_const_sub, norm_neg, fderiv_comp_smul, norm_smul, norm_inv,
          Real.norm_of_nonneg hρ.le, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hK _) (by positivity)
      simp only [h1]
      refine (hp.sum_abs_frameDeriv_le hθ hyR (hY.mdifferentiable (by simp) _)).trans ?_
      rw [h2.fderiv_eq, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by norm_num)
      gcongr
      linarith
    · push Not at hx
      simp only [(hone x hx).2, abs_zero, Finset.sum_const_zero]
      positivity

section Defect

variable {X Y : M → ℝ} {V : M → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The gauge, cut off by `Y`, carries the old connection to the new one up to the derivative of
`Y`. -/
theorem IsHoleGauge.formSize_defect_le (h : IsHoleGauge I p ρ q X V)
    (hY : ContMDiff I 𝓘(ℝ) ∞ Y) (hYs : ∀ (g : G) x, Y (g • x) = Y x)
    (hY0 : ∀ y, ‖y‖ ≤ ρ → Y (p y) = 0) {x : M}
    (hx : (∃ g : G, g • x = p 0) → Y =ᶠ[𝓝 x] fun _ => 0) :
    formSize (defect e A (cutTransform e X V A) fun y => Y y • V y) x ≤
      ENNReal.ofReal (∑ i, |frameDeriv e i Y x|) := by
  rw [formSize, ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hx0 : ∃ g : G, g • x = p 0
  · have h1 : (fun y => Y y • V y) =ᶠ[𝓝 x] fun _ => (0 : ℍ[ℝ]) :=
      (hx hx0).mono fun y hy => by simp only [hy, zero_smul]
    have h2 : frameDeriv e i (fun y => Y y • V y) x = 0 := by
      rw [← frameDeriv_fun_const e i (0 : ℍ[ℝ]) x]
      simp only [frameDeriv, h1.mfderiv_eq]
      rfl
    rw [defect, h2, h1.eq_of_nhds]
    simp
  · push Not at hx0
    obtain ⟨h1, h2⟩ := h.contMDiffAt x hx0
    have h3 : Y x • defect e A (cutTransform e X V A) V i x = 0 := by
      by_cases h0 : Y x = 0
      · rw [h0, zero_smul]
      · have h4 : X x = 1 := h.eq_one x fun g ⟨y, hy, hyx⟩ =>
          h0 (by rw [← hYs g x, ← hyx, hY0 y (mem_ball_zero_iff.1 hy).le])
        have h5 : cutTransform e X V A i x = gaugeTransform e V A i x := by
          rw [cutTransform, h4, one_smul]
        rw [defect, h5, ← defect, defect_gaugeTransform (norm_ne_zero_iff.1 (by simp [h2])),
          smul_zero]
    rw [defect_smul (hY.mdifferentiable (by simp) x) (h1.mdifferentiableAt (by simp)), h3, zero_add,
      norm_smul, h2, mul_one, Real.norm_eq_abs]

end Defect

section Pointwise

variable {X Y : M → ℝ} {V : M → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] in
/-- The self-dual curvature of the new connection. -/
theorem selfDualCurvature_cutTransform (i : Fin 3) (x : M) :
    selfDualCurvature he (cutTransform e X V A) i x =
      X x • ((V x)⁻¹ * selfDualCurvature he A i x * V x) +
        selfDual (fun j k => cutError he X V A j k x) i := by
  simp only [selfDualCurvature, selfDual, cutError, mul_add, add_mul, smul_add]
  abel

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Conjugation by unit quaternions does not change the norm of a form. -/
theorem norm_selfDualForm_conj {x : M} (hV : ‖V x‖ = 1) (f : Fin 3 → M → ℍ[ℝ]) :
    ‖selfDualForm (fun i x => (V x)⁻¹ * f i x * V x) x‖ = ‖selfDualForm f x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp [selfDualForm, Fin.sum_univ_succ, hV]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The norm of the self-dual part of a two-form, from those of its components. -/
theorem eLpNorm_formSize_selfDual_le [MeasurableSpace M] {μ : Measure M} {k δ : ℝ≥0∞} (hk : 1 ≤ k)
    {c : Fin 4 → Fin 4 → M → ℍ[ℝ]} (hc : ∀ i j, AEStronglyMeasurable (c i j) μ)
    (hδ : ∀ i j, eLpNorm (c i j) k μ ≤ δ) :
    eLpNorm (formSize fun i x => selfDual (fun j l => c j l x) i) k μ ≤ 6 * δ := by
  have h1 (i j i' j' : Fin 4) : eLpNorm (c i j + c i' j') k μ ≤ 2 * δ := by
    rw [two_mul]
    exact (eLpNorm_add_le (hc _ _) (hc _ _) hk).trans (add_le_add (hδ _ _) (hδ _ _))
  have h2 : formSize (fun i x => selfDual (fun j l => c j l x) i) =
      ∑ i : Fin 3, fun x => ‖(c 0 i.succ + c (i + 1).succ (i + 2).succ) x‖ₑ := by
    ext x
    rw [Finset.sum_apply]
    rfl
  rw [h2]
  refine (eLpNorm_sum_le (fun i _ => ((hc _ _).add (hc _ _)).enorm.aestronglyMeasurable)
    hk).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (2 * δ) fun i _ => ?_).trans_eq ?_
  · rw [eLpNorm_enorm]
    exact h1 _ _ _ _
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    norm_num

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The perturbed equation for the new connection near the orbit. -/
theorem IsHoleGauge.enorm_perturbed_le_of_norm_le (h : IsHoleGauge I p ρ q X V) (hρ : 0 < ρ)
    (hA : IsConnection I q (cutTransform e X V A)) {L : ℝ} (hL0 : 0 ≤ L) {x : M}
    (hL : X x ≠ 0 → ∀ i, ‖selfDualCurvature he A i x‖ ≤ L) (P : Perturbation (I := I) e q) :
    ‖selfDualForm (selfDualCurvature he (cutTransform e X V A) +
        P.toFun (cutTransform e X V A)) x‖ₑ ≤
      formSize (fun i x => selfDual (fun j k => cutError he X V A j k x) i) x +
        ENNReal.ofReal (3 * L + P.bound) := by
  set A' := cutTransform e X V A with hA'
  set D : Fin 3 → M → ℍ[ℝ] := fun i x => selfDual (fun j k => cutError he X V A j k x) i with hD
  have h4 (i : Fin 3) : ‖(selfDualCurvature he A' + P.toFun A') i x‖ₑ ≤
      ENNReal.ofReal L + ‖D i x‖ₑ + ‖P.toFun A' i x‖ₑ := by
    rw [Pi.add_apply, Pi.add_apply, hA', selfDualCurvature_cutTransform]
    refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add ?_ le_rfl))
      le_rfl)
    rw [← ofReal_norm, h.norm_smul_conj hρ]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx : X x = 0
    · rwa [hx, zero_mul]
    · exact (mul_le_of_le_one_left (norm_nonneg _) (h.mem_Icc x).2).trans (hL hx i)
  have h5 : ENNReal.ofReal (3 * L + P.bound) = 3 * ENNReal.ofReal L + P.bound := by
    rw [ENNReal.ofReal_add (by positivity) P.bound.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_mul zero_le_three, ENNReal.ofReal_ofNat]
  have h6 : ∑ i, (ENNReal.ofReal L + ‖D i x‖ₑ + ‖P.toFun A' i x‖ₑ) =
      formSize D x + (3 * ENNReal.ofReal L + formSize (P.toFun A') x) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, formSize, formSize]
    ring
  refine (enorm_selfDualForm_le _ x).trans ((Finset.sum_le_sum fun i _ => h4 i).trans ?_)
  rw [h5, h6]
  exact add_le_add_right (add_le_add_right (P.formSize_le x hA) _) _

/-- The perturbed equation for the new connection away from the orbit. -/
theorem IsHoleGauge.enorm_perturbed_le_of_eq_one {x : M} (hX : X x = 1) (hV : ‖V x‖ = 1)
    (hY : Y x = 1) (P : Perturbation (I := I) e q) :
    ‖selfDualForm (selfDualCurvature he (cutTransform e X V A) +
        P.toFun (cutTransform e X V A)) x‖ₑ ≤
      ‖selfDualForm (selfDualCurvature he A + P.toFun A) x‖ₑ +
        formSize (fun i y => Y y • V y * P.toFun (cutTransform e X V A) i y -
          P.toFun A i y * Y y • V y) x +
        formSize (fun i x => selfDual (fun j k => cutError he X V A j k x) i) x := by
  set A' := cutTransform e X V A with hA'
  set D : Fin 3 → M → ℍ[ℝ] := fun i x => selfDual (fun j k => cutError he X V A j k x) i with hD
  have hV0 : V x ≠ 0 := norm_ne_zero_iff.1 (by simp [hV])
  have h2 : selfDualForm (selfDualCurvature he A' + P.toFun A') x =
      selfDualForm (fun i x => (V x)⁻¹ * (selfDualCurvature he A + P.toFun A) i x * V x) x +
        selfDualForm (fun i x => (V x)⁻¹ * (V x * P.toFun A' i x - P.toFun A i x * V x)) x +
          selfDualForm D x := by
    rw [← selfDualForm_add, ← selfDualForm_add]
    refine congrArg (WithLp.toLp 2) (congrArg (Fin.cons 0) (funext fun i => ?_))
    simp only [Pi.add_apply, hA', selfDualCurvature_cutTransform, hX, one_smul, mul_sub, hD]
    rw [← mul_assoc (V x)⁻¹ (V x), inv_mul_cancel₀ hV0, one_mul]
    noncomm_ring
  have h4 : formSize (fun i x => (V x)⁻¹ * (V x * P.toFun A' i x - P.toFun A i x * V x)) x =
      formSize (fun i y => Y y • V y * P.toFun A' i y - P.toFun A i y * Y y • V y) x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [hY, one_smul, ← ofReal_norm, ← ofReal_norm, norm_mul, norm_inv, hV, inv_one, one_mul]
  rw [h2, ← h4]
  refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans
    (add_le_add ?_ (enorm_selfDualForm_le _ x))) (enorm_selfDualForm_le _ x))
  rw [← ofReal_norm, norm_selfDualForm_conj hV, ofReal_norm]

end Pointwise

/-- The norm of a constant on a ball. -/
theorem exists_eLpNorm_const_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ {ρ : ℝ} {k : ℝ≥0∞}, 0 < ρ → 1 ≤ k → k ≠ ⊤ →
    ∀ a : ℝ, eLpNorm (fun _ : E₄ => a) k (volume.restrict (ball 0 (2 * ρ))) ≤
      ENNReal.ofReal (C * |a| * ρ ^ (4 / k.toReal)) := by
  set C := (volume (ball (0 : E₄) 2)).toReal + 1 with hC
  have hC1 : 1 ≤ C := le_add_of_nonneg_left ENNReal.toReal_nonneg
  refine ⟨C, hC1, fun {ρ k} hρ hk hk' a => ?_⟩
  have h1 := eLpNorm_le_of_rescale (f := fun _ : E₄ => a) (g := fun _ => (1 : ℝ)) (c := 0) (k := a)
    (r := 2) hρ (fun y _ => by simp) k
  rw [mul_comm ρ 2] at h1
  have h2 : eLpNorm (fun _ : E₄ => (1 : ℝ)) k (volume.restrict (ball 0 2)) ≤ ENNReal.ofReal C := by
    have hk0 : 1 ≤ k.toReal := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono hk' hk
    rw [eLpNorm_const' _ (one_pos.trans_le hk).ne' hk', enorm_one, one_mul,
      Measure.restrict_apply_univ]
    calc volume (ball (0 : E₄) 2) ^ (1 / k.toReal) ≤ ENNReal.ofReal C ^ (1 / k.toReal) := by
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          rw [← ENNReal.ofReal_toReal
            (measure_ball_lt_top (μ := volume) (x := (0 : E₄)) (r := 2)).ne]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal C ^ (1 : ℝ) := by
          refine ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hC1) ?_
          exact div_le_one_of_le₀ hk0 (by positivity)
      _ = _ := ENNReal.rpow_one _
  refine (h1.trans (mul_le_mul_right (mul_le_mul_right h2 _) _)).trans_eq ?_
  rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

variable [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [Fintype G]

/-- The norm of a constant on the translates of a part of a ball in a chart. -/
theorem exists_eLpNorm_const_translates_le [BoundarylessManifold I M] : ∃ C : ℝ, 0 < C ∧
    ∀ {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {p : E₄ → M}
      {r : M → E₄} {R θ ρ : ℝ} {q : G → ℍ[ℝ]} {k : ℝ≥0∞} {S : Set E₄}, IsFrameChart he p r R θ →
    IsTwist e q → 0 < ρ → 2 * ρ < R → 1 ≤ k → k ≠ ⊤ → MeasurableSet S → S ⊆ ball 0 (2 * ρ) →
    MeasurableSet (p '' S) → ∀ a : ℝ,
      eLpNorm ((⋃ g : G, (fun x => g • x) '' (p '' S)).indicator fun _ => a) k (frameVolume e) ≤
        ENNReal.ofReal (C * |a| * ρ ^ (4 / k.toReal)) := by
  obtain ⟨C, hC, hCle⟩ := exists_eLpNorm_const_le
  have hG : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨Fintype.card G * (2 * C), by positivity, ?_⟩
  intro e he p r R θ ρ q k S hp ht hρ hρR hk hk' hS hSρ hpS a
  have hT : MeasurableSet (⋃ g : G, (fun x => g • x) '' (p '' S)) :=
    .iUnion fun g => (ht.homeomorph g).measurableEmbedding.measurableSet_image.2 hpS
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hT]
  refine (ht.eLpNorm_iUnion_smul_le hpS (fun _ _ _ => rfl) hk hk').trans ?_
  refine (mul_le_mul_right ((hp.eLpNorm_image_le hS (hSρ.trans (ball_subset_ball hρR.le)) hk
    aestronglyMeasurable_const).trans (mul_le_mul_right ((eLpNorm_mono_measure _
      (Measure.restrict_mono_set _ hSρ)).trans (hCle hρ hk hk' a)) _)) _).trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

variable [T2Space M] {σ : ℝ} {X Y : M → ℝ} {V : M → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]}

/-- The perturbed equation for the new connection at every point. -/
theorem IsHoleGauge.enorm_perturbed_le (h : IsHoleGauge I p ρ q X V) (ht : IsTwist e q)
    (hp : IsFrameChart he p r R θ) (hρ : 0 < ρ) (hσ : 2 * ρ ≤ σ) (hA : IsConnection I q A) {L : ℝ}
    (hL0 : 0 ≤ L)
    (hL : ∀ y, ρ / 2 < ‖y‖ → ‖y‖ ≤ σ → ∀ i, ‖selfDualCurvature he A i (p y)‖ ≤ L)
    (hY : ∀ x, (∀ g : G, g • x ∉ p '' ball 0 (2 * ρ)) → Y x = 1) (P : Perturbation (I := I) e q)
    {Z : Set M} (hZ : Z = ⋃ g : G, (fun x => g • x) '' (p '' closedBall 0 σ)) (x : M) :
    ‖selfDualForm (selfDualCurvature he (cutTransform e X V A) +
        P.toFun (cutTransform e X V A)) x‖ₑ ≤
      ‖Zᶜ.indicator (selfDualForm (selfDualCurvature he A + P.toFun A)) x‖ₑ +
        (formSize (fun i y => Y y • V y * P.toFun (cutTransform e X V A) i y -
          P.toFun A i y * Y y • V y) x +
        formSize (fun i x => selfDual (fun j k => cutError he X V A j k x) i) x +
        ‖Z.indicator (fun _ => 3 * L + P.bound) x‖ₑ) := by
  by_cases hx : x ∈ Z
  · have h1 := hx
    rw [hZ] at h1
    obtain ⟨g, _, ⟨y, hy, rfl⟩, rfl⟩ := mem_iUnion.1 h1
    beta_reduce at hx ⊢
    have h3 (hX : X (g • p y) ≠ 0) (i : Fin 3) : ‖selfDualCurvature he A i (g • p y)‖ ≤ L := by
      have h4 : IsTwisted q (selfDualCurvature he A i) :=
        (hA.isTwisted_curvature ht _ _).add (hA.isTwisted_curvature ht _ _)
      rw [h4]
      have h5 := hL y (not_le.1 fun hy => hX (by rw [h.smul, h.eq_zero y hy]))
        (mem_closedBall_zero_iff.1 hy) i
      simpa [ht.norm_eq_one g] using h5
    refine (h.enorm_perturbed_le_of_norm_le hρ (h.isConnection ht hp hρ hA) hL0 h3 P).trans ?_
    rw [indicator_of_mem hx, Real.enorm_of_nonneg (by positivity)]
    exact le_add_left (add_le_add_left le_add_self _)
  · have h1 (g : G) : g • x ∉ p '' ball 0 (2 * ρ) := fun hg => hx (by
      rw [hZ]
      exact mem_iUnion.2 ⟨g⁻¹, _, image_mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall hσ)) hg, inv_smul_smul g x⟩)
    rw [indicator_of_mem hx, ← add_assoc, ← add_assoc]
    exact le_add_right (IsHoleGauge.enorm_perturbed_le_of_eq_one
      (h.eq_one x fun g hg => h1 g (image_mono (ball_subset_ball (by linarith)) hg))
      (h.contMDiffAt x fun g hg =>
        h1 g (hg ▸ mem_image_of_mem p (mem_ball_self (by positivity)))).2 (hY x h1) P)

/-- **The perturbed equation for the new connection** holds up to a small error near the orbit, and
away from it if it holds for the old one. -/
theorem exists_eLpNorm_perturbed_cutTransform_le [BoundarylessManifold I M] : ∃ C : ℝ, 0 < C ∧
    ∀ {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {p : E₄ → M}
      {r : M → E₄} {R θ ρ σ L : ℝ} {q : G → ℍ[ℝ]} {X : M → ℝ} {V : M → ℍ[ℝ]}
      {A : Fin 4 → M → ℍ[ℝ]} {k δ : ℝ≥0∞}, IsFrameChart he p r R θ → θ ≤ 1 / 8 → IsTwist e q →
    (∀ g : G, ∀ y ∈ p '' ball 0 R, g • y ∈ p '' ball 0 R → g = 1) → 0 < ρ → 2 * ρ ≤ σ →
    2 * σ < R → IsHoleGauge I p ρ q X V → IsConnection I q A → 0 ≤ L →
    (∀ y, ρ / 2 < ‖y‖ → ‖y‖ ≤ σ → ∀ i, ‖selfDualCurvature he A i (p y)‖ ≤ L) → 1 ≤ k → k ≠ ⊤ →
    (∀ i j, eLpNorm (cutError he X V A i j) k (frameVolume e) ≤ δ) →
    ∀ (P : Perturbation (I := I) e q) (S : Set M),
      eLpNorm (selfDualForm (selfDualCurvature he (cutTransform e X V A) +
        P.toFun (cutTransform e X V A))) k ((frameVolume e).restrict S) ≤
      eLpNorm (selfDualForm (selfDualCurvature he A + P.toFun A)) k ((frameVolume e).restrict
        (S \ ⋃ g : G, (fun x => g • x) '' (p '' closedBall 0 σ))) + (6 * δ +
          ENNReal.ofReal (C * (P.majorant.bound * ρ ^ (4 / k.toReal - 1) +
            (3 * L + P.bound) * σ ^ (4 / k.toReal)))) := by
  obtain ⟨C₁, hC₁, hcut⟩ := exists_invariant_cutoff I M
  obtain ⟨C₂, hC₂, hconst⟩ := exists_eLpNorm_const_translates_le (I := I) (M := M) (G := G)
  refine ⟨C₂ * (C₁ + 1), by positivity, ?_⟩
  intro e he p r R θ ρ σ L q X V A k δ hp hθ ht hV hρ hσ hσR h hA hL0 hL hk hk' hδ P S
  have hρR : 2 * ρ < R := by linarith
  have hσ0 : 0 < σ := by linarith
  obtain ⟨Y, hY, hYs, hY0, hY1, hYd⟩ := hcut hp hθ ht hV hρ hρR
  have hA' := h.isConnection ht hp hρ hA
  have hpl := h.enorm_perturbed_le ht hp hρ hσ hA hL0 hL (fun x hx => (hY1 x hx).1) P rfl
  set A' := cutTransform e X V A
  set T : Set M := ⋃ g : G, (fun x => g • x) '' (p '' ball 0 (2 * ρ)) with hT
  set Z : Set M := ⋃ g : G, (fun x => g • x) '' (p '' closedBall 0 σ) with hZ
  set f : M → ℍ[ℝ] := fun y => Y y • V y with hf
  have hYo (x : M) (hx : ∃ g : G, g • x = p 0) : Y =ᶠ[𝓝 x] fun _ => 0 := by
    obtain ⟨g, hg⟩ := hx
    exact (hp.eventually_exists_eq_smul ht hρ hg).mono fun z ⟨y, hy, hyz⟩ => by
      rw [← hYs g z, ← hyz, hY0 y hy.le]
  have hfs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f := fun x => by
    by_cases hx : ∃ g : G, g • x = p 0
    · exact contMDiffAt_const (c := (0 : ℍ[ℝ])) |>.congr_of_eventuallyEq
        ((hYo x hx).mono fun z hz => by simp only [hf, hz, zero_smul])
    · push Not at hx
      exact (hY x).smul (h.contMDiffAt x hx).1
  have hpT : MeasurableSet (p '' ball 0 (2 * ρ)) :=
    (hp.mono (by positivity) hρR.le).isOpen_image.measurableSet
  have hpZ : MeasurableSet (p '' closedBall 0 σ) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hp.contMDiffOn.continuousOn.mono
      (closedBall_subset_ball (by linarith)))).isClosed.measurableSet
  have hTm : MeasurableSet T :=
    .iUnion fun g => (ht.homeomorph g).measurableEmbedding.measurableSet_image.2 hpT
  have hZm : MeasurableSet Z :=
    .iUnion fun g => (ht.homeomorph g).measurableEmbedding.measurableSet_image.2 hpZ
  -- the defect of the gauge
  set g : M → ℝ≥0∞ := fun x => ‖T.indicator (fun _ => C₁ / ρ) x‖ₑ with hg
  have hgm : Measurable g := (measurable_const.indicator hTm).enorm
  have hD : formSize (defect e A A' f) ≤ g := fun x => by
    refine (h.formSize_defect_le hY hYs hY0 (hYo x)).trans ?_
    by_cases hx : x ∈ T
    · rw [hg]
      beta_reduce
      rw [indicator_of_mem hx, Real.enorm_of_nonneg (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hYd x)
    · have h1 := hY1 x fun g hg => hx (mem_iUnion.2 ⟨g⁻¹, _, hg, inv_smul_smul g x⟩)
      simp [h1.2]
  have hmaj (x : M) : formSize (fun i y => Y y • V y * P.toFun A' i y -
      P.toFun A i y * Y y • V y) x ≤ P.majorant.toFun g x :=
    (P.formSize_mul_sub_le x hA hA' hfs (h.isTwisted.smul hYs)).trans (P.majorant.mono hD x)
  have h1 : eLpNorm g k (frameVolume e) ≤ ENNReal.ofReal (C₂ * |C₁ / ρ| * ρ ^ (4 / k.toReal)) := by
    rw [hg, eLpNorm_enorm]
    exact hconst hp ht hρ hρR hk hk' measurableSet_ball subset_rfl hpT _
  have h2 : eLpNorm (fun x => ‖Z.indicator (fun _ => 3 * L + (P.bound : ℝ)) x‖ₑ) k
      (frameVolume e) ≤ ENNReal.ofReal (C₂ * |3 * L + P.bound| * σ ^ (4 / k.toReal)) := by
    rw [eLpNorm_enorm]
    exact hconst hp ht (by linarith) hσR hk hk' measurableSet_closedBall
      (closedBall_subset_ball (by linarith)) hpZ _
  have hmg : AEStronglyMeasurable (P.majorant.toFun g) (frameVolume e) :=
    (P.majorant.measurable hgm).aestronglyMeasurable
  have hJ : AEStronglyMeasurable (fun x => ‖Z.indicator (fun _ => 3 * L + (P.bound : ℝ)) x‖ₑ)
      (frameVolume e) := (measurable_const.indicator hZm).enorm.aestronglyMeasurable
  set F : M → ℝ≥0∞ := formSize fun i x => selfDual (fun j k => cutError he X V A j k x) i
  have hFm : AEStronglyMeasurable F (frameVolume e) :=
    (Finset.measurable_fun_sum _ fun i _ => ((h.continuous_cutError ht hp hρ hA _ _).add
      (h.continuous_cutError ht hp hρ hA _ _)).enorm.measurable).aestronglyMeasurable
  have hF6 : eLpNorm F k (frameVolume e) ≤ 6 * δ :=
    eLpNorm_formSize_selfDual_le hk
      (fun i j => (h.continuous_cutError ht hp hρ hA i j).aestronglyMeasurable) hδ
  have hSm : Continuous (selfDualForm (selfDualCurvature he A + P.toFun A)) :=
    continuous_selfDualForm fun i =>
      ((contMDiff_curvature he (fun i => (hA i).1) _ _).continuous.add
        (contMDiff_curvature he (fun i => (hA i).1) _ _).continuous).add
          (P.contMDiff i hA).continuous
  refine (eLpNorm_restrict_le_add hk hZm hSm.aestronglyMeasurable ((hmg.add hFm).add hJ)
    (fun x => (hpl x).trans ?_) S).trans (add_le_add le_rfl ?_)
  · exact add_le_add le_rfl (add_le_add (add_le_add (hmaj x) le_rfl) le_rfl)
  calc _ ≤ P.majorant.bound * ENNReal.ofReal (C₂ * |C₁ / ρ| * ρ ^ (4 / k.toReal)) + 6 * δ +
            ENNReal.ofReal (C₂ * |3 * L + P.bound| * σ ^ (4 / k.toReal)) :=
        (eLpNorm_add_le (hmg.add hFm) hJ hk).trans (add_le_add ((eLpNorm_add_le hmg hFm hk).trans
          (add_le_add ((P.majorant.eLpNorm_le hgm hk).trans (mul_le_mul_right h1 _)) hF6)) h2)
    _ = 6 * δ + ENNReal.ofReal (P.majorant.bound * (C₂ * |C₁ / ρ| * ρ ^ (4 / k.toReal)) +
            C₂ * |3 * L + P.bound| * σ ^ (4 / k.toReal)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul P.majorant.bound.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        ring
    _ ≤ _ := by
        refine add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), Real.rpow_sub_one hρ.ne']
        have h4 : 0 ≤ C₂ * (P.majorant.bound * (ρ ^ (4 / k.toReal) / ρ)) := by positivity
        have h5 : 0 ≤ C₂ * C₁ * ((3 * L + P.bound) * σ ^ (4 / k.toReal)) := by positivity
        have h6 : (P.majorant.bound : ℝ) * (C₂ * (C₁ / ρ) * ρ ^ (4 / k.toReal)) =
            C₂ * C₁ * (P.majorant.bound * (ρ ^ (4 / k.toReal) / ρ)) := by ring
        linarith

end FurtherProofs.PropertyP
