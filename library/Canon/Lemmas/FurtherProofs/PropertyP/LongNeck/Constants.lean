/-
Constants of framed four-manifolds with a long neck which do not depend on its length.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CovariantProjection
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.LongNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.TorusEnds

/-!
# Constants of long necks

The halves of a framed four-manifold with a long neck are parts of manifolds with infinite ends.
Bounds on both give bounds on the manifold which do not depend on the length of the neck: for the
structure functions of the frame, for twisted forms in `L⁴`, and for twisted functions by their
covariant derivatives, if the connection agrees on each half with a given one.

## Main results

* `FurtherProofs.PropertyP.abs_structureFunction_le_of_neckHalves`: structure functions.
* `FurtherProofs.PropertyP.IsEmbedded.of_neckHalves`: forms in `L⁴`.
* `FurtherProofs.PropertyP.HasGap.of_neckHalves`: the gap of a connection.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal Quaternion
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : N) → TangentSpace I x}
  {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}

/-- **Test functions are cut off** to test functions. -/
theorem IsTwistedCutoff.isTwistedTest [T2Space N] (h : IsTwistedCutoff G e' e j δ χ χ')
    {φ : M → ℍ[ℝ]} (hφ : IsTwistedTest I q φ) : IsTwistedTest I q fun x => χ x • φ (j x) where
  contMDiff x := by
    by_cases hx : x ∈ j.source
    · exact h.cutoff.contMDiff.contMDiffAt.smul (hφ.contMDiff.contMDiffAt.comp x
        (h.identification.contMDiffOn.contMDiffAt (j.open_source.mem_nhds hx)))
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds
        fun h' => hx (h.cutoff.tsupport_subset h')] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  hasCompactSupport := by
    have hK : IsCompact (j.symm '' (tsupport φ ∩ tsupport χ')) :=
      (hφ.hasCompactSupport.inter_right (isClosed_tsupport χ')).image_of_continuousOn
        (j.continuousOn_symm.mono fun y hy => h.cutoff.tsupport_subset' hy.2)
    refine HasCompactSupport.intro hK fun x hx => ?_
    by_contra h0
    have h1 : χ x ≠ 0 := fun h1 => h0 (by rw [h1, zero_smul])
    have hx' : x ∈ j.source := by_contra fun h2 => h1 (h.cutoff.eq_zero h2)
    refine hx ⟨j x, ⟨subset_tsupport _ fun h2 => h0 (by rw [h2, smul_zero]),
      subset_tsupport _ fun h2 => h1 ?_⟩, j.left_inv hx'⟩
    rw [← h.cutoff.apply_eq x hx', h2]
  re_eq_zero x := by simp [hφ.re_eq_zero]
  isTwisted g x := by
    show χ (g • x) • φ (j (g • x)) = q g * (χ x • φ (j x)) * (q g)⁻¹
    by_cases hx : x ∈ j.source
    · rw [h.left_smul, h.map_smul g x hx, hφ.isTwisted g, mul_smul_comm, smul_mul_assoc]
    · rw [h.left_smul, h.cutoff.eq_zero hx, zero_smul, zero_smul, mul_zero, zero_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I N]
  [SigmaCompactSpace N] [T2Space N]
  {A : Fin 4 → M → ℍ[ℝ]} {A' : Fin 4 → N → ℍ[ℝ]}

/-- **Functions which are cut off** are bounded by their covariant derivatives, up to the slope of
the cut-off. -/
theorem IsTwistedCutoff.eLpNorm_smul_le (h : IsTwistedCutoff G e' e j δ χ χ')
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) {C : ℝ≥0}
    (hC : HasGap (I := I) e' q A' C) (hAc : ∀ i, Continuous (A i))
    (hA : ∀ x, χ x ≠ 0 → ∀ i, A i (j x) = A' i x) {φ : M → ℍ[ℝ]} (hφ : IsTwistedTest I q φ) :
    eLpNorm (fun y => χ' y • φ y) 2 (frameVolume e) ≤
      C * (eLpNorm (covForm e A φ) 2 (frameVolume e) +
        ENNReal.ofReal (4 * δ) * eLpNorm φ 2 (frameVolume e)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isLocallyFiniteMeasure_frameVolume he'
  set ψ : N → ℍ[ℝ] := fun x => χ x • φ (j x)
  have hψ : IsTwistedTest I q ψ := h.isTwistedTest hφ
  have hδ : 0 ≤ 4 * δ := mul_nonneg (by norm_num) h.cutoff.nonneg
  -- back from the model
  have h1 : eLpNorm (fun y => χ' y • φ y) 2 (frameVolume e) ≤ eLpNorm ψ 2 (frameVolume e') := by
    refine le_of_eq_of_le (congrArg (fun f => eLpNorm f 2 (frameVolume e)) (funext fun y => ?_))
      (h.identification.symm.memLp_indicator_comp (p := 2)
        (hψ.contMDiff.continuous.memLp_of_hasCompactSupport hψ.hasCompactSupport)).2
    by_cases hy : y ∈ j.target
    · rw [indicator_of_mem (by exact hy)]
      show _ = χ (j.symm y) • φ (j (j.symm y))
      rw [h.cutoff.apply_symm hy, j.right_inv hy]
    · rw [indicator_of_notMem (by exact hy), h.cutoff.eq_zero' hy, zero_smul]
  -- the covariant derivative on the model
  set F : M → ℝ := fun y => ‖covForm e A φ y‖ + 4 * δ * ‖φ y‖
  have hF1 : MemLp (covForm e A φ) 2 (frameVolume e) :=
    memLp_covForm he hAc hφ.contMDiff hφ.hasCompactSupport 2
  have hF2 : MemLp φ 2 (frameVolume e) :=
    hφ.contMDiff.continuous.memLp_of_hasCompactSupport hφ.hasCompactSupport
  have hF : MemLp F 2 (frameVolume e) := hF1.norm.add (hF2.norm.const_mul _)
  have h2 : eLpNorm (covForm e' A' ψ) 2 (frameVolume e') ≤ eLpNorm F 2 (frameVolume e) := by
    refine (eLpNorm_mono fun x => ?_).trans (h.identification.memLp_indicator_comp hF).2
    by_cases hx : x ∈ j.source
    · rw [indicator_of_mem hx]
      have h3 : covForm e' A' ψ x = χ x • covForm e A φ (j x) +
          WithLp.toLp 2 fun i => frameDeriv e' i χ x • φ (j x) := by
        ext i : 1
        have h4 : frameDeriv e' i ψ x =
            χ x • frameDeriv e i φ (j x) + frameDeriv e' i χ x • φ (j x) := by
          rw [← h.identification.frameDeriv_comp hx i (hφ.contMDiff.mdifferentiableAt (by simp))]
          exact frameDeriv_fun_smul e' i (h.cutoff.contMDiff.mdifferentiableAt (by simp))
            ((hφ.contMDiff.mdifferentiableAt (by simp)).comp x
              (h.identification.mdifferentiableAt hx))
        have h5 : ⁅A' i x, ψ x⁆ = χ x • ⁅A i (j x), φ (j x)⁆ := by
          by_cases h0 : χ x = 0
          · simp [ψ, h0, Ring.lie_def]
          · simp only [ψ, hA x h0, Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
        rw [covForm_apply, h4, h5, PiLp.add_apply, PiLp.smul_apply, covForm_apply, smul_add]
        exact add_right_comm _ _ _
      have h6 : ‖(WithLp.toLp 2 fun i => frameDeriv e' i χ x • φ (j x) : FormSpace)‖ ≤
          4 * δ * ‖φ (j x)‖ := by
        refine (norm_le_sum_norm _).trans ((Finset.sum_le_card_nsmul _ _ (δ * ‖φ (j x)‖)
          fun i _ => ?_).trans (le_of_eq ?_))
        · show ‖frameDeriv e' i χ x • φ (j x)‖ ≤ _
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (h.cutoff.abs_frameDeriv_left_le h.identification i x) (norm_nonneg _)
        · simp [mul_assoc]
      rw [h3]
      refine (norm_add_le _ _).trans ((add_le_add ?_ h6).trans (le_abs_self _))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (h.cutoff.abs_le_left x)
    · have h3 : x ∉ tsupport ψ := fun h3 => hx (h.cutoff.tsupport_subset
        (closure_mono (fun y (hy : ψ y ≠ 0) (h0 : χ y = 0) => hy (by simp [ψ, h0])) h3))
      have h4 : covForm e' A' ψ x = 0 := by
        ext i : 1
        rw [covForm_apply, frameDeriv_eq_zero_of_notMem_tsupport e' i h3,
          image_eq_zero_of_notMem_tsupport h3, zero_add, Ring.lie_def, mul_zero, zero_mul, sub_zero]
        rfl
      rw [h4, norm_zero]
      exact norm_nonneg _
  refine h1.trans ((hC ψ hψ).trans (mul_le_mul' le_rfl (h2.trans ?_)))
  refine (eLpNorm_add_le hF1.1.norm (hF2.1.norm.const_mul _) one_le_two).trans (le_of_eq ?_)
  rw [eLpNorm_norm, show (fun y => 4 * δ * ‖φ y‖) = (4 * δ) • fun y => ‖φ y‖ from rfl,
    eLpNorm_const_smul, eLpNorm_norm, Real.enorm_eq_ofReal hδ]

variable {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I ∞ R] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I R] [SigmaCompactSpace R] [T2Space R] [MulAction G R]
  {e₁ : Fin 4 → (x : N) → TangentSpace I x} {e₂ : Fin 4 → (x : R) → TangentSpace I x}
  {j₁ : OpenPartialHomeomorph N M} {j₂ : OpenPartialHomeomorph R M} {s₁ : N → ℝ} {s₂ : R → ℝ}
  {σ : M → ℝ} {T D : ℝ} {A₁ : Fin 4 → N → ℍ[ℝ]} {A₂ : Fin 4 → R → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I N] [SigmaCompactSpace N] [T2Space N] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I R] [SigmaCompactSpace R] [T2Space R] in
/-- **The structure functions of a manifold with a long neck** are bounded as on the halves. -/
theorem abs_structureFunction_le_of_neckHalves [CompleteSpace E]
    (he : IsLocalFrameOn I E ∞ e univ) (he₁ : IsLocalFrameOn I E ∞ e₁ univ)
    (he₂ : IsLocalFrameOn I E ∞ e₂ univ) {B : ℝ}
    (hB₁ : ∀ x i j k, |structureFunction he₁ i j k x| ≤ B)
    (hB₂ : ∀ x i j k, |structureFunction he₂ i j k x| ≤ B) (hT : 0 < T)
    (h₁ : IsNeckHalf G e₁ e j₁ s₁ σ T) (h₂ : IsNeckHalf G e₂ e j₂ s₂ (fun x => -σ x) T) (y : M)
    (i j k : Fin 4) : |structureFunction he i j k y| ≤ B := by
  rcases lt_or_ge (σ y) T with hy | hy
  · have hy' : y ∈ j₁.target := h₁.target_eq ▸ hy
    have h3 := h₁.identification.structureFunction_eq (he := he) (he' := he₁) (j₁.map_target hy')
      i j k
    rw [j₁.right_inv hy'] at h3
    exact h3 ▸ hB₁ _ i j k
  · have hy' : y ∈ j₂.target := by
      rw [h₂.target_eq]
      show -σ y < T
      linarith
    have h3 := h₂.identification.structureFunction_eq (he := he) (he' := he₂) (j₂.map_target hy')
      i j k
    rw [j₂.right_inv hy'] at h3
    exact h3 ▸ hB₂ _ i j k

omit [BoundarylessManifold I N] [SigmaCompactSpace N] [BoundarylessManifold I R]
  [SigmaCompactSpace R] in
/-- **Twisted forms on a manifold with a long neck** lie in `L⁴`, with one constant for all
lengths. -/
theorem IsEmbedded.of_neckHalves {τ : M → ℝ} (hτ : IsExhaustion e τ)
    (he : IsLocalFrameOn I E ∞ e univ) (he₁ : IsLocalFrameOn I E ∞ e₁ univ)
    (he₂ : IsLocalFrameOn I E ∞ e₂ univ) {C : ℝ≥0} (hC₁ : IsSobolevPiece I e₁ univ C)
    (hC₂ : IsSobolevPiece I e₂ univ C) (hT : 1 < T) (hσ : IsNeckTimeFunction G e σ)
    (h₁ : IsNeckHalf G e₁ e j₁ s₁ σ T) (h₂ : IsNeckHalf G e₂ e j₂ s₂ (fun x => -σ x) T) :
    IsEmbedded he q (twoPartsConst 4 1 C * 25 + 1) :=
  hτ.isEmbedded he (.of_neckHalves he he₁ he₂ hC₁ hC₂ hT hσ h₁ h₂) q

/-- **The gap on a manifold with a long neck**: the constant does not depend on the length of the
neck. -/
theorem HasGap.of_neckHalves (he : IsLocalFrameOn I E ∞ e univ) (he₁ : IsLocalFrameOn I E ∞ e₁ univ)
    (he₂ : IsLocalFrameOn I E ∞ e₂ univ) {C : ℝ≥0} (hC₁ : HasGap (I := I) e₁ q A₁ C)
    (hC₂ : HasGap (I := I) e₂ q A₂ C) (hs₁ : IsNeckTimeFunction G e₁ s₁)
    (hs₂ : IsNeckTimeFunction G e₂ s₂) (hσ : IsNeckTimeFunction G e σ) (hT : 0 < T)
    (hD : ∀ t, |deriv neckLeft t| ≤ D ∧ |deriv neckRight t| ≤ D) (hTC : 16 * D * C ≤ T)
    (h₁ : IsNeckHalf G e₁ e j₁ s₁ σ T) (h₂ : IsNeckHalf G e₂ e j₂ s₂ (fun x => -σ x) T)
    (hA : ∀ i, Continuous (A i)) (hA₁ : ∀ x, s₁ x < 3 / 2 * T → ∀ i, A i (j₁ x) = A₁ i x)
    (hA₂ : ∀ x, s₂ x < 3 / 2 * T → ∀ i, A i (j₂ x) = A₂ i x) :
    HasGap (I := I) e q A (4 * C) := fun φ hφ => by
  have := isLocallyFiniteMeasure_frameVolume he
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0).1
  have hσ' : IsNeckTimeFunction G e fun x => -σ x :=
    { contMDiff := hσ.contMDiff.neg
      smul := fun g x => by rw [hσ.smul]
      abs_frameDeriv_le := fun i x => by
        have h3 : frameDeriv e i (fun x => -σ x) x = -frameDeriv e i σ x :=
          congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) (mfderiv_neg (f := σ) (x := x))
        rw [h3, abs_neg]
        exact hσ.abs_frameDeriv_le i x }
  have hcut₁ := h₁.isTwistedCutoff hs₁ hσ hT contDiff_neckLeft (fun t => Real.abs_cos_le_one _)
    (fun t => neckLeft_eq_zero) fun t => (hD t).1
  have hcut₂ := h₂.isTwistedCutoff hs₂ hσ' hT (p := fun t => neckRight (-t))
    (contDiff_neckRight.comp contDiff_neg) (fun t => Real.abs_sin_le_one _)
    (fun t ht => neckRight_eq_zero (by linarith)) (D := D) fun t => by
      rw [deriv_comp_neg, abs_neg]
      exact (hD _).2
  have hb₁ := hcut₁.eLpNorm_smul_le he he₁ hC₁ hA (fun x hx => hA₁ x (by
    by_contra h3
    refine hx (neckLeft_eq_zero ?_)
    have h4 : 3 / 2 ≤ s₁ x / T := (le_div_iff₀ hT).2 (not_lt.1 h3)
    linarith)) hφ
  have hb₂ := hcut₂.eLpNorm_smul_le he he₂ hC₂ hA (fun x hx => hA₂ x (by
    by_contra h3
    refine hx (neckRight_eq_zero ?_)
    have h4 : 3 / 2 ≤ s₂ x / T := (le_div_iff₀ hT).2 (not_lt.1 h3)
    linarith)) hφ
  set μ := frameVolume e
  set a := eLpNorm (covForm e A φ) 2 μ
  set b := eLpNorm φ 2 μ
  have hφ2 : MemLp φ 2 μ := hφ.contMDiff.continuous.memLp_of_hasCompactSupport hφ.hasCompactSupport
  -- the function is the sum of the two parts
  have h3 : b ≤ eLpNorm (fun y => neckLeft (σ y / T) • φ y) 2 μ +
      eLpNorm (fun y => neckRight (-(-σ y / T)) • φ y) 2 μ := by
    have h4 (y : M) : ‖φ y‖ ≤
        ‖‖neckLeft (σ y / T) • φ y‖ + ‖neckRight (-(-σ y / T)) • φ y‖‖ := by
      rw [neg_div, neg_neg, norm_smul, norm_smul, ← add_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine (le_mul_of_one_le_left (norm_nonneg _) ?_).trans (le_abs_self _)
      have h5 : |neckLeft (σ y / T)| * |neckLeft (σ y / T)| +
          |neckRight (σ y / T)| * |neckRight (σ y / T)| = 1 := by
        rw [abs_mul_abs_self, abs_mul_abs_self]
        exact neckLeft_mul_self_add _
      have h6 (t : ℝ) : |neckLeft t| ≤ 1 := Real.abs_cos_le_one _
      have h7 (t : ℝ) : |neckRight t| ≤ 1 := Real.abs_sin_le_one _
      exact h5.symm.trans_le (add_le_add (mul_le_of_le_one_left (abs_nonneg _) (h6 _))
        (mul_le_of_le_one_left (abs_nonneg _) (h7 _)))
    have hL : Continuous fun y => neckLeft (σ y / T) • φ y :=
      (contDiff_neckLeft.continuous.comp (hσ.contMDiff.continuous.div_const T)).smul
        hφ.contMDiff.continuous
    have hR : Continuous fun y => neckRight (-(-σ y / T)) • φ y :=
      (contDiff_neckRight.continuous.comp
        (hσ.contMDiff.continuous.neg.div_const T).neg).smul hφ.contMDiff.continuous
    refine (eLpNorm_mono h4).trans ((eLpNorm_add_le hL.norm.aestronglyMeasurable
      hR.norm.aestronglyMeasurable one_le_two).trans_eq ?_)
    rw [eLpNorm_norm, eLpNorm_norm]
  have h4 : ENNReal.ofReal (4 * (D / T)) * (2 * C) ≤ 1 / 2 := by
    have h5 : (2 * C : ℝ≥0∞) = ENNReal.ofReal (2 * C) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
    have h6 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [h5, h6, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show 4 * (D / T) * (2 * (C : ℝ)) = 8 * D * C / T by ring, div_le_div_iff₀ hT two_pos]
    linarith
  have h5 : b / 2 + b / 2 ≤ 2 * C * a + b / 2 := by
    rw [ENNReal.add_halves]
    refine h3.trans ((add_le_add hb₁ hb₂).trans ?_)
    calc C * (a + ENNReal.ofReal (4 * (D / T)) * b) + C * (a + ENNReal.ofReal (4 * (D / T)) * b)
        = 2 * C * a + ENNReal.ofReal (4 * (D / T)) * (2 * C) * b := by ring
      _ ≤ 2 * C * a + 1 / 2 * b := by gcongr
      _ = 2 * C * a + b / 2 := by rw [one_div, ENNReal.div_eq_inv_mul]
  have h6 := (ENNReal.add_le_add_iff_right
    (ENNReal.div_ne_top hφ2.eLpNorm_ne_top two_ne_zero)).1 h5
  calc b = 2 * (b / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ 2 * (2 * C * a) := by gcongr
    _ = (4 * C : ℝ≥0) * a := by
      push_cast
      ring

end FurtherProofs.PropertyP
