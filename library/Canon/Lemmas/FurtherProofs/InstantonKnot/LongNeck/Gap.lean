/-
The gap of a connection on a manifold with a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.GapTransform

/-!
# The gap on long necks

A connection has a gap if its covariant derivative bounds the test sections in `L²`.  If a
connection on a manifold with a long neck is close to connections with a gap on the halves, it has a
gap, and the constant does not depend on the length of the neck.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsSharedCutoff.eLpNorm_smul_le`: test sections which
  are cut off.
* `FurtherProofs.InstantonKnot.LongNeck.eLpNorm_le_of_neckLeft`: bounds on both halves.
* `FurtherProofs.InstantonKnot.LongNeck.hasGap`: the gap on a long neck.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal Quaternion
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (neckLeft neckLeft_eq_zero)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph L M} {δ ε : ℝ}
  {χ : L → ℝ} {χ' : M → ℝ} {φ : M → ℍ[ℝ]} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {A' : L → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {C : ℝ≥0}

namespace MetricFrame.IsSharedCutoff

/-- Test sections are cut off to test sections. -/
theorem isTest_smul_comp [T2Space L] (h : T'.IsSharedCutoff T j δ χ χ')
    (hF : F'.IsIdentification F.toMetricBundle j) (hφ : F.IsTest φ) :
    F'.IsTest fun x => χ x • φ (j x) where
  isSmooth := h.isSmooth_smul_comp hF hφ.isSmooth
  hasCompactSupport := h.hasCompactSupport_smul_comp hφ.hasCompactSupport
  re_eq_zero x := by rw [Quaternion.re_smul, hφ.re_eq_zero, smul_zero]

/-- The covariant derivative of a section which is cut off. -/
theorem norm_covForm_smul_comp_le (h : T'.IsSharedCutoff T j δ χ χ')
    (hF : F'.IsIdentification F.toMetricBundle j) (hφ : F.IsSmooth φ) {x : L}
    (hA : χ x ≠ 0 → ‖A (j x) - A' x‖ ≤ ε) (hε : 0 ≤ ε) :
    ‖F'.covForm A' (fun x => χ x • φ (j x)) x‖ ≤
      ‖F.covForm A φ (j x)‖ + (δ + 2 * ε) * ‖φ (j x)‖ := by
  have h1 : F'.covForm (A ∘ j) (fun x => χ x • φ (j x)) x =
      χ x • F.covForm A φ (j x) + T'.tensorDeriv ℍ[ℝ] χ x (φ (j x)) := by
    ext i : 1
    have h2 := congrArg (fun p : PiLp 2 fun _ : Fin n => ℍ[ℝ] => p i)
      (h.gradient_smul_comp hF hφ x)
    simp only [MetricBundle.gradient_apply, PiLp.add_apply, PiLp.smul_apply] at h2 ⊢
    rw [F'.covForm_apply, h2, F.covForm_apply, smul_add, Function.comp_apply]
    simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  have h3 : ‖A' x - A (j x)‖ * ‖χ x • φ (j x)‖ ≤ ε * ‖φ (j x)‖ := by
    rcases eq_or_ne (χ x) 0 with h0 | h0
    · rw [h0, zero_smul, norm_zero, mul_zero]
      positivity
    · rw [norm_sub_rev, norm_smul]
      exact mul_le_mul (hA h0) (mul_le_of_le_one_left (norm_nonneg _) (h.abs_le_left x))
        (by positivity) hε
  have h4 : ‖χ x • F.covForm A φ (j x)‖ ≤ ‖F.covForm A φ (j x)‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (h.abs_le_left x)
  have h5 := QuaternionBundle.norm_covForm_sub_le (F := F') (A ∘ j) A' (fun x => χ x • φ (j x)) x
  rw [h1] at h5
  calc ‖F'.covForm A' (fun x => χ x • φ (j x)) x‖
      ≤ ‖χ x • F.covForm A φ (j x) + T'.tensorDeriv ℍ[ℝ] χ x (φ (j x))‖ +
        2 * (‖A' x - A (j x)‖ * ‖χ x • φ (j x)‖) :=
          (norm_le_insert' _ _).trans (add_le_add_right h5 _)
    _ ≤ ‖F.covForm A φ (j x)‖ + δ * ‖φ (j x)‖ + 2 * (ε * ‖φ (j x)‖) := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add h4 (h.norm_tensorDeriv_le x _))
    _ = _ := by ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I' L] [SigmaCompactSpace L] [T2Space L]

/-- **Test sections which are cut off** are bounded by their covariant derivatives, up to the slope
of the cut-off. -/
theorem eLpNorm_smul_le (h : T'.IsSharedCutoff T j δ χ χ')
    (hF : F'.IsIdentification F.toMetricBundle j) (hC : F'.HasGap A' C)
    (hA : ∀ x ∈ j.source, χ x ≠ 0 → ‖A (j x) - A' x‖ ≤ ε) (hε : 0 ≤ ε)
    (hAm : ∀ K : Set M, IsCompact K → MemLp A ∞ (T.volume.restrict K)) (hφ : F.IsTest φ) :
    eLpNorm (fun y => χ' y • φ y) 2 T.volume ≤ C * (eLpNorm (F.covForm A φ) 2 T.volume +
      ENNReal.ofReal (δ + 2 * ε) * eLpNorm φ 2 T.volume) := by
  have hφ2 := hφ.memLp 2
  have hcov := hφ.memLp_covForm hAm 2
  have h1 : eLpNorm (fun y => χ' y • φ y) 2 T.volume =
      eLpNorm (fun x => χ x • φ (j x)) 2 T'.volume := by
    have h2 := h.toIsIdentification.eLpNorm_indicator_comp (p := 2)
      (h.contMDiff'.continuous.aestronglyMeasurable.smul hφ2.1)
    have h3 : j.target.indicator (χ' • φ) = fun y => χ' y • φ y := by
      refine indicator_eq_self.2 fun y hy => h.tsupport_subset' (subset_tsupport _ ?_)
      exact fun h0 => hy (by simp [h0])
    have h4 : j.source.indicator ((χ' • φ) ∘ j) = fun x => χ x • φ (j x) := by
      funext x
      by_cases hx : x ∈ j.source
      · rw [indicator_of_mem hx]
        show χ' (j x) • φ (j x) = _
        rw [h.apply_eq x hx]
      · rw [indicator_of_notMem hx, h.eq_zero hx, zero_smul]
    rw [h3, h4] at h2
    exact h2.symm
  let g (y : M) : ℝ := ‖F.covForm A φ y‖ + (δ + 2 * ε) * ‖φ y‖
  have hδ : 0 ≤ δ + 2 * ε := add_nonneg h.nonneg (by positivity)
  have hg0 (y : M) : 0 ≤ g y := add_nonneg (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))
  have hg : AEStronglyMeasurable g T.volume := hcov.1.norm.add (hφ2.1.norm.const_mul _)
  have h2 (x : L) : ‖F'.covForm A' (fun x => χ x • φ (j x)) x‖ ≤
      ‖j.source.indicator (g ∘ j) x‖ := by
    by_cases hx : x ∈ j.source
    · rw [indicator_of_mem hx, Function.comp_apply, Real.norm_of_nonneg (hg0 _)]
      exact h.norm_covForm_smul_comp_le hF hφ.isSmooth (hA x hx) hε
    · rw [QuaternionBundle.covForm_eq_zero_of_notMem_tsupport A' fun h' => hx (h.tsupport_subset
        (tsupport_smul_subset_left χ _ h')), norm_zero]
      exact norm_nonneg _
  rw [h1]
  refine (hC _ (h.isTest_smul_comp hF hφ)).trans (mul_le_mul_right ?_ _)
  refine (eLpNorm_mono h2).trans ?_
  rw [h.toIsIdentification.eLpNorm_indicator_comp hg]
  refine (eLpNorm_indicator_le g).trans ((eLpNorm_add_le hcov.1.norm (hφ2.1.norm.const_mul _)
    one_le_two).trans (add_le_add (eLpNorm_norm _).le ?_))
  refine (eLpNorm_const_smul (δ + 2 * ε) (fun y => ‖φ y‖) 2 T.volume).trans_le ?_
  rw [eLpNorm_norm, Real.enorm_of_nonneg hδ]

end MetricFrame.IsSharedCutoff

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R n} {F'' : QuaternionBundle T''}
  {A'' : R → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}

namespace LongNeck

/-- **Bounds for the parts of a function on both halves** give one for the function, if the parts
overlap in a long neck. -/
theorem eLpNorm_le_of_neckLeft (X : LongNeck T' s T'' s' T r) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {φ : M → V} (hφ : MemLp φ 2 T.volume) {a : ℝ≥0∞} {η : ℝ}
    (h1 : eLpNorm (fun y => neckLeft (X.time y / r) • φ y) 2 T.volume ≤
      C * (a + ENNReal.ofReal η * eLpNorm φ 2 T.volume))
    (h2 : eLpNorm (fun y => neckLeft (X.swap.time y / r) • φ y) 2 T.volume ≤
      C * (a + ENNReal.ofReal η * eLpNorm φ 2 T.volume)) (hη : 4 * (C * η) ≤ 1) :
    eLpNorm φ 2 T.volume ≤ (4 * C : ℝ≥0) * a := by
  set b := eLpNorm φ 2 T.volume
  have h3 : b ≤ eLpNorm (fun y => neckLeft (X.time y / r) • φ y) 2 T.volume +
      eLpNorm (fun y => neckLeft (X.swap.time y / r) • φ y) 2 T.volume := by
    have h4 (y : M) : ‖φ y‖ ≤
        ‖‖neckLeft (X.time y / r) • φ y‖ + ‖neckLeft (X.swap.time y / r) • φ y‖‖ := by
      rw [norm_smul, norm_smul, ← add_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine (le_mul_of_one_le_left (norm_nonneg _) ?_).trans (le_abs_self _)
      rw [← X.neckLeft_sq_add y, ← sq_abs, ← sq_abs (neckLeft (X.swap.time y / r))]
      have h5 (t : ℝ) : |neckLeft t| ^ 2 ≤ |neckLeft t| := by
        rw [sq]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
      exact add_le_add (h5 _) (h5 _)
    have hL : AEStronglyMeasurable (fun y => neckLeft (X.time y / r) • φ y) T.volume :=
      X.isSharedCutoff.contMDiff'.continuous.aestronglyMeasurable.smul hφ.1
    have hR : AEStronglyMeasurable (fun y => neckLeft (X.swap.time y / r) • φ y) T.volume :=
      X.swap.isSharedCutoff.contMDiff'.continuous.aestronglyMeasurable.smul hφ.1
    refine (eLpNorm_mono h4).trans ((eLpNorm_add_le hL.norm hR.norm one_le_two).trans_eq ?_)
    rw [eLpNorm_norm, eLpNorm_norm]
  have h4 : ENNReal.ofReal η * (2 * C) ≤ 1 / 2 := by
    have h5 : (2 * C : ℝ≥0∞) = ENNReal.ofReal (2 * C) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
    have h6 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [h5, h6, ← ENNReal.ofReal_mul' (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h5 : b / 2 + b / 2 ≤ 2 * C * a + b / 2 := by
    rw [ENNReal.add_halves]
    refine h3.trans ((add_le_add h1 h2).trans ?_)
    calc C * (a + ENNReal.ofReal η * b) + C * (a + ENNReal.ofReal η * b)
        = 2 * C * a + ENNReal.ofReal η * (2 * C) * b := by ring
      _ ≤ 2 * C * a + 1 / 2 * b := by gcongr
      _ = 2 * C * a + b / 2 := by rw [one_div, ENNReal.div_eq_inv_mul]
  have h6 := (ENNReal.add_le_add_iff_right
    (ENNReal.div_ne_top hφ.eLpNorm_ne_top two_ne_zero)).1 h5
  calc b = 2 * (b / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ 2 * (2 * C * a) := by gcongr
    _ = (4 * C : ℝ≥0) * a := by
      push_cast
      ring

variable [BoundarylessManifold I M] [T2Space M] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]

/-- The part of a test section on the left half. -/
private theorem eLpNorm_neckLeft_smul_le (X : LongNeck T' s T'' s' T r)
    (hF' : F'.IsIdentification F.toMetricBundle X.left) (hC : F'.HasGap A' C)
    (hA' : ∀ y, X.time y < r / 2 → ‖A y - A' (X.left.symm y)‖ ≤ ε) (hε : 0 ≤ ε)
    (hA : ∀ K : Set M, IsCompact K → MemLp A ∞ (T.volume.restrict K)) (hφ : F.IsTest φ) :
    eLpNorm (fun y => neckLeft (X.time y / r) • φ y) 2 T.volume ≤
      C * (eLpNorm (F.covForm A φ) 2 T.volume +
        ENNReal.ofReal (neckSlope / r + 2 * ε) * eLpNorm φ 2 T.volume) := by
  refine X.isSharedCutoff.eLpNorm_smul_le hF' hC (fun x hx h0 => ?_) hε hA hφ
  have h1 := hA' (X.left x) ?_
  · rwa [X.left.left_inv hx] at h1
  · rw [← X.isSharedCutoff.apply_eq x hx] at h0
    by_contra h2
    refine h0 (neckLeft_eq_zero ?_)
    rw [le_div_iff₀ X.pos]
    linarith

variable [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R]

/-- **The gap on a manifold with a long neck**: the constant does not depend on the length. -/
theorem hasGap (X : LongNeck T' s T'' s' T r)
    (hF' : F'.IsIdentification F.toMetricBundle X.left)
    (hF'' : F''.IsIdentification F.toMetricBundle X.right) (hC' : F'.HasGap A' C)
    (hC'' : F''.HasGap A'' C) (hA' : ∀ y, X.time y < r / 2 → ‖A y - A' (X.left.symm y)‖ ≤ ε)
    (hA'' : ∀ y, -(r / 2) < X.time y → ‖A y - A'' (X.right.symm y)‖ ≤ ε) (hε : 0 ≤ ε)
    (hA : ∀ K : Set M, IsCompact K → MemLp A ∞ (T.volume.restrict K))
    (hsmall : 4 * (C * (neckSlope / r + 2 * ε)) ≤ 1) : F.HasGap A (4 * C) := fun φ hφ =>
  X.eLpNorm_le_of_neckLeft (hφ.memLp 2) (X.eLpNorm_neckLeft_smul_le hF' hC' hA' hε hA hφ)
    (X.swap.eLpNorm_neckLeft_smul_le hF'' hC'' (fun y hy => hA'' y
      (by rw [swap_time] at hy; linarith)) hε hA hφ) hsmall

end LongNeck

end FurtherProofs.InstantonKnot
