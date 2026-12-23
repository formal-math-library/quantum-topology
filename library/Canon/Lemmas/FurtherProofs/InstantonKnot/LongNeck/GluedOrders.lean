/-
Covariant derivatives of glued sections over manifolds with a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutSecondJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Edge
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Glue
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckHessian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Leibniz

/-!
# Derivatives of glued sections

The covariant derivatives up to the order two of a section which is glued over a manifold with a
long neck are bounded by those of the sections over the halves.  The bound does not depend on the
length of the neck.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsNeckTime.exists_orderSize_smul_le`: sections which
  are cut off in the neck.
* `FurtherProofs.InstantonKnot.LongNeck.orderSize_glue_le`: glued sections.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold
open FurtherProofs.PropertyP (neckLeft contDiff_neckLeft)

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] {n : ℕ} {T : MetricFrame I M n}
  {T' : MetricFrame I' L n} {s : L → ℝ} {r c : ℝ} {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
  {a : L → V}

namespace MetricFrame.IsNeckTime

/-- The derivatives of a section which is cut off in a long neck. -/
theorem exists_orderSize_smul_le (hs : T'.IsNeckTime s) (hc : T'.HasHessianBound s c) {p : ℝ → ℝ}
    {D D' : ℝ} (hp : ContDiff ℝ ∞ p) (hp1 : ∀ t, |p t| ≤ 1) (hD : ∀ t, |deriv p t| ≤ D)
    (hD' : ∀ t, |deriv (deriv p) t| ≤ D') : ∃ C : ℝ≥0, ∀ r : ℝ, 1 ≤ r → ∀ f, F'.IsSmooth f → ∀ x,
      F'.orderSize 2 (fun y => p (s y / r - 1) • f y) x ≤ C * F'.orderSize 2 f x := by
  obtain ⟨C, hC⟩ := F'.isParallelPairing_smul.exists_orderSize_le 2
  set P := 1 + D + (D' + D * c)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hD0' : 0 ≤ D' := (abs_nonneg _).trans (hD' 0)
  refine ⟨C * P.toNNReal, fun r hr f hf x => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have h1 := hs.isSharedCutoff hr0 hp hp1 hD
  have h2 := hc.comp_div hs hp hD hD' hr0 (-1)
  simp only [← sub_eq_add_neg] at h2
  have h3 : (trivial T' ℝ).orderSize 2 (fun y => p (s y / r - 1)) x ≤ ENNReal.ofReal P := by
    rw [orderSize_succ, orderSize_succ, orderSize_zero, ← ofReal_norm, ← ofReal_norm,
      ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ← ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 := h1.norm_gradient_le x
    have h5 := h2.norm_le x
    have h6 : D' / r ^ 2 ≤ D' := div_le_self hD0' (one_le_pow₀ hr)
    have h7 : D * c / r ≤ D * c := div_le_self (mul_nonneg hD0 hc.nonneg) hr
    have h8 : D / r ≤ D := div_le_self hD0 hr
    have h9 : ‖p (s x / r - 1)‖ ≤ 1 := hp1 _
    linarith
  have h4 := hC _ f (isSmooth_trivial.2 h1.contMDiff) hf x 1 (ENNReal.ofReal P)
    (F'.orderSize 2 f x) le_rfl
    (fun i hi => ((orderSize_le_orderSize hi).trans h3).trans (by simp))
    fun i hi => (orderSize_le_orderSize hi).trans (by simp)
  rwa [one_pow, mul_one] at h4

/-- **Sections which are cut off in a long neck** have bounded derivatives. -/
theorem exists_orderSize_cut_le (hs : T'.IsNeckTime s) (hc : T'.HasHessianBound s c)
    (ha : F'.IsSmooth a) {A : ℝ≥0} (hA : ∀ x, F'.orderSize 2 a x ≤ A) :
    ∃ D : ℝ≥0, ∀ r : ℝ, 1 ≤ r → ∀ x,
      F'.orderSize 2 (fun x => neckLeft (s x / r - 1) • neckLeft (s x / r - 1) • a x) x ≤ D := by
  obtain ⟨C, hC⟩ := hs.exists_orderSize_smul_le (F' := F') hc contDiff_neckLeft
    (fun _ => Real.abs_cos_le_one _) abs_deriv_neckLeft_le abs_deriv_deriv_neckLeft_le
  refine ⟨C * (C * A), fun r hr x => ?_⟩
  have h1 := (hs.isSharedCutoff (one_pos.trans_le hr) contDiff_neckLeft
    (fun _ => Real.abs_cos_le_one _) abs_deriv_neckLeft_le).contMDiff
  push_cast
  exact (hC r hr _ (ha.smul h1) x).trans
    (mul_le_mul_right ((hC r hr a ha x).trans (mul_le_mul_right (hA x) _)) _)

end MetricFrame.IsNeckTime

namespace LongNeck

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R n}
  {s' : R → ℝ} {F'' : MetricBundle T'' V} {b : R → V} {D D' : ℝ≥0}

omit [FiniteDimensional ℝ E''] in
/-- The part of a glued section on the left half. -/
private theorem isSmoothAt_and_orderSize_le (X : LongNeck T' s T'' s' T r)
    (hF' : F'.IsIdentification F X.left) (ha : F'.IsSmooth a)
    (hD : ∀ x, F'.orderSize 2
      (fun x => neckLeft (s x / r - 1) • neckLeft (s x / r - 1) • a x) x ≤ D) (y : M) :
    F.IsSmoothAt (fun y => X.weight y • a (X.left.symm y)) y ∧
      F.orderSize 2 (fun y => X.weight y • a (X.left.symm y)) y ≤ D := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  have h := X.isSharedCutoff
  set f : M → V := fun y => X.weight y • a (X.left.symm y)
  by_cases hy : y ∈ X.left.target
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ X.left.source, X.left x = y :=
      ⟨_, X.left.map_target hy, X.left.right_inv hy⟩
    have h1 : f ∘ X.left =ᶠ[𝓝 x]
        fun x => neckLeft (s x / r - 1) • neckLeft (s x / r - 1) • a x := by
      filter_upwards [X.left.open_source.mem_nhds hx] with z hz
      show X.weight (X.left z) • a (X.left.symm (X.left z)) = _
      rw [X.left.left_inv hz, weight, h.apply_eq z hz, sq, mul_smul]
    have h2 : F.IsSmoothAt f (X.left x) := (hF'.isSmoothAt_comp_iff hx).1
      ((((ha.smul h.contMDiff).smul h.contMDiff).isSmoothAt x).congr_of_eventuallyEq h1)
    exact ⟨h2, (hF'.orderSize_comp 2 hx h2).symm.trans_le
      ((orderSize_congr_of_eventuallyEq 2 h1).trans_le (hD x))⟩
  · have h1 : y ∉ tsupport f := fun h' => hy (h.tsupport_subset' (closure_minimal
      (fun z (hz : f z ≠ 0) => subset_closure fun h0 => hz (by
        simp only [f, weight, h0, zero_pow two_ne_zero, zero_smul])) (isClosed_tsupport _) h'))
    exact ⟨(isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.1 h1),
      (orderSize_eq_zero_of_notMem_tsupport 2 h1).trans_le zero_le⟩

/-- **Glued sections** have bounded derivatives. -/
theorem orderSize_glue_le (X : LongNeck T' s T'' s' T r) (hF' : F'.IsIdentification F X.left)
    (hF'' : F''.IsIdentification F X.right) (ha : F'.IsSmooth a) (hb : F''.IsSmooth b)
    (hD : ∀ x, F'.orderSize 2
      (fun x => neckLeft (s x / r - 1) • neckLeft (s x / r - 1) • a x) x ≤ D)
    (hD' : ∀ x, F''.orderSize 2
      (fun x => neckLeft (s' x / r - 1) • neckLeft (s' x / r - 1) • b x) x ≤ D') (y : M) :
    F.orderSize 2 (X.glue a b) y ≤ (D + D' : ℝ≥0) := by
  have h1 := X.isSmoothAt_and_orderSize_le hF' ha hD
  have h2 := X.swap.isSmoothAt_and_orderSize_le hF'' hb hD'
  exact (orderSize_add_le 2 (isSmooth_iff.2 fun y => (h1 y).1) (isSmooth_iff.2 fun y => (h2 y).1)
    y).trans (add_le_add (h1 y).2 (h2 y).2)

end LongNeck

end FurtherProofs.InstantonKnot
