/-
The parts of the tangent vectors at an irreducible connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Horizontal

/-!
# Vertical and horizontal parts

The vertical and the horizontal part of a tangent vector at an irreducible connection are linear in
the vector, and so is the curvature of the horizontal vectors.  They are carried along by gauge
transformations.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.horizontalPart_covForm`: covariant derivatives
  have no horizontal part.
* `FurtherProofs.InstantonKnot.QuaternionBundle.horizontalPart_gaugeTransform`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.verticalCurvature_gaugeTransform`: gauge
  transformations.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A b b' c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u ξ : M → ℍ[ℝ]}

/-- The brackets of the values of two forms are a smooth section. -/
theorem isSmooth_sum_lie (hb : F.forms.IsSmooth b) (hc : F.forms.IsSmooth c) :
    F.IsSmooth fun x => ∑ i, ⁅b x i, c x i⁆ := by
  have h := (isSmooth_covDivergence hb hc).sub
    (isSmooth_covDivergence (F := F) MetricBundle.isSmooth_zero hc)
  refine (congrArg F.IsSmooth (funext fun x => ?_)).mp h
  simp [covDivergence, Ring.lie_def]

theorem isConnection_covForm (hA : F.IsConnection A) (hξ : F.IsSmooth ξ)
    (hξ0 : ∀ x, (ξ x).re = 0) : F.IsConnection (F.covForm A ξ) :=
  ⟨isSmooth_covForm hA.1 hξ, fun x => re_covForm A (hξ.isDiffAt x) hξ0⟩

/-- The covariant divergence at a gauge transform. -/
theorem covDivergence_conjForm {x : M} (hb : F.forms.IsDiffAt b x) (hu : F.IsSmoothAt u x)
    (h0 : u x ≠ 0) : F.covDivergence (F.gaugeTransform u A) (conjForm u b) x =
      (u x)⁻¹ * F.covDivergence A b x * u x :=
  divergence_conjForm_add hb hu h0

omit [FiniteDimensional ℝ E] in
/-- Gauge transforms of irreducible connections are irreducible. -/
theorem IsIrreducible.gaugeTransform (hA : F.IsIrreducible A) (hu : u ∈ F.gaugeGroup) :
    F.IsIrreducible (F.gaugeTransform u A) := by
  intro f hf hf0 h
  have h0 := ne_zero_of_mem_gaugeGroup hu
  have hv := inv_mem_gaugeGroup hu
  let g : M → ℍ[ℝ] := fun x => u x * f x * (u x)⁻¹
  have hg : F.IsSmooth g := isSmooth_mul (isSmooth_mul hu.1 hf) hv.1
  have hg0 (x : M) : (g x).re = 0 := by
    rw [PropertyP.re_mul_comm, inv_mul_cancel_left₀ (h0 x), hf0]
  have h1 (x : M) : (u x)⁻¹ * g x * u x = f x := by
    simp only [g, mul_assoc, inv_mul_cancel₀ (h0 x), mul_one, inv_mul_cancel_left₀ (h0 x)]
  have h2 : g = 0 := hA g hg hg0 (funext fun x => PiLp.ext fun i => by
    have h3 := covForm_gaugeTransform (A := A) (hu.1.isSmoothAt x) (h0 x) (hg.isDiffAt x) i
    rw [funext h1, h] at h3
    have h4 := congrArg (fun q => u x * q * (u x)⁻¹) h3
    simpa [mul_assoc, h0 x] using h4.symm)
  exact funext fun x => by rw [← h1, h2, Pi.zero_apply, mul_zero, zero_mul]

omit [TopologicalSpace M] in
private theorem re_sum_lie (b c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M) :
    (((2 : ℝ) • fun x => ∑ i, ⁅b x i, c x i⁆) x).re = 0 :=
  imaginary.smul_mem 2 (sum_mem fun i _ => by
    show (⁅b x i, c x i⁆).re = 0
    rw [Ring.lie_def, Quaternion.re_sub, PropertyP.re_mul_comm, sub_self])

variable [T.HasGreen] (hA : F.IsConnection A) (hirr : F.IsIrreducible A)
include hA hirr

theorem gaugePart_covForm (hξ : F.IsSmooth ξ) (hξ0 : ∀ x, (ξ x).re = 0) :
    F.gaugePart A (F.covForm A ξ) = ξ :=
  (eq_green hA.1 hirr hξ hξ0 fun _ => rfl).symm

theorem horizontalPart_covForm (hξ : F.IsSmooth ξ) (hξ0 : ∀ x, (ξ x).re = 0) :
    F.horizontalPart A (F.covForm A ξ) = 0 := by
  funext x
  rw [horizontalPart, gaugePart_covForm hA hirr hξ hξ0, sub_self, Pi.zero_apply]

theorem horizontalPart_add (hb : F.IsConnection b) (hc : F.IsConnection c) :
    F.horizontalPart A (b + c) = F.horizontalPart A b + F.horizontalPart A c := by
  funext x
  have h : F.covForm A (F.gaugePart A b + F.gaugePart A c) = _ :=
    covForm_add A (isSmooth_green _) (isSmooth_green _)
  rw [horizontalPart, gaugePart_add hA.1 hirr hb hc, h]
  exact add_sub_add_comm ..

theorem horizontalPart_smul (hb : F.IsConnection b) (r : ℝ) :
    F.horizontalPart A (r • b) = r • F.horizontalPart A b := by
  funext x
  have h : F.covForm A (r • F.gaugePart A b) = _ := covForm_smul A (isSmooth_green _) r
  rw [horizontalPart, gaugePart_smul hA.1 hirr hb r, h]
  exact (smul_sub r _ _).symm

/-- The curvature is additive in the first form. -/
theorem verticalCurvature_add (hb : F.IsConnection b) (hb' : F.IsConnection b')
    (hc : F.IsConnection c) : F.verticalCurvature A (b + b') c =
      F.verticalCurvature A b c + F.verticalCurvature A b' c := by
  refine (congrArg (F.green A) (funext fun x => ?_)).trans (green_add hA.1 hirr
    ((isSmooth_sum_lie hb.1 hc.1).const_smul 2) (re_sum_lie b c)
      ((isSmooth_sum_lie hb'.1 hc.1).const_smul 2) (re_sum_lie b' c))
  simp only [Pi.add_apply, PiLp.add_apply, Ring.lie_def, add_mul, mul_add,
    ← smul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by abel)

theorem verticalCurvature_smul (hb : F.IsConnection b) (hc : F.IsConnection c) (r : ℝ) :
    F.verticalCurvature A (r • b) c = r • F.verticalCurvature A b c := by
  refine (congrArg (F.green A) (funext fun x => ?_)).trans (green_smul hA.1 hirr
    ((isSmooth_sum_lie hb.1 hc.1).const_smul 2) (re_sum_lie b c) r)
  simp only [Pi.smul_apply, PiLp.smul_apply, Ring.lie_def, smul_mul_assoc, mul_smul_comm,
    ← smul_sub, ← Finset.smul_sum]
  exact smul_comm ..

theorem verticalCurvature_swap (hb : F.IsConnection b) (hc : F.IsConnection c) :
    F.verticalCurvature A c b = -F.verticalCurvature A b c := by
  refine ((congrArg (F.green A) (funext fun x => ?_)).trans (green_smul hA.1 hirr
    ((isSmooth_sum_lie hb.1 hc.1).const_smul 2) (re_sum_lie b c) (-1))).trans (neg_one_smul ℝ _)
  rw [Pi.smul_apply, neg_one_smul, ← Pi.neg_apply]
  simp only [Pi.neg_apply, ← smul_neg, ← Finset.sum_neg_distrib, Ring.lie_def,
    neg_sub]

variable [BoundarylessManifold I M] [T2Space M]

theorem green_gaugeTransform (hu : u ∈ F.gaugeGroup) (hξ : F.IsSmooth ξ)
    (hξ0 : ∀ x, (ξ x).re = 0) : F.green (F.gaugeTransform u A) (fun x => (u x)⁻¹ * ξ x * u x) =
      fun x => (u x)⁻¹ * F.green A ξ x * u x := by
  have h0 := ne_zero_of_mem_gaugeGroup hu
  have hv := inv_mem_gaugeGroup hu
  have hg := isSmooth_green (F := F) (A := A) ξ
  refine (eq_green (hA.gaugeTransform hu).1 (hirr.gaugeTransform hu)
    (isSmooth_mul (isSmooth_mul hv.1 hg) hu.1) (fun x => ?_) fun x => ?_).symm
  · rw [PropertyP.re_mul_comm, mul_inv_cancel_left₀ (h0 x), re_green]
  · have h1 : F.covForm (F.gaugeTransform u A) (fun x => (u x)⁻¹ * F.green A ξ x * u x) =
        conjForm u (F.covForm A (F.green A ξ)) := funext fun y => PiLp.ext fun i =>
      covForm_gaugeTransform (hu.1.isSmoothAt y) (h0 y) (hg.isDiffAt y) i
    rw [h1, covDivergence_conjForm ((isSmooth_covForm hA.1 hg).isDiffAt x) (hu.1.isSmoothAt x)
      (h0 x), covDivergence_covForm_green hA.1 hirr hξ hξ0]

/-- The vertical part at a gauge transform. -/
theorem gaugePart_gaugeTransform (hu : u ∈ F.gaugeGroup) (hb : F.IsConnection b) :
    F.gaugePart (F.gaugeTransform u A) (conjForm u b) =
      fun x => (u x)⁻¹ * F.gaugePart A b x * u x := by
  have h1 : F.covDivergence (F.gaugeTransform u A) (conjForm u b) =
      fun x => (u x)⁻¹ * F.covDivergence A b x * u x := funext fun x =>
    covDivergence_conjForm (hb.1.isDiffAt x) (hu.1.isSmoothAt x) (ne_zero_of_mem_gaugeGroup hu x)
  rw [gaugePart, h1]
  exact green_gaugeTransform hA hirr hu (isSmooth_covDivergence hA.1 hb.1)
    fun x => re_covDivergence (hb.1.isDiffAt x) hb.2

theorem horizontalPart_gaugeTransform (hu : u ∈ F.gaugeGroup) (hb : F.IsConnection b) :
    F.horizontalPart (F.gaugeTransform u A) (conjForm u b) = conjForm u (F.horizontalPart A b) := by
  funext x
  ext i : 1
  have h1 := covForm_gaugeTransform (A := A) (hu.1.isSmoothAt x) (ne_zero_of_mem_gaugeGroup hu x)
    ((isSmooth_green (F := F) (A := A) (F.covDivergence A b)).isDiffAt x) i
  rw [horizontalPart, gaugePart_gaugeTransform hA hirr hu hb, PiLp.sub_apply]
  exact (congrArg _ h1).trans (by simp [conjForm, horizontalPart, gaugePart, mul_sub, sub_mul])

theorem verticalCurvature_gaugeTransform (hu : u ∈ F.gaugeGroup) (hb : F.IsConnection b)
    (hc : F.IsConnection c) :
    F.verticalCurvature (F.gaugeTransform u A) (conjForm u b) (conjForm u c) =
      fun x => (u x)⁻¹ * F.verticalCurvature A b c x * u x := by
  have h1 : (fun x => (2 : ℝ) • ∑ i, ⁅conjForm u b x i, conjForm u c x i⁆) =
      fun x => (u x)⁻¹ * ((2 : ℝ) • fun x => ∑ i, ⁅b x i, c x i⁆) x * u x := funext fun x => by
    rw [Pi.smul_apply, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    simp only [conjForm, Ring.lie_def, mul_sub, sub_mul, mul_assoc,
      mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup hu x)]
  rw [verticalCurvature, h1]
  exact green_gaugeTransform hA hirr hu ((isSmooth_sum_lie hb.1 hc.1).const_smul 2)
    (re_sum_lie b c)

end FurtherProofs.InstantonKnot.QuaternionBundle
