/-
Connections on a four-manifold, replaced by a given solution far out on an end.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Density
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Defect
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.GaugeSequence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.CurvatureSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HeldGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Interpolation
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.RoughTerms

/-!
# Cutting at a quiet place of an end

On an end let the solution `A` of the perturbed equation of anti-self-duality be close to a given
solution `X` for a while, up to a gauge transformation.  Then `A` can be replaced by a transform of
`X` from there on.  The result solves the equation up to an error which is bounded by the distance
of `A` and `X`, and the gauge transformation does not depend on the time far out.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.enorm_lineMap_le`: the error of the equation between
  two solutions.
* `FurtherProofs.InstantonKnot.Perturbation.exists_isConnection_eq_gaugeTransform`: transforms of
  solutions on an end.
* `FurtherProofs.InstantonKnot.Perturbation.exists_quietCut`: the replacement.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold AffineMap
open FurtherProofs.PropertyP (FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The error of a sum between two vanishing sums. -/
private theorem add_eq_of_add_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a b p q c r : V} (t : ℝ) (ha : a + p = 0) (hb : b + q = 0) :
    c + r = c - lineMap a b t + (r - lineMap p q t) := by
  rw [eq_neg_of_add_eq_zero_left ha, eq_neg_of_add_eq_zero_left hb, lineMap_apply_module,
    lineMap_apply_module]
  module

/-- Factors between zero and one do not increase the norm. -/
private theorem enorm_smul_le_of_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : ℝ}
    (hc : c ∈ Icc 0 1) (v : V) : ‖c • v‖ₑ ≤ ‖v‖ₑ := by
  rw [enorm_smul, Real.enorm_of_nonneg hc.1]
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 hc.2)

/-- Points near both ends of a segment are near its points. -/
private theorem enorm_sub_lineMap_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p q r : V) {t : ℝ} (ht : t ∈ Icc 0 1) : ‖r - lineMap p q t‖ₑ ≤ ‖r - p‖ₑ + ‖r - q‖ₑ := by
  have h1 : r - lineMap p q t = (1 - t) • (r - p) + t • (r - q) := by
    rw [lineMap_apply_module]
    module
  rw [h1]
  exact (enorm_add_le _ _).trans (add_le_add
    (enorm_smul_le_of_mem ⟨by linarith [ht.2], by linarith [ht.1]⟩ _) (enorm_smul_le_of_mem ht _))

/-- Levels of the positive part of a function. -/
private theorem eq_of_max_eq {a b : ℝ} (h : max 0 a = max 0 b) (hb : 0 < b) : a = b := by
  rw [max_eq_right hb.le] at h
  rcases le_total a 0 with h0 | h0
  · exact absurd ((max_eq_left h0).symm.trans h) hb.ne
  · exact (max_eq_right h0).symm.trans h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A cut-off between two times. -/
private theorem exists_timeCutoff {s : M → ℝ} (hs : ContMDiff I 𝓘(ℝ) ∞ s) {a b : ℝ} (hab : a < b) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ tsupport χ ⊆ {x | a < s x} ∧ ∀ x, b ≤ s x → χ x = 1 := by
  have hd : 0 < (b - a) / 2 := by linarith
  refine ⟨fun x => Real.smoothTransition ((s x - (a + b) / 2) / ((b - a) / 2)),
    (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)).comp_contMDiff hs,
    (closure_minimal (fun x hx => ?_)
      (isClosed_le continuous_const hs.continuous)).trans fun x (hx : (a + b) / 2 ≤ s x) => ?_,
    fun x hx => Real.smoothTransition.one_of_one_le ?_⟩
  · by_contra h1
    have h2 : s x < (a + b) / 2 := not_le.1 h1
    exact hx (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le))
  · show a < s x
    linarith
  · rw [one_le_div hd]
    linarith

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The connections between two connections. -/
theorem QuaternionBundle.IsConnection.lineMap {A B : M → FormSpace} {φ : M → ℝ}
    (hA : F.IsConnection A) (hB : F.IsConnection B) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    F.IsConnection fun y => AffineMap.lineMap (A y) (B y) (φ y) := by
  convert hA.add ((hB.sub hA).smul hφ) using 2 with y
  rw [lineMap_apply_module', add_comm]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **The terms of a connection and of its transform** at a level of a function over which the
perturbation is local. -/
theorem Perturbation.IsLocalOver.toFun_mul_eq {P : Perturbation F} {π : M → ℝ}
    (h : P.IsLocalOver π) {A B : M → FormSpace} (hA : F.IsConnection A) (hB : F.IsConnection B)
    {f : M → ℍ[ℝ]} (hf : F.IsSmooth f) {x : M} (h0 : ∀ y, π y = π x → F.defect A B f y = 0)
    (i : Fin 4) : f x * P.toFun B x i = P.toFun A x i * f x := by
  have h1 := P.enorm_mul_sub_le x hA hB hf
  have h2 : P.majorant.toFun (fun y => ‖F.defect A B f y‖ₑ) x = 0 := h.majorant_eq_zero h0
  have h3 := h1.trans_eq h2
  rw [nonpos_iff_eq_zero, enorm_eq_zero] at h3
  exact sub_eq_zero.1 (congrArg (fun a : FormSpace => a i) h3)

variable [BoundarylessManifold I M]

/-- **The error of the equation between two solutions** is bounded by their distance. -/
theorem Perturbation.enorm_lineMap_le {P : Perturbation F} {A B : M → FormSpace} {φ : M → ℝ}
    {x : M} (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ01 : ∀ y, φ y ∈ Icc 0 1) {D m : ℝ≥0}
    (hD : ∀ i, |frameDeriv T.frame i φ x| ≤ D) (hm : ‖B x - A x‖ ≤ m)
    (hA0 : selfDualForm (F.selfDualCurvature A) x + P.toFun A x = 0)
    (hB0 : selfDualForm (F.selfDualCurvature B) x + P.toFun B x = 0) :
    ‖selfDualForm (F.selfDualCurvature fun y => lineMap (A y) (B y) (φ y)) x +
        P.toFun (fun y => lineMap (A y) (B y) (φ y)) x‖ₑ ≤
      (12 * (D + m) : ℝ≥0) * ‖B x - A x‖ₑ + 2 * P.majorant.toFun (fun y => ‖B y - A y‖ₑ) x := by
  set C : M → FormSpace := fun y => lineMap (A y) (B y) (φ y)
  have hC : F.IsConnection C := hA.lineMap hB hφ
  have h1 : ‖selfDualForm (F.selfDualCurvature C) x - lineMap (selfDualForm
      (F.selfDualCurvature A) x) (selfDualForm (F.selfDualCurvature B) x) (φ x)‖ₑ ≤
        (12 * (D + m) : ℝ≥0) * ‖B x - A x‖ₑ := by
    have h3 : selfDualForm (F.selfDualCurvature C) x - lineMap (selfDualForm
        (F.selfDualCurvature A) x) (selfDualForm (F.selfDualCurvature B) x) (φ x) =
          selfDualForm (fun i x => F.selfDualCurvature C i x - lineMap (F.selfDualCurvature A i x)
            (F.selfDualCurvature B i x) (φ x)) x := by
      ext i : 1
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [selfDualForm, lineMap_apply_module]
    have h4 (i : Fin 3) : ‖F.selfDualCurvature C i x - lineMap (F.selfDualCurvature A i x)
        (F.selfDualCurvature B i x) (φ x)‖ₑ ≤ (4 * (D + m) : ℝ≥0) * ‖B x - A x‖ₑ := by
      have h5 := QuaternionBundle.norm_selfDualCurvature_lineMap_sub_le (hA.1.isDiffAt x)
        (hB.1.isDiffAt x) (hφ.mdifferentiableAt (by simp)) (hφ01 x) hD hm i
      have h6 : ‖F.selfDualCurvature C i x - lineMap (F.selfDualCurvature A i x)
        (F.selfDualCurvature B i x) (φ x)‖₊ ≤ 4 * (D + m) * ‖B x - A x‖₊ := h5
      exact (ENNReal.coe_le_coe.2 h6).trans_eq (ENNReal.coe_mul _ _)
    rw [h3]
    refine (PropertyP.enorm_selfDualForm_le _ _).trans
      ((Finset.sum_le_sum fun i _ => h4 i).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    congr 1
    push_cast
    ring
  have h2 : ‖P.toFun C x - lineMap (P.toFun A x) (P.toFun B x) (φ x)‖ₑ ≤
      2 * P.majorant.toFun (fun y => ‖B y - A y‖ₑ) x := by
    refine (enorm_sub_lineMap_le _ _ _ (hφ01 x)).trans ?_
    rw [two_mul]
    refine add_le_add ((Perturbation.enorm_toFun_sub_le hC hA x).trans (P.majorant.mono ?_ x))
      ((Perturbation.enorm_toFun_sub_le hC hB x).trans (P.majorant.mono ?_ x)) <;> intro y
    · show ‖lineMap (A y) (B y) (φ y) - A y‖ₑ ≤ ‖B y - A y‖ₑ
      rw [lineMap_apply_module', add_sub_cancel_right]
      exact enorm_smul_le_of_mem (hφ01 y) _
    · have h3 : lineMap (A y) (B y) (φ y) - B y = (1 - φ y) • (A y - B y) := by
        rw [lineMap_apply_module]
        module
      show ‖lineMap (A y) (B y) (φ y) - B y‖ₑ ≤ ‖B y - A y‖ₑ
      rw [h3, ← neg_sub (A y), enorm_neg]
      exact enorm_smul_le_of_mem ⟨by linarith [(hφ01 y).2], by linarith [(hφ01 y).1]⟩ _
  rw [add_eq_of_add_eq_zero (φ x) hA0 hB0]
  exact (enorm_add_le _ _).trans (add_le_add h1 h2)

variable [T2Space M]

/-- **Gauge transforms of solutions on an end**, extended to the manifold. -/
theorem Perturbation.exists_isConnection_eq_gaugeTransform {P : Perturbation F} {s : M → ℝ}
    (hs : ContMDiff I 𝓘(ℝ) ∞ s) (hP : P.IsLocalOver fun x => max 0 (s x)) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) {u : M → ℍ[ℝ]} (hu : ∀ x, a < s x → F.IsSmoothAt u x ∧ ‖u x‖ = 1)
    {X : M → FormSpace} (hX : F.IsConnection X)
    (hX0 : ∀ x, a < s x → selfDualForm (F.selfDualCurvature X) x + P.toFun X x = 0) :
    ∃ B : M → FormSpace, F.IsConnection B ∧ (∀ x, b ≤ s x → B x = F.gaugeTransform u X x) ∧
      ∀ x, b < s x → selfDualForm (F.selfDualCurvature B) x + P.toFun B x = 0 := by
  obtain ⟨χ, hχ, hχs, hχ1⟩ := exists_timeCutoff hs hab
  have hO (a : ℝ) : IsOpen {x | a < s x} := isOpen_lt continuous_const hs.continuous
  have hu' {x : M} (hx : a < s x) := hX.isSmoothAt_gaugeTransform
    (((hO a).eventually_mem hx).mono fun y hy => hu y hy)
  have h0 {x : M} (hx : ¬ a < s x) : χ =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 (mt (@hχs x) hx)
  set B : M → FormSpace := fun x => χ x • F.gaugeTransform u X x
  set f : M → ℍ[ℝ] := fun x => χ x • u x
  have hB : F.IsConnection B := by
    refine ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x i => ?_⟩ <;> by_cases hx : a < s x
    · exact MetricBundle.IsSmoothAt.smul (hχ x) (hu' hx).1
    · exact (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq
        ((h0 hx).mono fun y hy => by simp [B, hy])
    · show (χ x • F.gaugeTransform u X x i).re = 0
      rw [Quaternion.re_smul, (hu' hx).2, smul_zero]
    · simp [B, (h0 hx).eq_of_nhds]
  have hf : F.IsSmooth f := by
    refine MetricBundle.isSmooth_iff.2 fun x => ?_
    by_cases hx : a < s x
    · exact MetricBundle.IsSmoothAt.smul (hχ x) (hu x hx).1
    · exact (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq
        ((h0 hx).mono fun y hy => by simp [f, hy])
  have hBu (x : M) (hx : b ≤ s x) : B x = F.gaugeTransform u X x := by
    show χ x • F.gaugeTransform u X x = _
    rw [hχ1 x hx, one_smul]
  refine ⟨B, hB, hBu, fun x hx => ?_⟩
  have hu0 {y : M} (hy : a < s y) : u y ≠ 0 := norm_ne_zero_iff.1 ((hu y hy).2 ▸ one_ne_zero)
  have h1 : B =ᶠ[𝓝 x] F.gaugeTransform u X := ((hO b).eventually_mem hx).mono fun y hy =>
    hBu y (le_of_lt hy)
  have h2 (i : Fin 4) : P.toFun B x i = (u x)⁻¹ * P.toFun X x i * u x := by
    have h3 := hP.toFun_mul_eq hX hB hf (x := x) (fun y hy => ?_) i
    · have h4 : f x = u x := by simp [f, hχ1 x hx.le]
      rw [mul_assoc, ← h4, ← h3, ← mul_assoc, h4, inv_mul_cancel₀ (hu0 (hab.trans hx)), one_mul]
    · have hyb : b < s y := eq_of_max_eq hy (ha.trans_lt (hab.trans hx)) ▸ hx
      have h3 : f =ᶠ[𝓝 y] u := ((hO b).eventually_mem hyb).mono fun z hz => by
        simp [f, hχ1 z (le_of_lt hz)]
      rw [← QuaternionBundle.defect_gaugeTransform (F := F) (A := X) (hu0 (hab.trans hyb))]
      ext i : 1
      rw [QuaternionBundle.defect_apply, QuaternionBundle.defect_apply, h3.eq_of_nhds,
        hBu y hyb.le, MetricBundle.deriv_congr_of_eventuallyEq h3]
  have h3 (i : Fin 3) : F.selfDualCurvature B i x = (u x)⁻¹ * F.selfDualCurvature X i x * u x := by
    rw [← QuaternionBundle.selfDualCurvature_gaugeTransform (hX.1.isDiffAt x)
      (hu x (hab.trans hx)).1 (hu0 (hab.trans hx))]
    simp only [QuaternionBundle.selfDualCurvature, QuaternionBundle.curvature_congr h1]
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (zero_add _).trans (P.apply_zero x hB)
  · have h4 : F.selfDualCurvature X i x + P.toFun X x i.succ = 0 :=
      congrArg (fun a : FormSpace => a i.succ) (hX0 x (hab.trans hx))
    show F.selfDualCurvature B i x + P.toFun B x i.succ = 0
    rw [h2, h3, ← add_mul, ← mul_add, h4, mul_zero, zero_mul]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {e : T.End J}
  {F' : QuaternionBundle e.frame} {s : M → ℝ} {c d : ℝ}

/-- **Cutting at a quiet place of an end.**  Let the solution `A` be close to the solution `X` for a
while, up to a gauge transformation.  Then `A` can be replaced by a transform of `X` from there on,
by a gauge transformation which does not depend on the time. -/
theorem Perturbation.exists_quietCut {P : Perturbation F}
    (hF : F'.toMetricBundle.cylinder.IsIdentification F.toMetricBundle e.map)
    (hs : T.IsNeckTime s) (hd : 0 ≤ d)
    (hs1 : ∀ p, d < e.sign * p.1 → s (e.map p) = e.sign * p.1 - d)
    (hs2 : ∀ x, 0 < s x → ∃ p, d < e.sign * p.1 ∧ e.map p = x)
    (hP : P.IsLocalOver fun x => max 0 (s x))
    {X A : M → FormSpace} (hX : F.IsConnection X)
    (hX0 : ∀ x, 0 < s x → selfDualForm (F.selfDualCurvature X) x + P.toFun X x = 0)
    (hA : F.IsConnection A)
    (hA0 : ∀ x, s x ∈ Ioo (c - 1) (c + 1) →
      selfDualForm (F.selfDualCurvature A) x + P.toFun A x = 0)
    (hc : 1 ≤ c) {w : M → ℍ[ℝ]} {ε : ℝ≥0} (hε : ε ≤ 1)
    (hw : ∀ x, s x ∈ Ioo (c - 1) (c + 1) → F.IsSmoothAt w x ∧ ‖w x‖ = 1 ∧
      ‖F.gaugeTransform w A x - X x‖ ≤ ε) :
    ∃ (A' : M → FormSpace) (u : M → ℍ[ℝ]) (v : e.Slice → ℍ[ℝ]), F.IsConnection A' ∧
      v ∈ F'.gaugeGroup ∧ (∀ x, c - 1 < s x → F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧
      (∀ x, s x ≤ c + 3 / 4 → u x = w x) ∧
      (∀ x, c + 7 / 8 ≤ s x → u x = v (e.map.symm x).2) ∧
      (∀ x, s x ≤ c → A' x = A x) ∧
      (∀ x, s x ∈ Icc c (c + 1 / 2) →
        ‖F.gaugeTransform u A' x - X x‖ ≤ ‖F.gaugeTransform w A x - X x‖) ∧
      (∀ x, c + 1 / 2 ≤ s x → F.gaugeTransform u A' x = X x) ∧
      (∀ x, s x < c → selfDualForm (F.selfDualCurvature A') x + P.toFun A' x =
        selfDualForm (F.selfDualCurvature A) x + P.toFun A x) ∧
      (∀ x, c + 1 / 2 < s x → selfDualForm (F.selfDualCurvature A') x + P.toFun A' x = 0) ∧
      ∀ x, c ≤ s x → ‖selfDualForm (F.selfDualCurvature A') x + P.toFun A' x‖ ≤
        (60 + 8 * P.majorant.bound) * ε := by
  obtain ⟨u, v, hv, hu, huw, huv⟩ := QuaternionBundle.exists_heldGauge hF hs.contMDiff hd hs1 hs2 hc
    fun x hx => ⟨(hw x hx).1, (hw x hx).2.1⟩
  have hlt (a : ℝ) : IsOpen {x | a < s x} := isOpen_lt continuous_const hs.contMDiff.continuous
  have hgt (a : ℝ) : IsOpen {x | s x < a} := isOpen_lt hs.contMDiff.continuous continuous_const
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hu0 {x : M} (hx : c - 1 < s x) : u x ≠ 0 := norm_ne_zero_iff.1 ((hu x hx).2 ▸ one_ne_zero)
  obtain ⟨B, hB, hBX, hB0⟩ := exists_isConnection_eq_gaugeTransform hs.contMDiff hP (a := c - 1)
    (b := c - 1 / 4) (sub_nonneg.2 hc) (by linarith) (u := fun x => (u x)⁻¹)
    (fun x hx => ⟨QuaternionBundle.isSmoothAt_inv (hu x hx).1 (hu0 hx),
      by rw [norm_inv, (hu x hx).2, inv_one]⟩) hX
    fun x hx => hX0 x ((sub_nonneg.2 hc).trans_lt hx)
  -- the transform of `B` is the solution `X`
  have hcongr {f g : M → ℍ[ℝ]} {x : M} (C : M → FormSpace) (h : f =ᶠ[𝓝 x] g) :
      F.gaugeTransform f C x = F.gaugeTransform g C x := PiLp.ext fun i => by
    rw [QuaternionBundle.gaugeTransform_apply, QuaternionBundle.gaugeTransform_apply,
      h.eq_of_nhds, MetricBundle.deriv_congr_of_eventuallyEq h]
  have huB {x : M} (hx : c - 1 / 4 ≤ s x) : F.gaugeTransform u B x = X x := by
    have hx1 : c - 1 < s x := by linarith
    have h1 : F.gaugeTransform u B x =
        F.gaugeTransform u (F.gaugeTransform (fun x => (u x)⁻¹) X) x := PiLp.ext fun i => by
      rw [QuaternionBundle.gaugeTransform_apply, QuaternionBundle.gaugeTransform_apply, hBX x hx]
    have h2 : (fun x => (u x)⁻¹) * u =ᶠ[𝓝 x] 1 :=
      ((hlt (c - 1)).eventually_mem hx1).mono fun y hy => inv_mul_cancel₀ (hu0 hy)
    rw [h1, ← QuaternionBundle.gaugeTransform_mul_apply
      (QuaternionBundle.isSmoothAt_inv (hu x hx1).1 (hu0 hx1)).isDiffAt (hu x hx1).1.isDiffAt
      (inv_ne_zero (hu0 hx1)), hcongr X h2, QuaternionBundle.gaugeTransform_one]
  have huw' {x : M} (hx : s x ≤ c + 1 / 2) : F.gaugeTransform u A x = F.gaugeTransform w A x :=
    hcongr A (((hgt (c + 3 / 4)).eventually_mem (show s x < c + 3 / 4 by linarith)).mono
      fun y hy => huw y (le_of_lt hy))
  have hAB {x : M} (hx : s x ∈ Icc c (c + 1 / 2)) :
      ‖A x - B x‖ = ‖F.gaugeTransform w A x - X x‖ := by
    rw [← huw' hx.2, ← huB (by linarith [hx.1]),
      QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform (hu x (by linarith [hx.1])).2]
  -- the cut-off
  set ψ : ℝ → ℝ := fun t => Real.smoothTransition (2 * (t - c))
  set φ : M → ℝ := fun x => ψ (s x)
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).comp_contMDiff hs.contMDiff
  have hφ01 (x : M) : φ x ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hφ0 {x : M} (hx : s x ≤ c) : φ x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hφ1 {x : M} (hx : c + 1 / 2 ≤ s x) : φ x = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hD (x : M) (i : Fin 4) : |frameDeriv T.frame i φ x| ≤ (4 : ℝ≥0) := by
    have h1 : HasDerivAt ψ (_root_.deriv Real.smoothTransition (2 * (s x - c)) * (2 * 1)) (s x) :=
      HasDerivAt.comp (h := fun t => 2 * (t - c)) (s x)
        (((Real.smoothTransition.contDiffAt (n := 1)).differentiableAt (by simp)).hasDerivAt)
        (((hasDerivAt_id (s x)).sub_const c).const_mul 2)
    have h2 : |frameDeriv T.frame i s x| ≤ 1 := (sq_le_one_iff_abs_le_one _).1
      ((Finset.single_le_sum (f := fun i => frameDeriv T.frame i s x ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (hs.sum_sq_frameDeriv_le x))
    have h3 : |_root_.deriv Real.smoothTransition (2 * (s x - c))| ≤ 2 := by
      rw [abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]
      exact Real.deriv_smoothTransition_le_two _
    rw [PropertyP.frameDeriv_comp_real h1.differentiableAt
      (hs.contMDiff.mdifferentiableAt (by simp)), h1.deriv, abs_mul, abs_mul]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)) h2 (abs_nonneg _)
      (by positivity)).trans_eq ?_
    norm_num
  set A' : M → FormSpace := fun y => lineMap (A y) (B y) (φ y) with hA'd
  have hA' : F.IsConnection A' := hA.lineMap hB hφ
  have hA'0 {x : M} (hx : s x ≤ c) : A' x = A x := by simp [hA'd, hφ0 hx]
  have hA'1 {x : M} (hx : c + 1 / 2 ≤ s x) : A' x = B x := by simp [hA'd, hφ1 hx]
  -- the equation before and behind the change
  have hterm {C : M → FormSpace} (hC : F.IsConnection C) {x : M} (h1 : A' =ᶠ[𝓝 x] C)
      (h2 : ∀ y, max 0 (s y) = max 0 (s x) → A' y = C y) :
      selfDualForm (F.selfDualCurvature A') x + P.toFun A' x =
        selfDualForm (F.selfDualCurvature C) x + P.toFun C x := by
    rw [hP.toFun_eq hA' hC h2]
    simp only [selfDualForm, QuaternionBundle.selfDualCurvature,
      QuaternionBundle.curvature_congr h1]
  have hbefore (x : M) (hx : s x < c) : selfDualForm (F.selfDualCurvature A') x + P.toFun A' x =
      selfDualForm (F.selfDualCurvature A) x + P.toFun A x :=
    hterm hA (((hgt c).eventually_mem hx).mono fun y hy => hA'0 (le_of_lt hy)) fun y hy =>
      hA'0 ((le_max_right 0 (s y)).trans (hy.trans_le (max_le hc0.le hx.le)))
  have hbehind (x : M) (hx : c + 1 / 2 < s x) :
      selfDualForm (F.selfDualCurvature A') x + P.toFun A' x = 0 := by
    rw [hterm hB (((hlt (c + 1 / 2)).eventually_mem hx).mono fun y hy => hA'1 (le_of_lt hy))
      fun y hy => hA'1 (eq_of_max_eq hy (by linarith) ▸ hx.le)]
    exact hB0 x (by linarith)
  refine ⟨A', u, v, hA', hv, hu, huw, huv, fun x hx => hA'0 hx, fun x hx => ?_, fun x hx => ?_,
    hbefore, hbehind, ?_⟩
  · rw [← hAB hx, ← huB (by linarith [hx.1]),
      QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform (hu x (by linarith [hx.1])).2]
    have h1 : A' x - B x = (1 - φ x) • (A x - B x) := by
      show lineMap (A x) (B x) (φ x) - B x = _
      rw [lineMap_apply_module]
      module
    rw [h1, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (abs_le.2 ⟨by linarith [(hφ01 x).2], by linarith [(hφ01 x).1]⟩)
  · rw [← huB (by linarith)]
    ext i : 1
    rw [QuaternionBundle.gaugeTransform_apply, QuaternionBundle.gaugeTransform_apply, hA'1 hx]
  · -- the error
    set err : M → FormSpace := fun x => selfDualForm (F.selfDualCurvature A') x + P.toFun A' x
    set S : Set M := {x | s x ∈ Icc c (c + 1 / 2)}
    set b : M → ℝ≥0∞ := S.indicator fun y => ‖B y - A y‖ₑ
    have hS : MeasurableSet S := hs.contMDiff.continuous.measurable measurableSet_Icc
    have hb : Measurable b :=
      (hB.1.stronglyMeasurable.sub hA.1.stronglyMeasurable).enorm.indicator hS
    have hbε (x : M) : b x ≤ ε := by
      by_cases hx : x ∈ S
      · have h1 : ‖B x - A x‖ ≤ ε := by
          rw [norm_sub_rev, hAB hx]
          exact (hw x ⟨by linarith [hx.1], by linarith [hx.2]⟩).2.2
        rw [show b x = ‖B x - A x‖ₑ from indicator_of_mem hx _, enorm_le_coe]
        exact h1
      · rw [show b x = 0 from indicator_of_notMem hx _]
        exact zero_le
    have hb1 : ∀ᵐ x ∂T.volume, P.majorant.toFun b x ≤ P.majorant.bound * ε := by
      have h1 := (P.majorant.eLpNorm_le hb le_top).trans (mul_le_mul_right
        ((eLpNorm_exponent_top (f := b)).trans_le (essSup_le_of_ae_le _ (ae_of_all _ hbε))) _)
      rw [eLpNorm_exponent_top] at h1
      filter_upwards [enorm_ae_le_eLpNormEssSup (P.majorant.toFun b) T.volume] with x hx
      exact hx.trans h1
    have key (x : M) (hx : c - 1 < s x) (hbx : P.majorant.toFun b x ≤ P.majorant.bound * ε) :
        ‖err x‖ ≤ (60 + 8 * P.majorant.bound) * ε := by
      by_cases hxS : x ∈ S
      · have h1 := Perturbation.enorm_lineMap_le (P := P) (D := 4) (m := ε) hA hB hφ hφ01 (hD x)
          (by rw [norm_sub_rev, hAB hxS]; exact (hw x ⟨hx, by linarith [hxS.2]⟩).2.2)
          (hA0 x ⟨hx, by linarith [hxS.2]⟩) (hB0 x (by linarith [hxS.1]))
        rw [hP _ b x fun y hy => (indicator_of_mem (s := S) (eq_of_max_eq hy
          (hc0.trans_le hxS.1) ▸ hxS : s y ∈ Icc c (c + 1 / 2)) _).symm] at h1
        have h2 : ‖B x - A x‖ₑ = b x := (indicator_of_mem hxS fun y => ‖B y - A y‖ₑ).symm
        have h3 := h1.trans (add_le_add (mul_le_mul_right (h2.trans_le (hbε x)) _)
          (mul_le_mul_right hbx 2))
        have h4 : ((12 * (4 + ε) : ℝ≥0) : ℝ≥0∞) * ε + 2 * (P.majorant.bound * ε) =
            ((12 * (4 + ε) + 2 * P.majorant.bound) * ε : ℝ≥0) := by
          push_cast
          ring
        rw [h4, enorm_le_coe] at h3
        have h5 : ‖err x‖ ≤ ((12 * (4 + ε) + 2 * P.majorant.bound) * ε : ℝ≥0) := h3
        refine h5.trans ?_
        push_cast
        gcongr
        · have h6 : (ε : ℝ) ≤ 1 := hε
          linarith
        · norm_num
      · have h1 : err x = 0 := by
          rcases lt_or_ge (s x) c with h | h
          · exact (hbefore x h).trans (hA0 x ⟨hx, by linarith⟩)
          · exact hbehind x (not_le.1 fun h' => hxS ⟨h, h'⟩)
        rw [h1, norm_zero]
        positivity
    have h1 : ∀ᵐ x ∂T.volume, x ∈ {x | s x ≤ c - 1} ∪
        {x | ‖err x‖ ≤ (60 + 8 * P.majorant.bound) * ε} := by
      filter_upwards [hb1] with x hx using or_iff_not_imp_left.2 fun h => key x (not_le.1 h) hx
    have h2 : Continuous fun x => ‖err x‖ :=
      ((QuaternionBundle.isSmooth_selfDualCurvature hA'.1).add (P.isSmooth hA')).continuous_norm
    have h3 := ((isClosed_le hs.contMDiff.continuous continuous_const).union
      (isClosed_le h2 continuous_const)).closure_eq.symm.trans (Measure.dense_of_ae h1).closure_eq
    exact fun x hx => (eq_univ_iff_forall.1 h3 x).resolve_left
      (show ¬ s x ≤ c - 1 by linarith)

end FurtherProofs.InstantonKnot
