/-
Bounds of one-forms and monodromies along closed curves over the complement of a link.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderIdentification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.TransportBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Series
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.Speed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.PointBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.TimeCut
import Canon.Lemmas.FurtherProofs.SingularForms.Hessian
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.GaugeBound
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.LoopSystem

/-!
# Bounds of forms along closed curves

The derivatives of one-forms along the loops of a system over the complement of a link, and those of
the monodromies of the model connection, are bounded by powers of the size of the system.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.exists_norm_iteratedFDeriv_monodromy_le`.
* `FurtherProofs.InstantonKnot.LoopSystem.exists_enorm_iteratedFDeriv_form_le`.
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal
open SingularInstanton Set Manifold Topology
open FurtherProofs.InstantonKnot.Official (timeBump)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The cut-off function of the disc vanishes near the points off the open unit disc. -/
private theorem discCut_eventuallyEq_zero {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {y : Plane}
    (hy : 1 ≤ ‖y‖) : ∀ᶠ w in 𝓝 y, discCut r w = 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (show 1 - r / 2 < ‖y‖ by
    linarith))] with w hw
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ ?_) <;> nlinarith

/-- The derivatives of the cut-off function of the disc. -/
private theorem exists_isPointBound_discCut (m : ℕ) : ∃ (C : ℝ≥0) (n : ℕ),
    ∀ (r : ℝ) (s : ℝ≥0) (y : Plane), r ≤ 1 → 1 ≤ s → 1 ≤ s * r → ‖y‖ < 1 →
      IsPointBound m (discCut r) y (C * s ^ n) := by
  obtain ⟨C, hC⟩ := hasBoundedDerivs_smoothTransition m
  obtain ⟨D, hD⟩ := IsPointBound.exists_forall (isCompact_closedBall (0 : Plane) 1)
    (fun y _ => (contDiff_norm_sq ℝ).contDiffAt (x := y)) m
  refine ⟨m.factorial * C * (1 + 4 * (1 + D)) ^ m, m, fun r s y hr hs1 hs hy => ?_⟩
  have hr0 : 0 < r := pos_of_mul_pos_right (one_pos.trans_le hs) s.2
  set d := (1 - r / 2) ^ 2 - (1 - r) ^ 2 with hd
  have hd0 : r / 4 ≤ d := by nlinarith
  have hdi : ‖d⁻¹‖₊ ≤ 4 * s := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg (inv_nonneg.2 (by linarith)),
      inv_le_iff_one_le_mul₀ (by linarith)]
    push_cast
    nlinarith [s.2]
  have h1 : IsPointBound m (fun y : Plane => d⁻¹ • ((1 - r / 2) ^ 2 + -‖y‖ ^ 2)) y
      (4 * s * (1 + D)) := by
    have h2 : ‖((1 - r / 2) ^ 2 : ℝ)‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg (sq_nonneg _)]
      push_cast
      nlinarith
    have h3 : ‖-ContinuousLinearMap.id ℝ ℝ‖₊ ≤ 1 :=
      (nnnorm_neg _).trans_le ContinuousLinearMap.norm_id_le
    refine (((IsPointBound.const (m := m) (z := y) ((1 - r / 2) ^ 2)).add
      ((hD y (mem_closedBall_zero_iff.2 hy.le)).clm (-.id ℝ ℝ))).clm
        (ContinuousLinearMap.lsmul ℝ ℝ d⁻¹)).mono (mul_le_mul' ?_
          (add_le_add h2 (mul_le_of_le_one_left' h3)))
    exact (ContinuousLinearMap.opNorm_lsmul_apply_le (𝕜 := ℝ) d⁻¹).trans hdi
  refine ((IsPointBound.comp ⟨Real.smoothTransition.contDiff.contDiffAt, fun hl =>
    hC.nnnorm_le hl _⟩ h1).congr (.of_forall fun y => ?_)).mono ?_
  · simp only [discCut, smul_eq_mul]
    rw [div_eq_inv_mul, ← sub_eq_add_neg]
  · rw [mul_assoc _ _ (s ^ m), ← mul_pow]
    refine mul_le_mul_right (pow_le_pow_left₀ zero_le ?_ m) _
    rw [add_mul, one_mul, mul_right_comm]
    exact add_le_add hs1 le_rfl

set_option maxSynthPendingDepth 3 in
/-- The derivatives of a one-form along the curves of a family. -/
private theorem exists_isPointBound_alongCurve (m : ℕ) : ∃ C : ℝ≥0,
    ∀ (b : Form) (q : ℝ × Plane → ℍ[ℝ]) (z : ℝ × Plane) (B : ℝ≥0), IsPointBound (m + 1) q z B →
      (∀ a, IsPointBound m (fun w => b a (q w)) z B) →
        IsPointBound m (fun w => alongCurve b (fun t => q (t, w.2)) w.1) z (C * B ^ 3) := by
  let P : Fin 3 → ℍ[ℝ] →L[ℝ] ℝ := ![(QuaternionAlgebra.imIₗ (-1) 0 (-1)).toContinuousLinearMap,
    (QuaternionAlgebra.imJₗ (-1) 0 (-1)).toContinuousLinearMap,
    (QuaternionAlgebra.imKₗ (-1) 0 (-1)).toContinuousLinearMap]
  let μ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).comp PropertyP.conjugation
  let e := ContinuousLinearMap.apply ℝ ℍ[ℝ] ((1, 0) : ℝ × Plane)
  refine ⟨∑ a, 2 ^ m * (‖P a‖₊ * (‖μ‖₊ * (2 ^ m * ‖e‖₊))), fun b q z B h1 h2 => ?_⟩
  have h3 (a : Fin 3) := (((h1.of_le m.le_succ).bilinear μ (h1.fderiv.clm e)).clm (P a)).smul (h2 a)
  refine ((IsPointBound.sum (s := Finset.univ) fun a _ => h3 a).congr ?_).mono (le_of_eq ?_)
  · filter_upwards [(h1.contDiffAt.of_le (m := 1) (by simp)).eventually (by simp)] with w hw
    have h4 : deriv (fun t => q (t, w.2)) w.1 = fderiv ℝ q w (1, 0) :=
      ((hw.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt w.1
        ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2))).deriv
    rw [Fin.sum_univ_three, alongCurve, h4]
    rfl
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring

/-- The derivatives of the transports along the paths of a family. -/
private theorem exists_isPointBound_transport (m : ℕ) : ∃ C : ℝ≥0,
    ∀ (b : ℝ × Plane → ℍ[ℝ]) (z : ℝ × Plane) (B : ℝ≥0), ContDiff ℝ ∞ b → (∀ z, (b z).re = 0) →
      1 ≤ B → |z.1| ≤ B → (∀ t, IsPointBound m b (t, z.2) B) →
        IsPointBound m (fun z : ℝ × Plane => PropertyP.transport (fun t => b (t, z.2)) z.1) z
          (C * B ^ (2 * m)) := by
  choose C hC using PathSpace.exists_norm_iteratedFDeriv_transport_le (Y := Plane)
  refine ⟨∑ i ∈ Finset.range (m + 1), C i, fun b z B hb h0 hB1 hz h => ?_⟩
  refine ⟨(PathSpace.contDiff_transport hb h0).contDiffAt, fun {i} hi => ?_⟩
  refine (hC i b hb h0 z.1 z.2 B hB1 hz fun l hl t _ => (h _).nnnorm_le (hl.trans hi)).trans ?_
  exact mul_le_mul' (Finset.single_le_sum (f := C) (fun _ _ => zero_le)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))) (pow_le_pow_right₀ hB1 (by omega))

set_option maxSynthPendingDepth 3 in
/-- The derivatives of a one-form along a field, conjugated and cut off. -/
private theorem exists_isPointBound_conj (m : ℕ) : ∃ C : ℝ≥0, ∀ (ρ : ℝ × Plane → ℝ)
    (u : ℝ × Plane → ℍ[ℝ]) (c : Fin 3 → ℝ × Plane → ℝ × Plane →L[ℝ] ℝ)
    (a : ℝ × (ℝ × Plane) → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (t : ℝ) (z : ℝ × Plane) (P Q U D : ℝ≥0),
      IsPointBound m ρ z P → IsPointBound m u z U → (∀ i, IsPointBound m (c i) z Q) →
        IsPointBound m a (t, z) D → IsPointBound m (fun w : ℝ × (ℝ × Plane) =>
          ρ w.2 • (star (u w.2) * (∑ i, c i w.2 (1, 0) • a w i) * u w.2)) (t, z)
            (C * P * Q * U ^ 2 * D) := by
  let π (i : Fin 3) : (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →L[ℝ] ℍ[ℝ] :=
    PiLp.proj 2 (fun _ : Fin 3 => ℍ[ℝ]) i
  let ν := ContinuousLinearMap.mul ℝ ℍ[ℝ]
  let μ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ν.comp PropertyP.conjugation
  let e := ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × Plane)
  refine ⟨2 ^ m * (‖ν‖₊ * (2 ^ m * (‖μ‖₊ * (2 ^ m * ∑ i, 2 ^ m * (‖e‖₊ * ‖π i‖₊))))),
    fun ρ u c a t z P Q U D hρ hu hc ha => ?_⟩
  have h0 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ × Plane → W} {B : ℝ≥0}
      (hf : IsPointBound m f z B) : IsPointBound m (fun w : ℝ × (ℝ × Plane) => f w.2) (t, z) B :=
    IsPointBound.comp_clm (L := .snd ℝ ℝ (ℝ × Plane)) (ContinuousLinearMap.norm_snd_le ..) hf
  have h1 := IsPointBound.sum (s := Finset.univ) fun i _ => ((h0 (hc i)).clm e).smul (ha.clm (π i))
  have h2 := (h0 hρ).smul (((h0 hu).bilinear μ h1).bilinear ν (h0 hu))
  refine h2.mono (le_of_eq ?_)
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

namespace LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form}
  {F : QuaternionBundle T} {p : N → ℍ[ℝ]}

/-- The curves, the connection and the metric along them. -/
private theorem HasSize.isPointBound (h : IsReading V G A₀ R F p) (hA : ∀ a, SmoothOn (A₀ a) V)
    {ι : Type} {S : LoopSystem F ι} {m : ℕ} {s : ℝ≥0} (hs : S.HasSize V G A₀ p m s) (j : ι)
    {z : ℝ × Plane} (hz : ‖z.2‖ < 1) : IsPointBound m (fun z => (p (S.loop j z),
      fun a => A₀ a (p (S.loop j z)), fun a b => G (p (S.loop j z)) a b)) z s where
  contDiffAt := by
    obtain ⟨r, hr, -⟩ := hs.exists_isStandard
    have h1 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℍ[ℝ] → W} (hf : SmoothOn f V) :
        ContDiffAt ℝ ∞ (fun z => f (p (S.loop j z))) z :=
      ((h.contMDiffAt_comp hf (hr.mem j z)).comp z (S.contMDiff_loop j).contMDiffAt).contDiffAt
    exact (h.contMDiff.comp (S.contMDiff_loop j)).contDiff.contDiffAt.prodMk
      ((contDiffAt_pi.2 fun a => h1 (hA a)).prodMk
        (contDiffAt_pi.2 fun a => contDiffAt_pi.2 fun b => h1 (h.smoothOn_gram a b)))
  nnnorm_le {i} hi := hs.curve j i hi z hz

/-- The curves. -/
private theorem HasSize.isPointBound_curve (h : IsReading V G A₀ R F p)
    (hA : ∀ a, SmoothOn (A₀ a) V) {ι : Type} {S : LoopSystem F ι} {m : ℕ} {s : ℝ≥0}
    (hs : S.HasSize V G A₀ p m s) (j : ι) {z : ℝ × Plane} (hz : ‖z.2‖ < 1) :
    IsPointBound m (fun z => p (S.loop j z)) z s ∧
      ∀ a, IsPointBound m (fun z => A₀ a (p (S.loop j z))) z s := by
  have h1 := hs.isPointBound h hA j hz
  refine ⟨(h1.clm (.fst ℝ _ _)).mono (mul_le_of_le_one_left' ?_), fun a =>
    (h1.clm ((ContinuousLinearMap.proj a).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (.snd ℝ _ _)))).mono (mul_le_of_le_one_left' ?_)⟩
  · exact ContinuousLinearMap.norm_fst_le ..
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v =>
      ((norm_le_pi_norm v.2.1 a).trans ((norm_fst_le v.2).trans (norm_snd_le v))).trans
        (one_mul _).ge

/-- The transports of the model connection along the curves, which give the gauges. -/
theorem exists_isPointBound_gauge (h : IsReading V G A₀ R F p)
    (hA : ∀ a, SmoothOn (A₀ a) V) (h0 : ∀ a, ∀ x ∈ V, (A₀ a x).re = 0) (m : ℕ) :
    ∃ (C : ℝ≥0) (n : ℕ), ∀ {ι : Type} (S : LoopSystem F ι) (s : ℝ≥0),
      S.HasSize V G A₀ p (m + 1) s → ∀ (j : ι) (z : ℝ × Plane), |z.1| ≤ 24 → ‖z.2‖ < 1 →
        IsPointBound m (fun z : ℝ × Plane => PropertyP.transport
          (alongCurve A₀ fun t => p (S.loop j (t, z.2))) z.1) z (C * s ^ n) := by
  obtain ⟨C₁, h1⟩ := exists_isPointBound_alongCurve m
  obtain ⟨C₂, h2⟩ := exists_isPointBound_transport m
  refine ⟨C₂ * (C₁ + 24) ^ (2 * m), 6 * m, fun {ι} S s hs j z hz hz1 => ?_⟩
  obtain ⟨r, hr, -⟩ := hs.exists_isStandard
  have hs3 : 1 ≤ s ^ 3 := one_le_pow₀ hs.one_le
  have hq : ContDiff ℝ ∞ fun z => p (S.loop j z) :=
    (h.contMDiff.comp (S.contMDiff_loop j)).contDiff
  have hB : 24 ≤ (C₁ + 24) * s ^ 3 :=
    (le_add_left le_rfl).trans (le_mul_of_one_le_right zero_le hs3)
  have h4 := h2 _ z ((C₁ + 24) * s ^ 3)
    (h.contDiff_alongCurve hA hq fun z => ⟨hr.mem j z, mem_range_self _⟩)
    (fun z => re_alongCurve fun a => h0 a _ (hr.mem j _)) (le_trans (by norm_num) hB)
    (hz.trans (mod_cast hB)) fun t => by
      have h5 := hs.isPointBound_curve h hA j (z := (t, z.2)) hz1
      exact (h1 A₀ (fun z => p (S.loop j z)) _ s h5.1 fun a => (h5.2 a).of_le m.le_succ).mono
        (mul_le_mul_left le_self_add _)
  refine h4.mono (le_of_eq ?_)
  rw [mul_pow, ← pow_mul, show 3 * (2 * m) = 6 * m by ring, mul_assoc]

/-- **The derivatives of the monodromies.** -/
theorem exists_norm_iteratedFDeriv_monodromy_le (h : IsReading V G A₀ R F p)
    (hA : ∀ a, SmoothOn (A₀ a) V) (h0 : ∀ a, ∀ x ∈ V, (A₀ a x).re = 0) (m : ℕ) :
    ∃ (C : ℝ≥0) (n : ℕ), ∀ {ι : Type} (S : LoopSystem F ι) (s : ℝ≥0),
      S.HasSize V G A₀ p (m + 1) s → ∀ (j : ι) (y : Plane),
        ‖iteratedFDeriv ℝ m (S.monodromy j) y‖₊ ≤ C * s ^ n := by
  obtain ⟨C₂, n₂, h2⟩ := exists_isPointBound_gauge h hA h0 m
  obtain ⟨C₃, n₃, h3⟩ := exists_isPointBound_discCut m
  refine ⟨2 ^ m * (C₃ * (m.factorial * C₂ * 11 ^ m)), n₃ + n₂, fun {ι} S s hs j y => ?_⟩
  obtain ⟨r, hr, hr1, hsr⟩ := hs.exists_isStandard
  rw [show S.monodromy j = _ from funext fun y => hr.monodromy_eq j y]
  rcases lt_or_ge ‖y‖ 1 with hy | hy
  · have hπ : ‖2 * Real.pi‖ ≤ 8 := by
      rw [Real.norm_of_nonneg Real.two_pi_pos.le]
      linarith [Real.pi_le_four]
    have h4 : IsPointBound m (fun y : Plane => (2 * Real.pi, y)) y 10 := by
      have h5 : ‖((2 * Real.pi, 0) : ℝ × Plane)‖₊ ≤ 8 := by
        simpa [← NNReal.coe_le_coe] using hπ
      have h6 : ‖ContinuousLinearMap.inr ℝ ℝ Plane y‖₊ ≤ 1 := by
        simpa [← NNReal.coe_le_coe] using hy.le
      have h7 : ‖ContinuousLinearMap.inr ℝ ℝ Plane‖₊ ≤ 1 :=
        ContinuousLinearMap.norm_inr_le_one ℝ ℝ Plane
      exact (((IsPointBound.const _).add (.of_clm (.inr ℝ ℝ Plane))).congr (.of_forall fun y => by
        simp)).mono ((add_le_add h5 (add_le_add h6 h7)).trans (by norm_num))
    have h5 := (h2 S s hs j (2 * Real.pi, y) (hπ.trans (by norm_num)) hy).comp h4
    refine (((h3 r s y hr1 hs.one_le hsr hy).smul h5).nnnorm_le le_rfl).trans (le_of_eq ?_)
    rw [pow_add]
    norm_num
    ring
  · have h4 : IsPointBound m (fun y => discCut r y • PropertyP.transport
        (alongCurve A₀ fun t => p (S.loop j (t, y))) (2 * Real.pi)) y ‖(0 : ℍ[ℝ])‖₊ := by
      refine (IsPointBound.const 0).congr ?_
      filter_upwards [(discCut_eventuallyEq_zero
        (pos_of_mul_pos_right (one_pos.trans_le hsr) s.2) hr1 hy)] with w hw
      rw [hw, zero_smul]
    exact (h4.nnnorm_le le_rfl).trans (nnnorm_zero.trans_le zero_le)

/-- The coefficients are determined by the frame. -/
theorem _root_.FurtherProofs.InstantonKnot.MetricFrame.coeff_congr {T₁ : MetricFrame I N 3}
    (hT : T₁.frame = T.frame) (i : Fin 3) (x : N) (v : TangentSpace I x) :
    T₁.coeff i x v = T.coeff i x v := by
  conv_lhs => rw [← T.sum_coeff_smul x v, ← hT]
  exact T₁.coeff_sum_smul x (fun i => T.coeff i x v) i

/-- The value of a one-form in a trivial gauge of another system. -/
private theorem value_eq_sum [FiniteDimensional ℝ E] {T₁ : MetricFrame I N 3}
    {F₁ : QuaternionBundle T₁} (hT : T₁.frame = T.frame) {k : T₁.Index} {x : N}
    (hk : x ∈ T₁.source k) (h1 : ∀ v, F₁.turn k x v = v)
    (a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (v : TangentSpace I x) :
    T.value (a x) x v = ∑ i, (T₁.isLocalFrameOn_gauge k).coeff i x v • F₁.forms.read k a x i := by
  have h2 : T.value (a x) x v = T₁.value (a x) x v := by
    simp only [MetricFrame.value_apply, MetricFrame.coeff_congr hT]
  rw [h2, ← h1 (T₁.value (a x) x v)]
  exact F₁.turn_value hk a v

/-- **The derivatives of a path of forms along the loops** are bounded by its covariant
derivatives. -/
theorem exists_enorm_iteratedFDeriv_form_le [FiniteDimensional ℝ E] [BoundarylessManifold I N]
    (h : IsReading V G A₀ R F p) (hA : ∀ a, SmoothOn (A₀ a) V)
    (h0 : ∀ a, ∀ x ∈ V, (A₀ a x).re = 0) (m : ℕ) :
    ∃ (C : ℝ≥0) (n : ℕ), ∀ {ι : Type} (S : LoopSystem F ι) (s : ℝ≥0),
      S.HasSize V G A₀ p (m + 2) s → ∀ (j : ι) (A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]),
        F.forms.cylinder.IsSmooth (fun q : ℝ × N => A q.1 q.2) → ∀ (t : ℝ) (z : ℝ × Plane),
          ‖iteratedFDeriv ℝ m (fun z : ℝ × (ℝ × Plane) => S.form j (A z.1) z.2) (t, z)‖ₑ ≤
            (C * s ^ n : ℝ≥0) * F.forms.cylinder.orderSize m (fun q => A q.1 q.2)
              (t, S.loop j z) := by
  obtain ⟨T₁, F₁, hT, hF, hg⟩ := h.exists_isGaugeBound hA (ℝ × Plane) (by simp)
  obtain ⟨C₁, n₁, h1⟩ := hg m
  obtain ⟨C₂, h2⟩ := F₁.exists_isGaugeBound_forms (Z := ℝ × Plane) m
  obtain ⟨C₃, n₃, h3⟩ :=
    F₁.forms.cylinder.exists_enorm_iteratedFDeriv_read_le_of_isGaugeBound (Z := ℝ × (ℝ × Plane)) m
  obtain ⟨C₄, n₄, h4⟩ := exists_isPointBound_gauge h hA h0 m
  obtain ⟨C₅, n₅, h5⟩ := exists_isPointBound_discCut m
  obtain ⟨C₆, h6⟩ := IsPointBound.exists_forall (isCompact_Icc (a := (-24 : ℝ)) (b := 24))
    (fun t _ => timeBump.contDiff.contDiffAt (x := t)) m
  obtain ⟨C₇, h7⟩ := exists_isPointBound_conj m
  refine ⟨C₇ * (2 ^ m * (C₆ * C₅)) * C₁ * C₄ ^ 2 * (C₃ * (C₂ * C₁ + 1) ^ n₃),
    n₅ + n₁ + 2 * n₄ + n₁ * n₃, fun {ι} S s hs j A hf t z => ?_⟩
  obtain ⟨r, hr, hr1, hsr⟩ := hs.exists_isStandard
  have hr0 : 0 < r := pos_of_mul_pos_right (one_pos.trans_le hsr) s.2
  by_cases hz : |z.1| ≤ 24 ∧ ‖z.2‖ < 1
  · have hθ := S.contMDiff_loop j
    have hθ' : ContMDiff 𝓘(ℝ, ℝ × (ℝ × Plane)) (𝓘(ℝ, ℝ).prod I) ∞
        fun y : ℝ × (ℝ × Plane) => (y.1, S.loop j y.2) :=
      contDiff_fst.contMDiff.prodMk (hθ.comp contDiff_snd.contMDiff)
    obtain ⟨k, -, hk1, hk2, -⟩ := h1 (S.loop j) s z hθ (hr.mem j) hs.one_le
      (fun i hi => hs.curve j i hi z hz.2) (fun v => hs.norm_le j z v hz.2)
      (hs.one_le_det j z hz.2)
    have hF' := hF.forms.cylinder
    have hf₁ : F₁.forms.cylinder.IsSmooth fun q : ℝ × N => A q.1 q.2 :=
      MetricBundle.isSmooth_iff.2 fun x =>
        (hF'.isSmoothAt_comp_iff (x := x) ⟨trivial, trivial⟩).1 (hf.isSmoothAt x)
    have hk3 := (h2 k _ _ z hθ hk2).cylinder hθ t
    have h8 : F.forms.cylinder.orderSize m (fun q => A q.1 q.2) (t, S.loop j z) =
        F₁.forms.cylinder.orderSize m (fun q => A q.1 q.2) (t, S.loop j z) :=
      hF'.orderSize_comp m (x := (t, S.loop j z)) ⟨trivial, trivial⟩ (hf₁.isSmoothAt _)
    obtain ⟨D, hD⟩ := ENNReal.canLift.prf _ (F₁.forms.cylinder.orderSize_ne_top
      (fun q => A q.1 q.2) m (t, S.loop j z))
    have ha : IsPointBound m (fun y : ℝ × (ℝ × Plane) =>
        F₁.forms.cylinder.read k (fun q => A q.1 q.2) (y.1, S.loop j y.2)) (t, z)
          (C₃ * (C₂ * (C₁ * s ^ n₁) + 1) ^ n₃ * D) := by
      refine ⟨hf₁.contDiffAt_read_comp hθ' hk3.mem_source, fun {i} hi => enorm_le_coe.1 ?_⟩
      exact (h3 k _ _ (t, z) hθ' le_add_self hk3 _ hf₁ i hi).trans_eq
        ((congrArg (_ * ·) hD.symm).trans (ENNReal.coe_mul _ _).symm)
    have hρ : IsPointBound m S.bump z (2 ^ m * (C₆ * (C₅ * s ^ n₅))) :=
      ((IsPointBound.comp_clm (L := .fst ℝ ℝ Plane) (ContinuousLinearMap.norm_fst_le ..)
        (h6 z.1 (abs_le.1 hz.1))).smul (IsPointBound.comp_clm (L := .snd ℝ ℝ Plane)
          (ContinuousLinearMap.norm_snd_le ..) (h5 r s z.2 hr1 hs.one_le hsr hz.2))).congr
            (.of_forall hr.bump_eq)
    have h9 := h7 S.bump _ (fun i => T₁.component k (S.loop j) i) _ t z _ _ _ _ hρ
      (h4 S s (hs.mono (by omega)) j z hz.1 hz.2) (fun i =>
        ⟨T₁.contDiffAt_component hθ hk2.mem_source i, hk2.component_le i⟩) ha
    refine (enorm_le_coe.2 ((h9.congr ?_).nnnorm_le le_rfl)).trans ?_
    · filter_upwards [((T₁.isOpen_source k).preimage (hθ.continuous.comp continuous_snd)).mem_nhds
        (show (t, z) ∈ _ from hk2.mem_source)] with w hw
      show S.bump w.2 • (S.gauge j).turn w.2 (T.value (A w.1 (S.loop j w.2)) (S.loop j w.2)
        (velocity I (S.loop j) w.2)) = _
      rw [hr.turn_eq, value_eq_sum hT (x := S.loop j w.2) hw (hk1 _ hw) (A w.1)]
      rfl
    · rw [h8, ← hD, ← ENNReal.coe_mul, ← mul_assoc]
      refine ENNReal.coe_le_coe.2 (mul_le_mul_left ?_ D)
      have h10 : C₂ * (C₁ * s ^ n₁) + 1 ≤ (C₂ * C₁ + 1) * s ^ n₁ := by
        rw [add_mul, one_mul, mul_assoc]
        exact add_le_add le_rfl (one_le_pow₀ hs.one_le)
      refine (mul_le_mul_right (mul_le_mul_right (pow_le_pow_left₀ zero_le h10 n₃) C₃) _).trans
        (le_of_eq ?_)
      rw [mul_pow _ (s ^ n₁)]
      ring
  · have h8 : ∀ᶠ w in 𝓝 z, S.bump w = 0 := by
      simp only [hr.bump_eq]
      rcases not_and_or.1 hz with hz | hz
      · filter_upwards [(continuous_abs.comp continuous_fst).continuousAt.eventually
          (lt_mem_nhds (not_le.1 hz))] with w hw
        refine mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun h => ?_) _
        have h8 := Official.tsupport_timeBump h
        have h9 := Real.pi_le_four
        exact absurd (abs_le.2 ⟨by linarith [h8.1], by linarith [h8.2]⟩) (not_le.2 hw)
      · filter_upwards [continuous_snd.continuousAt.eventually
          (discCut_eventuallyEq_zero hr0 hr1 (not_lt.1 hz))] with w hw
        rw [hw, mul_zero]
    have h9 : IsPointBound m (fun w : ℝ × (ℝ × Plane) => S.form j (A w.1) w.2) (t, z)
        ‖(0 : ℍ[ℝ])‖₊ := by
      refine (IsPointBound.const 0).congr ?_
      filter_upwards [continuous_snd.continuousAt.eventually h8] with w hw
      rw [LoopSystem.form, hw, zero_smul]
    refine (enorm_le_coe.2 (h9.nnnorm_le le_rfl)).trans ?_
    rw [nnnorm_zero]
    exact zero_le

end LoopSystem

end FurtherProofs.InstantonKnot
