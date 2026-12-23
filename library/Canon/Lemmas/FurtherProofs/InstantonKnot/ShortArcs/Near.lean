/-
Holonomies of connections which are close to each other.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.FlatTube

/-!
# Connections along curves

A connection along a smooth curve in the domain of a gauge is a path of imaginary quaternions.  If
two connections are close to each other along a closed curve, up to a gauge transformation, then
their holonomies are nearly equally far from one.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isImaginaryPath_alongCurve`: connections along
  curves.
* `FurtherProofs.InstantonKnot.QuaternionBundle.hasDerivAt_read_gaugeTransform`: the transform of
  a connection along a curve.
* `FurtherProofs.InstantonKnot.QuaternionBundle.norm_transport_sub_one_le_of_close`: the
  holonomies.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- A combination with the coefficients of a tangent vector, in a gauge. -/
theorem MetricFrame.sum_coeff_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : MetricFrame I M n) {k : T.Index} {x : M} (hk : x ∈ T.source k) (v : TangentSpace I x)
    (X : Fin n → V) :
    ∑ j, T.coeff j x v • X j =
      ∑ i, (T.isLocalFrameOn k).coeff i x v • ∑ j, T.turn k x i j • X j := by
  simp only [T.coeff_gauge hk, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have h3 : (T.turn k x).transpose.mulVec ((T.turn k x).mulVec fun m => T.coeff m x v) =
      fun m => T.coeff m x v := by
    rw [Matrix.mulVec_mulVec, T.transpose_mul_turn, Matrix.one_mulVec]
  refine (congrFun h3 j).symm.trans ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]

namespace QuaternionBundle

variable [FiniteDimensional ℝ E] {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {k : T.Index} {γ : ℝ → M} {w : M → ℍ[ℝ]}

/-- A connection along a smooth curve is smooth, with imaginary values. -/
theorem isImaginaryPath_alongCurve (hA : F.IsConnection A)
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hk : ∀ t, γ t ∈ T.source k) :
    PropertyP.IsImaginaryPath (F.alongCurve k A γ) := by
  refine ⟨continuous_iff_continuousAt.2 fun s => ?_, fun s => ?_⟩
  · have h1 (i : Fin n) : ContinuousAt (fun s =>
        (T.isLocalFrameOn k).coeff i (γ s) (mfderiv 𝓘(ℝ) I γ s (1 : ℝ))) s := by
      refine (contMDiffAt_coeff_comp (I' := 𝓘(ℝ)) (T.isLocalFrameOn k) (T.isOpen_source k) (hk s)
        (v := fun s => mfderiv 𝓘(ℝ) I γ s (1 : ℝ)) ?_ i).continuousAt
      exact ((hγ.contMDiff_tangentMap (m := ∞) (by simp)) _).comp s (f := fun s =>
        (⟨s, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) (contMDiffAt_vectorSpace_iff_contDiffAt.2
          contDiffAt_const)
    have h2 (i : Fin n) : ContinuousAt (fun s => ∑ j, T.turn k (γ s) i j •
        (F.potential k j (γ s) + F.turn k (γ s) (A (γ s) j))) s := by
      have h : ContinuousOn (fun x => F.forms.read k A x i +
          ∑ j, T.turn k x i j • F.potential k j x) (T.source k) :=
        ((PiLp.continuous_apply 2 _ i).comp_continuousOn (hA.1 k).continuousOn).add
          (F.contMDiffOn_potential k i).continuousOn
      refine ((h.continuousAt ((T.isOpen_source k).mem_nhds (hk s))).comp
        hγ.continuous.continuousAt).congr (.of_forall fun s => ?_)
      simp only [Function.comp_apply, MetricBundle.read, MetricBundle.forms_turn_apply,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_add, add_comm]
    have h3 : F.alongCurve k A γ = fun s => ∑ i, (T.isLocalFrameOn k).coeff i (γ s)
        (mfderiv 𝓘(ℝ) I γ s (1 : ℝ)) • ∑ j, T.turn k (γ s) i j •
          (F.potential k j (γ s) + F.turn k (γ s) (A (γ s) j)) :=
      funext fun s => T.sum_coeff_smul_eq (hk s) _ _
    rw [h3]
    exact tendsto_finsetSum _ fun i _ => (h1 i).smul (h2 i)
  · rw [alongCurve]
    refine (map_sum PropertyP.realPart _ _).trans (Finset.sum_eq_zero fun i _ => ?_)
    rw [map_smul, PropertyP.realPart_apply]
    simp [hA.2]

omit [FiniteDimensional ℝ E] in
/-- **The transform of a connection** along a curve. -/
theorem hasDerivAt_read_gaugeTransform {s : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) I γ s)
    (hk : γ s ∈ T.source k) (hw : F.IsDiffAt w (γ s)) (h0 : w (γ s) ≠ 0) :
    HasDerivAt (fun s => F.read k w (γ s)) (F.read k w (γ s) *
      F.alongCurve k (F.gaugeTransform w A) γ s - F.alongCurve k A γ s * F.read k w (γ s)) s := by
  have hr : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (F.read k w) (γ s) := (MetricBundle.isDiffAt_iff hk).1 hw
  have h1 : HasFDerivAt (𝕜 := ℝ) (E := ℝ) (F := ℍ[ℝ]) (fun s => F.read k w (γ s)) _ s :=
    (hr.hasMFDerivAt.comp s hγ.hasMFDerivAt).hasFDerivAt
  refine h1.hasDerivAt.congr_deriv ?_
  set x := γ s
  set v := mfderiv 𝓘(ℝ) I γ s (1 : ℝ)
  have h3 : mfderiv I 𝓘(ℝ, ℍ[ℝ]) (F.read k w) x v =
      ∑ i, T.coeff i x v • frameDeriv T.frame i (F.read k w) x := by
    conv_lhs => rw [← T.sum_coeff_smul x v]
    exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
  refine h3.trans (Eq.trans (α := ℍ[ℝ]) ?_ rfl)
  rw [alongCurve, alongCurve, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h4 : F.read k w x ≠ 0 := (map_ne_zero_iff _ (F.turn k x).injective).2 h0
  have h5 := MetricBundle.turn_deriv hk hw i
  have h6 : F.turn k x (w x) = F.read k w x := rfl
  rw [gaugeTransform_apply, map_add, F.turn_mul, F.turn_mul, F.turn_mul, F.turn_inv, h5,
    F.form_apply, Ring.lie_def, h6, mul_smul_comm, smul_mul_assoc, ← smul_sub]
  congr 1
  simp only [mul_add, add_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ h4, one_mul]
  abel

omit [FiniteDimensional ℝ E] in
/-- The difference of two connections along a curve. -/
theorem norm_alongCurve_sub_le {B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {s L δ : ℝ} (hL0 : 0 ≤ L)
    (hL : ∑ i, T.coeff i (γ s) (mfderiv 𝓘(ℝ) I γ s (1 : ℝ)) ^ 2 ≤ L ^ 2)
    (h : ‖A (γ s) - B (γ s)‖ ≤ δ) : ‖F.alongCurve k A γ s - F.alongCurve k B γ s‖ ≤ L * δ := by
  rw [alongCurve, alongCurve, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h1 (i : Fin n) : ‖T.coeff i (γ s) (mfderiv 𝓘(ℝ) I γ s (1 : ℝ)) •
      (F.potential k i (γ s) + F.turn k (γ s) (A (γ s) i)) -
        T.coeff i (γ s) (mfderiv 𝓘(ℝ) I γ s (1 : ℝ)) •
          (F.potential k i (γ s) + F.turn k (γ s) (B (γ s) i))‖ =
      |T.coeff i (γ s) (mfderiv 𝓘(ℝ) I γ s (1 : ℝ))| * ‖(A (γ s) - B (γ s)) i‖ := by
    rw [← smul_sub, add_sub_add_left_eq_sub, ← map_sub, norm_smul, Real.norm_eq_abs,
      LinearIsometryEquiv.norm_map]
    rfl
  simp only [h1]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) hL0)
  · simpa only [sq_abs] using Real.sqrt_le_iff.2 ⟨hL0, hL⟩
  · rwa [← PiLp.norm_sq_eq_of_L2, Real.sqrt_sq (norm_nonneg _)]

variable (F) in
/-- **Holonomies of connections which are close to each other**, up to a gauge transformation, along
a closed curve of length at most `L`. -/
theorem norm_transport_sub_one_le_of_close {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.IsConnection A) (hB : F.IsConnection B) {k : T.Index} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hγk : ∀ t, γ t ∈ T.source k) (hγ1 : γ 1 = γ 0) {L δ : ℝ}
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, ∑ i, T.coeff i (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) ^ 2 ≤ L ^ 2)
    (hL0 : 0 ≤ L) {w : M → ℍ[ℝ]} (hw : ∀ t, F.IsSmoothAt w (γ t) ∧ ‖w (γ t)‖ = 1)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ‖F.gaugeTransform w A (γ t) - B (γ t)‖ ≤ δ) :
    ‖PropertyP.transport (F.alongCurve k B γ) 1 - 1‖ ≤
      ‖PropertyP.transport (F.alongCurve k A γ) 1 - 1‖ + L * δ := by
  have ha := isImaginaryPath_alongCurve hA hγ hγk
  have hb := isImaginaryPath_alongCurve hB hγ hγk
  have hc (s : ℝ) := hasDerivAt_read_gaugeTransform (A := A) (hγ.mdifferentiableAt (by simp))
    (hγk s) (hw s).1.isDiffAt (norm_ne_zero_iff.1 (by simp [(hw s).2]))
  set W := fun s => F.read k w (γ s) with hW
  set a := F.alongCurve k A γ
  set b := F.alongCurve k B γ
  have hW1 (s : ℝ) : ‖W s‖ = 1 := ((F.turn k (γ s)).norm_map _).trans (hw s).2
  have hd (s : ℝ) : HasDerivAt (fun s => star (PropertyP.transport a s) *
      (W s * PropertyP.transport b s)) (star (PropertyP.transport a s) * (W s *
        ((F.alongCurve k (F.gaugeTransform w A) γ s - b s) * PropertyP.transport b s))) s := by
    refine ((ha.hasDerivAt_star_transport s).mul ((hc s).mul
      (PropertyP.hasDerivAt_transport hb.continuous s))).congr_deriv ?_
    simp only [Pi.mul_apply, hW]
    noncomm_ring
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := 1)
    (fun s _ => (hd s).hasDerivWithinAt) (C := L * δ) (fun s hs => by
      rw [norm_mul, norm_mul, norm_mul, Quaternion.norm_star, ha.norm_transport, hW1,
        hb.norm_transport, one_mul, one_mul, mul_one]
      exact norm_alongCurve_sub_le hL0 (hL s (Ico_subset_Icc_self hs))
        (h s (Ico_subset_Icc_self hs))) 1 ⟨zero_le_one, le_rfl⟩
  have h10 : W 1 = W 0 := by simp only [hW, hγ1]
  rw [PropertyP.transport_zero ha.continuous, PropertyP.transport_zero hb.continuous, star_one,
    one_mul, mul_one, h10, sub_zero, mul_one] at h1
  have h2 : W 0 * (PropertyP.transport b 1 - 1) = PropertyP.transport a 1 *
      (star (PropertyP.transport a 1) * (W 0 * PropertyP.transport b 1) - W 0) +
        (PropertyP.transport a 1 - 1) * W 0 := by
    rw [mul_sub (PropertyP.transport a 1), ← mul_assoc (PropertyP.transport a 1),
      ha.transport_mul_star]
    noncomm_ring
  have h3 := (congrArg norm h2).trans_le (norm_add_le _ _)
  rw [norm_mul, norm_mul, norm_mul, hW1, ha.norm_transport, one_mul, one_mul, mul_one] at h3
  linarith

end QuaternionBundle

end FurtherProofs.InstantonKnot
