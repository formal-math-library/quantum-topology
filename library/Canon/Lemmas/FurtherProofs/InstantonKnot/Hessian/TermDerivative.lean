/-
The derivative of a perturbation of the Chern-Simons function over a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Orders

/-!
# The derivative of a slice term

The derivative of the gradient of a perturbation of the Chern-Simons function is a linear map of the
one-forms, which is not local.  Over a closed manifold it is symmetric, and it is bounded in all the
norms of the covariant derivatives.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.exists_eLpNorm_orderSize_deriv_le`: the bounds.
* `FurtherProofs.InstantonKnot.SliceTerm.integral_inner_deriv`: the symmetry.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Filter Set Manifold MeasureTheory
open scoped Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [CompactSpace N]

/-- The covariant derivatives of a smooth section over a closed manifold are bounded. -/
theorem MetricBundle.IsSmooth.exists_orderSize_le {n : ℕ} {T : MetricFrame I N n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {f : N → V} (hf : F.IsSmooth f) (m : ℕ) : ∃ C : ℝ≥0, ∀ x, F.orderSize m f x ≤ C := by
  induction m generalizing V with
  | zero =>
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuous_norm.continuousOn
    refine ⟨C.toNNReal, fun x => ?_⟩
    rw [orderSize_zero, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x (mem_univ x)))
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih hf
    obtain ⟨D, hD⟩ := ih (MetricBundle.isSmooth_gradient hf)
    exact ⟨C + D, fun x => (add_le_add ((F.enorm_le_orderSize m f x).trans (hC x)) (hD x)).trans_eq
      (ENNReal.coe_add C D).symm⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I N] {T : MetricFrame I N 3} {F : QuaternionBundle T} (S : SliceTerm F)
  {A a b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

namespace SliceTerm

omit [CompactSpace N] [BoundarylessManifold I N] in
/-- Averages of bounded functions are bounded. -/
private theorem ae_majorant_le {f : N → ℝ≥0∞} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ x, f x ≤ C) :
    ∀ᵐ x ∂T.volume, S.majorant.toFun f x ≤ S.majorant.bound * C := by
  have h1 : eLpNorm f ⊤ T.volume ≤ C := by
    rw [eLpNorm_exponent_top]
    exact essSup_le_of_ae_le _ (ae_of_all _ fun x => by simpa using hC x)
  have h2 := (S.majorant.eLpNorm_le hf le_top).trans (mul_le_mul_right h1 _)
  rw [eLpNorm_exponent_top] at h2
  filter_upwards [enorm_ae_le_eLpNormEssSup (S.majorant.toFun f) T.volume] with x hx
  exact (enorm_eq_self _).ge.trans (hx.trans h2)

/-- **The derivative is bounded** in the norms of the covariant derivatives of all orders. -/
theorem exists_eLpNorm_orderSize_deriv_le (hA : F.IsConnection A) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ a, F.IsConnection a → eLpNorm (F.forms.orderSize m (S.deriv A a)) 2 T.volume ≤
      C * eLpNorm (F.forms.orderSize m a) 2 T.volume := by
  obtain ⟨C, hC⟩ := S.orderSize_deriv_le m
  obtain ⟨D, hD⟩ := hA.1.exists_orderSize_le m
  set R : ℝ≥0 := max 1 (S.majorant.bound * D)
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨C * R ^ m * S.majorant.bound, fun a ha => ?_⟩
  obtain ⟨D', hD'⟩ := ha.1.exists_orderSize_le m
  have hma := MetricBundle.measurable_orderSize m ha.1
  have h1 : ∀ᵐ x ∂T.volume, F.forms.orderSize m (S.deriv A a) x ≤
      (C * R ^ m : ℝ≥0) * S.majorant.toFun (F.forms.orderSize m a) x := by
    filter_upwards [S.ae_majorant_le (MetricBundle.measurable_orderSize m hA.1) hD,
      S.ae_majorant_le hma hD'] with x hx hx'
    obtain ⟨B, hB⟩ : ∃ B : ℝ≥0, (B : ℝ≥0∞) = S.majorant.toFun (F.forms.orderSize m a) x :=
      ⟨_, ENNReal.coe_toNNReal (ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) hx')⟩
    have h2 := hC (fun _ => A) (fun _ => a) 0 x R B hA.path ha.path hR
      (fun i hi him => ?_) fun i him => ?_
    · rw [F.forms.orderSize_cylinder m (isConnection_deriv hA ha).1 (0, x)] at h2
      rw [← hB, ENNReal.coe_mul, ENNReal.coe_pow, mul_right_comm]
      exact h2
    · simp only [F.forms.orderSize_cylinder i hA.1]
      refine (S.majorant.mono (fun y => F.forms.orderSize_le_orderSize him) x).trans (hx.trans ?_)
      rw [← ENNReal.coe_mul, ← ENNReal.coe_pow]
      exact ENNReal.coe_le_coe.2 ((le_max_right 1 _).trans (le_self_pow₀ hR (by omega)))
    · simp only [F.forms.orderSize_cylinder i ha.1]
      refine (S.majorant.mono (fun y => F.forms.orderSize_le_orderSize him) x).trans ?_
      rw [← hB]
      exact le_mul_of_one_le_right zero_le (one_le_pow₀ (ENNReal.one_le_coe_iff.2 hR))
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (g := S.majorant.toFun (F.forms.orderSize m a))
    (h1.mono fun x hx => by rwa [enorm_eq_self, enorm_eq_self]) 2).trans ?_
  rw [ENNReal.coe_mul (C * R ^ m), mul_assoc]
  exact mul_le_mul_right (S.majorant.eLpNorm_le hma one_le_two) _

omit [BoundarylessManifold I N] in
/-- The derivatives at near connections are near. -/
private theorem exists_ae_norm_deriv_sub_le (hA : F.IsConnection A) (ha : F.IsConnection a)
    (hb : F.IsConnection b) : ∃ C : ℝ≥0, ∀ᵐ x ∂T.volume, ∀ r s t : ℝ, |r| ≤ t → |s| ≤ t →
      ‖S.deriv (A + r • a + s • b) b x - S.deriv A b x‖ ≤ C * t := by
  obtain ⟨K, hK⟩ := ha.1.exists_orderSize_le 0
  obtain ⟨L, hL⟩ := hb.1.exists_orderSize_le 0
  set B := S.majorant.bound
  refine ⟨(K + L) * B * (L * B), ?_⟩
  filter_upwards [S.ae_majorant_le (f := fun _ => 1) measurable_const (C := 1) fun _ => by simp]
    with x hx r s t hr hs
  have hc (c : ℝ≥0) {f : N → ℝ≥0∞} (hf : ∀ y, f y ≤ c) : S.majorant.toFun f x ≤ c * B := by
    refine (S.majorant.mono (h := fun y => c * 1) (fun y => (hf y).trans_eq (mul_one _).symm)
      x).trans ?_
    rw [S.majorant.smul c measurable_const]
    exact mul_le_mul_right (hx.trans_eq (mul_one _)) _
  have ht : 0 ≤ t := (abs_nonneg r).trans hr
  lift t to ℝ≥0 using ht
  have h1 (y : N) : ‖(r • a + s • b) y‖ₑ ≤ (t * (K + L) : ℝ≥0) := by
    have h2 {c : ℝ} (hc : |c| ≤ t) : ‖c‖ₑ ≤ t := enorm_le_coe.2 hc
    refine (enorm_add_le _ _).trans ?_
    rw [mul_add, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul]
    refine add_le_add ?_ ?_
    · exact (enorm_smul _ _).trans_le (mul_le_mul' (h2 hr) (hK y))
    · exact (enorm_smul _ _).trans_le (mul_le_mul' (h2 hs) (hL y))
  have hab : F.IsConnection (r • a + s • b) :=
    ⟨(ha.1.const_smul r).add (hb.1.const_smul s), fun x i => by simp [ha.2 x i, hb.2 x i]⟩
  have h2 := (S.enorm_deriv_sub_le x hA hb hab).trans (mul_le_mul' (hc _ h1) (hc _ hL))
  rw [← add_assoc] at h2
  have h3 : ‖S.deriv (A + r • a + s • b) b x - S.deriv A b x‖₊ ≤ (K + L) * B * (L * B) * t :=
    enorm_le_coe.1 (h2.trans_eq (by push_cast; ring))
  exact_mod_cast h3

/-- The second difference of the function. -/
private theorem exists_abs_sub_le (hA : F.IsConnection A) (ha : F.IsConnection a)
    (hb : F.IsConnection b) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      |S.function (A + t • b + t • a) - S.function (A + t • b) - S.function (A + t • a) +
        S.function A - t ^ 2 * ∫ x, ⟪S.deriv A b x, a x⟫ ∂T.volume| ≤ C * t ^ 3 := by
  obtain ⟨C, hC⟩ := S.exists_ae_norm_deriv_sub_le hA ha hb
  obtain ⟨K, hK⟩ := ha.1.exists_orderSize_le 0
  set Y := ∫ x, ⟪S.deriv A b x, a x⟫ ∂T.volume
  have hi {c : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hc : F.IsConnection c) :
      Integrable (fun x => ⟪c x, a x⟫) T.volume :=
    (hc.1.contMDiff_inner ha.1).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  refine ⟨C * K * T.volume.real univ, fun t ht => ?_⟩
  have hAb := (hA.line hb).isConnection
  have hl (B c : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (r : ℝ) (x : N) :
      _root_.deriv (fun s => (B + s • c) x) r = c x :=
    (((hasDerivAt_id r).smul_const (c x)).const_add (B x)).deriv.trans (one_smul ℝ (c x))
  have hd {B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : F.IsConnection B) (r : ℝ) :
      HasDerivAt (fun s => S.function (B + s • a))
        (∫ x, ⟪S.toFun (B + r • a) x, a x⟫ ∂T.volume) r :=
    (S.hasDerivAt_function r (hB.line ha)).congr_deriv (integral_congr_ae
      (ae_of_all _ fun x => congrArg (⟪S.toFun (B + r • a) x, ·⟫) (hl B a r x)))
  have h1 := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => S.function (A + t • b + s • a) - S.function (A + s • a) - s * (t * Y))
    (C := C * K * T.volume.real univ * t ^ 2) (fun r _ => (((hd (hAb t) r).sub (hd hA r)).sub
      ((hasDerivAt_id r).mul_const (t * Y))).hasDerivWithinAt) (fun r hr => ?_)
    (left_mem_Icc.2 ht) (right_mem_Icc.2 ht)
  · simp only [zero_smul, add_zero, zero_mul, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht] at h1
    refine (congrArg abs ?_).trans_le (h1.trans_eq (by ring))
    ring
  · have h2 : ∀ᵐ x ∂T.volume, ‖⟪S.toFun (A + t • b + r • a) x - S.toFun (A + r • a) x -
        t • S.deriv A b x, a x⟫‖ ≤ C * t * t * K := by
      filter_upwards [hC] with x hx
      refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ (enorm_le_coe.1 (hK x)) (norm_nonneg _)
        (by positivity))
      have h3 := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => S.toFun (A + r • a + s • b) x - s • S.deriv A b x) (C := C * t)
        (f' := fun s => S.deriv (A + r • a + s • b) b x - S.deriv A b x) (fun s _ => ?_)
        (fun s hs => ?_) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht)
      · rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at h3
        refine (congrArg norm ?_).trans_le h3
        simp only [zero_smul, add_zero, sub_zero]
        rw [add_right_comm]
        abel
      · have h4 := S.hasDerivAt s x ((hA.line ha).isConnection r |>.line hb)
        rw [funext (hl (A + r • a) b s)] at h4
        exact ((h4.sub ((hasDerivAt_id s).smul_const (S.deriv A b x))).congr_deriv
          (by rw [one_smul])).hasDerivWithinAt
      · exact hx r s t (abs_le.2 ⟨by linarith [hr.1], hr.2⟩) (abs_le.2 ⟨by linarith [hs.1], hs.2⟩)
    have h3 := norm_integral_le_of_norm_le_const h2
    refine (congrArg norm ?_).trans_le (h3.trans_eq (by ring))
    simp only [inner_sub_left, real_inner_smul_left]
    have h4 := hi (isConnection (S := S) (((hAb t).line ha).isConnection r))
    have h5 := hi (isConnection (S := S) ((hA.line ha).isConnection r))
    refine ((integral_sub (h4.sub h5) ((hi (isConnection_deriv (S := S) hA hb)).const_mul t)).trans
      (congrArg₂ (· - ·) (integral_sub h4 h5) ?_)).symm
    rw [integral_const_mul, one_mul]

/-- **The derivative is symmetric.** -/
theorem integral_inner_deriv (hA : F.IsConnection A) (ha : F.IsConnection a)
    (hb : F.IsConnection b) :
    ∫ x, ⟪S.deriv A a x, b x⟫ ∂T.volume = ∫ x, ⟪a x, S.deriv A b x⟫ ∂T.volume := by
  obtain ⟨C, hC⟩ := S.exists_abs_sub_le hA ha hb
  obtain ⟨D, hD⟩ := S.exists_abs_sub_le hA hb ha
  simp only [real_inner_comm (S.deriv A b _)]
  set X := ∫ x, ⟪S.deriv A a x, b x⟫ ∂T.volume
  set Y := ∫ x, ⟪S.deriv A b x, a x⟫ ∂T.volume
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |X - Y| ≤ (C + D) * t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h2 := abs_le.1 (hC t (le_of_lt ht))
    have h3 := abs_le.1 (hD t (le_of_lt ht))
    rw [add_right_comm] at h3
    have ht2 : 0 < t ^ 2 := pow_pos ht 2
    have h5 : |t ^ 2 * (X - Y)| ≤ (C + D) * t ^ 3 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos ht2] at h5
    exact le_of_mul_le_mul_left (h5.trans_eq (by ring)) ht2
  have h4 : Tendsto (fun t : ℝ => (C + D) * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul (C + D)).tendsto 0).mono_left nhdsWithin_le_nhds
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto h4 h1))

end SliceTerm

end FurtherProofs.InstantonKnot
