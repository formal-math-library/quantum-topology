/-
The invariant function whose gradient is a slice term.
-/
import Canon.Lemmas.Manifold.FrameDiracType.Garding
import Canon.Lemmas.Manifold.SmoothFamilyCurve
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceTermSum
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The function of a slice term

The derivative of a slice term `P` is symmetric, so `P` is the gradient of a function on the affine
space of connections: its value at `A` is the integral of `P` along the segment from `0` to `A`.

## Main definitions

* `FurtherProofs.PropertyP.SliceTerm.function P A`: the function.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.hasDerivAt_function`,
  `FurtherProofs.PropertyP.SliceTerm.hasDerivAt_function_sub_covDeriv`: its derivative along a
  path of connections.
* `FurtherProofs.PropertyP.SliceTerm.enorm_function_sub_le`: it is Lipschitz continuous.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {ι : Type*} {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}

/-- The path from `0` in the direction of a connection. -/
theorem IsConnection.segment {A : ι → N → ℍ[ℝ]} (hA : IsConnection I q A) :
    IsConnectionPath I q fun s => s • A := by
  have h0 : IsConnection I q (0 : ι → N → ℍ[ℝ]) := fun i =>
    ⟨contMDiff_const, fun _ => rfl, fun g x => by simp⟩
  simpa using h0.line hA

/-- A path at a point is differentiable. -/
theorem IsConnectionPath.hasDerivAt {A : ℝ → ι → N → ℍ[ℝ]} (hA : IsConnectionPath I q A) (t : ℝ)
    (i : ι) (x : N) : HasDerivAt (fun s => A s i x) (deriv (fun s => A s i x) t) t :=
  (((hA.contMDiff i).comp (contMDiff_id.prodMk
    contMDiff_const)).contDiff.differentiable (by simp) t).hasDerivAt

variable [IsManifold I ∞ N]

/-- The velocity of a path is a path. -/
theorem IsConnectionPath.velocity {A : ℝ → ι → N → ℍ[ℝ]} (hA : IsConnectionPath I q A) :
    IsConnectionPath I q fun t i x => deriv (fun s => A s i x) t := by
  have hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun z : ℝ × N => deriv (fun s => A s i z.2) z.1 := fun i => by
    obtain ⟨F, hF, hF'⟩ := exists_contMDiff_timeDeriv (F := fun t x => A t i x) (hA.contMDiff i)
    exact hF.congr fun z => (hF' z.1 z.2).deriv
  refine ⟨fun t i => ⟨(hs i).comp (contMDiff_const.prodMk contMDiff_id), fun x => ?_,
    fun g x => ?_⟩, hs⟩
  · have h := ((hA.hasDerivAt t i x).inner ℝ (hasDerivAt_const t (1 : ℍ[ℝ]))).deriv
    simpa [Quaternion.inner_def, ((hA.isConnection _) i).2.1 x] using h.symm
  · refine (((hA.hasDerivAt t i x).const_mul (q g)).mul_const (q g)⁻¹).unique ?_ |>.symm
    simpa only [((hA.isConnection _) i).2.2 g x] using hA.hasDerivAt t i (g • x)

section Inner

variable [Fintype ι]

variable [MeasurableSpace N] {μ : Measure N}

omit [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] in
/-- A bound of the inner product of a one-form with a bounded one. -/
theorem enorm_integral_inner_le {a b : ι → N → ℍ[ℝ]} {C : ℝ≥0} (hb : ∀ i x, ‖b i x‖ₑ ≤ C) :
    ‖∫ x, ∑ i, ⟪a i x, b i x⟫ ∂μ‖ₑ ≤ C * ∫⁻ x, formSize a x ∂μ := by
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun x => (enorm_sum_le _ _).trans ?_
  rw [formSize, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (mul_le_mul' (hb i x) le_rfl)
  simpa only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm] using
    ENNReal.ofReal_le_ofReal (norm_inner_le_norm (a i x) (b i x))

variable [CompactSpace N] [BorelSpace N] [IsFiniteMeasure μ]

/-- **Differentiation under the integral sign** on a closed manifold. -/
theorem hasDerivAt_integral_of_contMDiff {F : ℝ → N → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × N => F z.1 z.2) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, deriv (fun s => F s x) t ∂μ) t := by
  obtain ⟨F', hF', hd⟩ := exists_contMDiff_timeDeriv hF
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
    (isCompact_univ (X := N))).exists_bound_of_continuousOn hF'.continuous.continuousOn
  have hi : ∀ {F : ℝ → N → ℝ}, Continuous (fun z : ℝ × N => F z.1 z.2) → ∀ s,
      Integrable (F s) μ := fun hF s => (hF.comp (Continuous.prodMk_right s)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [(hd t _).deriv]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := fun _ => C)
    (Icc_mem_nhds (sub_one_lt t) (lt_add_one t)) (.of_forall fun s => (hi hF.continuous s).1)
    (hi hF.continuous t) (hi hF'.continuous t).1 (.of_forall fun x s hs => hC (s, x) ⟨hs, trivial⟩)
    (integrable_const C) (.of_forall fun x s _ => hd s x)).2

/-- The derivative of the inner product of two paths. -/
theorem IsConnectionPath.hasDerivAt_integral_inner {A B : ℝ → ι → N → ℍ[ℝ]}
    (hA : IsConnectionPath I q A) (hB : IsConnectionPath I q B) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, ∑ i, ⟪A s i x, B s i x⟫ ∂μ)
      ((∫ x, ∑ i, ⟪A t i x, deriv (fun s => B s i x) t⟫ ∂μ) +
        ∫ x, ∑ i, ⟪deriv (fun s => A s i x) t, B t i x⟫ ∂μ) t := by
  have hi : ∀ {A B : ℝ → ι → N → ℍ[ℝ]}, IsConnectionPath I q A → IsConnectionPath I q B →
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × N => ∑ i, ⟪A z.1 i z.2, B z.1 i z.2⟫ :=
    fun hA hB => contMDiff_finsetSum fun i _ =>
      (contDiff_fst.inner ℝ contDiff_snd).comp_contMDiff
        ((hA.contMDiff i).prodMk_space (hB.contMDiff i))
  have hc : ∀ {A B : ℝ → ι → N → ℍ[ℝ]}, IsConnectionPath I q A → IsConnectionPath I q B →
      Integrable (fun x => ∑ i, ⟪A t i x, B t i x⟫) μ := fun hA hB =>
    ((hi hA hB).continuous.comp (Continuous.prodMk_right t)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (hasDerivAt_integral_of_contMDiff (hi hA hB) t).congr_deriv ?_
  rw [← integral_add (hc hA hB.velocity) (hc hA.velocity hB)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  rw [← Finset.sum_add_distrib]
  exact (HasDerivAt.fun_sum fun i _ => (hA.hasDerivAt t i x).inner ℝ (hB.hasDerivAt t i x)).deriv

end Inner

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] {e : Fin 3 → (x : N) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

namespace SliceTerm

/-- The function with the gradient `P` which vanishes at the connection `0`. -/
def function (P : SliceTerm he q) (A : Fin 3 → N → ℍ[ℝ]) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∫ x, ∑ i, ⟪P.toFun (s • A) i x, A i x⟫ ∂frameVolume e

variable (P : SliceTerm he q)

theorem function_zero : P.function 0 = 0 := by simp [function]

/-- The mean of the derivative of the gradient. -/
theorem lintegral_formSize_deriv_le {A a : Fin 3 → N → ℍ[ℝ]} (hA : IsConnection I q A)
    (ha : IsConnection I q a) : ∫⁻ x, formSize (P.deriv A a) x ∂frameVolume e ≤
      P.majorant.bound * ∫⁻ x, formSize a x ∂frameVolume e := by
  have hm : Measurable (formSize a) :=
    Finset.measurable_sum _ fun i _ => (ha i).1.continuous.enorm.measurable
  refine (lintegral_mono fun x => P.formSize_deriv_le x hA ha).trans ?_
  simpa [eLpNorm_one_eq_lintegral_enorm] using P.majorant.eLpNorm_le hm le_rfl

/-- The function of a multiple. -/
theorem smul_function (c : ℝ) (A : Fin 3 → N → ℍ[ℝ]) : (c • P).function A = c * P.function A := by
  simp only [function, smul_toFun, Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum,
    integral_const_mul, intervalIntegral.integral_const_mul]

variable [CompactSpace N]

/-- The integrand of the function is continuous. -/
private theorem continuous_integral_inner {A : Fin 3 → N → ℍ[ℝ]} (hA : IsConnection I q A) :
    Continuous fun s : ℝ => ∫ x, ∑ i, ⟪P.toFun (s • A) i x, A i x⟫ ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  exact continuous_iff_continuousAt.2 fun s => ((P.isConnectionPath
    hA.segment).hasDerivAt_integral_inner hA.path s).continuousAt

/-- The function of a sum. -/
theorem add_function (Q : SliceTerm he q) {A : Fin 3 → N → ℍ[ℝ]} (hA : IsConnection I q A) :
    (P + Q).function A = P.function A + Q.function A := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hi : ∀ (P : SliceTerm he q) (s : ℝ),
      Integrable (fun x => ∑ i, ⟪P.toFun (s • A) i x, A i x⟫) (frameVolume e) := fun P s =>
    (continuous_finsetSum _ fun i _ => (SliceTerm.isConnection (P := P)
      (hA.segment.isConnection s) i).1.continuous.inner
        (hA i).1.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [function, function, function, ← intervalIntegral.integral_add
    ((P.continuous_integral_inner hA).intervalIntegrable _ _)
    ((Q.continuous_integral_inner hA).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [← integral_add (hi P s) (hi Q s)]
  simp only [add_toFun, Pi.add_apply, inner_add_left, Finset.sum_add_distrib]

omit P in
/-- The function of a finite sum. -/
theorem sum_function {κ : Type*} (s : Finset κ) (P : κ → SliceTerm he q) {A : Fin 3 → N → ℍ[ℝ]}
    (hA : IsConnection I q A) : (sum s P).function A = ∑ k ∈ s, (P k).function A := by
  have h0 : (0 : SliceTerm he q).function A = 0 := by
    have h : ∀ B, (0 : SliceTerm he q).toFun B = 0 := fun _ => rfl
    simp [function, h]
  have h : ∀ l : List κ, (l.map P).sum.function A = (l.map fun k => (P k).function A).sum :=
    fun l => by
      induction l with
      | nil => exact h0
      | cons k l ih =>
        rw [List.map_cons, List.sum_cons, add_function _ _ hA, ih, List.map_cons, List.sum_cons]
  rw [sum, h, Finset.sum_map_toList]

/-- **The gradient of the function of a slice term.** -/
theorem hasDerivAt_function {A : ℝ → Fin 3 → N → ℍ[ℝ]} (hA : IsConnectionPath I q A) (t : ℝ) :
    HasDerivAt (fun t => P.function (A t))
      (∫ x, ∑ i, ⟪P.toFun (A t) i x, _root_.deriv (fun s => A s i x) t⟫ ∂frameVolume e) t := by
  have : IsFiniteMeasure (frameVolume e) := by
    have := isLocallyFiniteMeasure_frameVolume he
    exact CompactSpace.isFiniteMeasure
  set V : ℝ → Fin 3 → N → ℍ[ℝ] := fun t i x => _root_.deriv (fun s => A s i x) t with hV
  have hVp : IsConnectionPath I q V := hA.velocity
  set k : ℝ → ℝ → ℝ := fun t s => ∫ x, ∑ i, ⟪P.toFun (s • A t) i x, V t i x⟫ ∂frameVolume e with hk
  set l : ℝ → ℝ → ℝ := fun t s =>
    ∫ x, ∑ i, ⟪P.deriv (s • A t) (A t) i x, V t i x⟫ ∂frameVolume e with hl
  have hkd : ∀ t s, HasDerivAt (k t) (l t s) s := fun t s => by
    have h := (P.isConnectionPath (hA.isConnection t).segment).hasDerivAt_integral_inner
      (μ := frameVolume e) (hVp.isConnection t).path s
    have h' : ∀ i x, _root_.deriv (fun r : ℝ => P.toFun (r • A t) i x) s =
        P.deriv (s • A t) (A t) i x := fun i x => by
      refine (P.hasDerivAt s i x (hA.isConnection t).segment).deriv.trans ?_
      congr
      funext j y
      simpa using ((hasDerivAt_id s).smul_const (A t j y)).deriv
    simpa [h'] using h
  have hfd : ∀ s t, HasDerivAt
      (fun t => ∫ x, ∑ i, ⟪P.toFun (s • A t) i x, A t i x⟫ ∂frameVolume e)
      (k t s + s * l t s) t := by
    intro s t
    have h := (P.isConnectionPath (hA.smul s)).hasDerivAt_integral_inner
      (μ := frameVolume e) hA t
    have h' : ∀ i x, _root_.deriv (fun r : ℝ => P.toFun (s • A r) i x) t =
        P.deriv (s • A t) (s • V t) i x := fun i x => by
      refine (P.hasDerivAt t i x (hA.smul s)).deriv.trans ?_
      congr
      funext j y
      exact ((hA.hasDerivAt t j y).const_smul s).deriv
    refine h.congr_deriv ?_
    congr 1
    simp only [h']
    rw [P.integral_inner_deriv ((hA.smul s).isConnection t) ((hVp.smul s).isConnection t)
      (hA.isConnection t), hl, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [Finset.mul_sum, inner_smul_left, real_inner_comm]
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ τ ∈ Icc (t - 1) (t + 1), ∀ i x,
      ‖A τ i x‖ₑ ≤ C ∧ ‖V τ i x‖ₑ ≤ C := by
    have hc : ∀ {B : ℝ → Fin 3 → N → ℍ[ℝ]}, IsConnectionPath I q B → ∃ C : ℝ, ∀ τ ∈
        Icc (t - 1) (t + 1), ∀ i x, ‖B τ i x‖ ≤ C := fun {B} hB => by
      obtain ⟨C, hC⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
        (isCompact_univ (X := N))).exists_bound_of_continuousOn
          (f := fun p i => B p.1 i p.2)
          (continuous_pi fun i => (hB.contMDiff i).continuous).continuousOn
      exact ⟨C, fun τ hτ i x => (norm_le_pi_norm _ i).trans (hC (τ, x) ⟨hτ, trivial⟩)⟩
    obtain ⟨C, hC⟩ := hc hA
    obtain ⟨D, hD⟩ := hc hVp
    refine ⟨(max C D).toNNReal, fun τ hτ i x => ?_⟩
    rw [← ofReal_norm, ← ofReal_norm]
    exact ⟨ENNReal.ofReal_le_ofReal ((hC τ hτ i x).trans (le_max_left _ _)),
      ENNReal.ofReal_le_ofReal ((hD τ hτ i x).trans (le_max_right _ _))⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (t - 1) (t + 1),
      ‖k τ s + s * l τ s‖ ≤ D := by
    refine ⟨(C * (P.bound * frameVolume e univ) + C * (P.majorant.bound *
      (3 * C * frameVolume e univ)) : ℝ≥0∞).toReal, fun s hs τ hτ => ?_⟩
    rw [← toReal_enorm]
    refine ENNReal.toReal_mono (by finiteness) ((enorm_add_le _ _).trans (add_le_add ?_ ?_))
    · refine (enorm_integral_inner_le fun i x => (hC τ hτ i x).2).trans (mul_le_mul' le_rfl ?_)
      rw [← lintegral_const]
      exact lintegral_mono fun x => P.formSize_le x ((hA.smul s).isConnection τ)
    · rw [enorm_mul]
      have hs1 : ‖s‖ₑ ≤ 1 := by
        rw [← ofReal_norm, Real.norm_of_nonneg hs.1]
        exact ENNReal.ofReal_le_one.2 hs.2
      refine (mul_le_mul' hs1 (enorm_integral_inner_le fun i x => (hC τ hτ i x).2)).trans ?_
      rw [one_mul]
      refine mul_le_mul' le_rfl ((P.lintegral_formSize_deriv_le ((hA.smul s).isConnection τ)
        (hA.isConnection τ)).trans (mul_le_mul' le_rfl ?_))
      rw [← lintegral_const]
      refine lintegral_mono fun x => (Finset.sum_le_sum fun i _ => (hC τ hτ i x).1).trans ?_
      simp
  have hlc : Continuous (l t) := continuous_iff_continuousAt.2 fun s =>
    ((P.isConnectionPath_deriv (hA.isConnection t).segment
      (hA.isConnection t).path).hasDerivAt_integral_inner (hVp.isConnection t).path s).continuousAt
  have hkc : Continuous fun s => k t s + s * l t s :=
    (continuous_iff_continuousAt.2 fun s => (hkd t s).continuousAt).add (continuous_id.mul hlc)
  have hfc := fun τ => P.continuous_integral_inner (hA.isConnection τ)
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (a := 0) (b := 1)
    (μ := volume) (F := fun τ s => ∫ x, ∑ i, ⟪P.toFun (s • A τ) i x, A τ i x⟫ ∂frameVolume e)
    (F' := fun τ s => k τ s + s * l τ s) (bound := fun _ => D)
    (Icc_mem_nhds (sub_one_lt t) (lt_add_one t))
    (.of_forall fun τ => (hfc τ).aestronglyMeasurable) ((hfc t).intervalIntegrable 0 1)
    hkc.aestronglyMeasurable (.of_forall fun s hs τ hτ => hD s (by
      rw [uIoc_of_le zero_le_one] at hs
      exact Ioc_subset_Icc_self hs) τ hτ) intervalIntegrable_const
    (.of_forall fun s _ τ _ => hfd s τ)).2
  refine h.congr_deriv ?_
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun s => s * k t s) (f' := fun s => k t s + s * l t s)
    (fun s _ => by simpa using (hasDerivAt_id' s).fun_mul (hkd t s)) (hkc.intervalIntegrable 0 1)
  rw [h1]
  simp [hk, hV]

/-- **The function is Lipschitz continuous** for the mean of the difference. -/
theorem enorm_function_sub_le {A B : Fin 3 → N → ℍ[ℝ]} (hA : IsConnection I q A)
    (hB : IsConnection I q B) : ‖P.function B - P.function A‖ₑ ≤
      P.bound * ∫⁻ x, formSize (B - A) x ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hBA : IsConnection I q (B - A) := by
    simpa [sub_eq_add_neg] using (hB.line hA).isConnection (-1)
  have hp : IsConnectionPath I q fun s : ℝ => A + s • (B - A) := hA.line hBA
  have hfin : P.bound * ∫⁻ x, formSize (B - A) x ∂frameVolume e ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top ?_
    simp only [formSize]
    rw [lintegral_finsetSum _ fun i _ => (hBA i).1.continuous.enorm.measurable]
    exact ENNReal.sum_ne_top.2 fun i _ => ((hBA i).1.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).2.ne
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s : ℝ =>
    P.function (A + s • (B - A))) (fun s _ => (P.hasDerivAt_function hp s).hasDerivWithinAt)
    (C := (P.bound * ∫⁻ x, formSize (B - A) x ∂frameVolume e).toReal) fun s _ => by
      rw [← toReal_enorm]
      refine ENNReal.toReal_mono hfin ?_
      have hd : ∀ i x, _root_.deriv (fun r : ℝ => (A + r • (B - A)) i x) s = (B - A) i x :=
        fun i x => by
          simpa using (((hasDerivAt_id' s).smul_const ((B - A) i x)).const_add (A i x)).deriv
      simp only [hd, real_inner_comm]
      exact enorm_integral_inner_le fun i x => (Finset.single_le_sum (f := fun i =>
        ‖P.toFun (A + s • (B - A)) i x‖ₑ) (fun _ _ => zero_le) (Finset.mem_univ i)).trans
          (P.formSize_le x (hp.isConnection s))
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (by simpa using h)

end SliceTerm

section Parts

variable [CompactSpace N] [T2Space N] [BoundarylessManifold I N]

/-- **Integration by parts**: minus the covariant divergence is the adjoint of the covariant
derivative of functions. -/
theorem integral_sum_inner_covDeriv (he : IsLocalFrameOn I E ∞ e univ) {A a : Fin 3 → N → ℍ[ℝ]}
    {f : N → ℍ[ℝ]} (hA : IsConnection I q A) (ha : IsConnection I q a)
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) :
    ∫ x, ∑ i, ⟪a i x, covDeriv e A f i x⟫ ∂frameVolume e =
      -∫ x, ⟪covDivergence he A a x, f x⟫ ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hi : ∀ {f : N → ℝ}, Continuous f → Integrable f (frameVolume e) := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl : ∀ i {f : N → ℍ[ℝ]}, Continuous f → Continuous fun x => ⁅A i x, f x⁆ := fun i f hf =>
    ((hA i).1.continuous.mul hf).sub (hf.mul (hA i).1.continuous)
  have hd : ∀ i {f : N → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → Continuous (frameDeriv e i f) :=
    fun i f hf => (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf).continuous
  have hv : ∀ i {f : N → ℍ[ℝ]}, Continuous f → Continuous fun x => frameDivergence he i x • f x :=
    fun i f hf => (continuous_frameDivergence he i).smul hf
  have hlie : ∀ i x, ⟪a i x, ⁅A i x, f x⁆⟫ = -⟪⁅A i x, a i x⁆, f x⟫ := fun i x => by
    simp only [Quaternion.inner_def, Ring.lie_def]
    simp [(hA i).2.1 x]
    ring
  have h1 : Continuous fun x => ∑ i, ⟪a i x, covDeriv e A f i x⟫ :=
    continuous_finsetSum _ fun i _ => (ha i).1.continuous.inner ((hd i hf).add (hl i hf.continuous))
  have h2 : Continuous fun x => ⟪covDivergence he A a x, f x⟫ :=
    (continuous_finsetSum _ fun i _ => ((hd i (ha i).1).add (hv i (ha i).1.continuous)).add
      (hl i (ha i).1.continuous)).inner hf.continuous
  have hu : ∀ i, Continuous fun x => ⟪frameDeriv e i (a i) x, f x⟫ := fun i =>
    (hd i (ha i).1).inner hf.continuous
  have hw : ∀ i, Continuous fun x => ⟪a i x, frameDeriv e i f x + frameDivergence he i x • f x⟫ :=
    fun i => (ha i).1.continuous.inner ((hd i hf).add (hv i hf.continuous))
  have h3 : ∀ i, ∫ x, (⟪frameDeriv e i (a i) x, f x⟫ +
      ⟪a i x, frameDeriv e i f x + frameDivergence he i x • f x⟫) ∂frameVolume e = 0 := fun i => by
    rw [integral_add (hi (hu i)) (hi (hw i)), FrameDiracType.integral_inner_frameDeriv he i (ha i).1
      hf (HasCompactSupport.of_compactSpace _), neg_add_cancel]
  rw [eq_neg_iff_add_eq_zero, ← integral_add (hi h1) (hi h2)]
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) ((integral_finsetSum Finset.univ
    fun i _ => hi ((hu i).add (hw i))).trans (Finset.sum_eq_zero fun i _ => h3 i))
  simp only [covDivergence, covDeriv, sum_inner, inner_add_left, inner_add_right, hlie,
    ← Finset.sum_add_distrib, real_inner_smul_left, real_inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring

namespace SliceTerm

variable (P : SliceTerm he q) {A : Fin 3 → N → ℍ[ℝ]}

/-- The gradient is orthogonal to the covariant derivatives of functions. -/
theorem integral_sum_inner_toFun_covDeriv (hA : IsConnection I q A) {f : N → ℍ[ℝ]}
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) :
    ∫ x, ∑ i, ⟪P.toFun A i x, covDeriv e A f i x⟫ ∂frameVolume e = 0 := by
  simp [integral_sum_inner_covDeriv he hA (isConnection hA) hf, P.covDivergence_eq_zero _ hA]

/-- **The derivative of the function along a path of any gauge**, `f` being the component of the
connection in the direction of the time. -/
theorem hasDerivAt_function_sub_covDeriv {A : ℝ → Fin 3 → N → ℍ[ℝ]} (hA : IsConnectionPath I q A)
    (t : ℝ) {f : N → ℍ[ℝ]} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) :
    HasDerivAt (fun t => P.function (A t))
      (∫ x, ∑ i, ⟪P.toFun (A t) i x,
        _root_.deriv (fun s => A s i x) t - covDeriv e (A t) f i x⟫ ∂frameVolume e) t := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hP := P.isConnection (hA.isConnection t)
  have hc : ∀ i, Continuous (covDeriv e (A t) f i) := fun i =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf).continuous.add
      ((((hA.isConnection t) i).1.continuous.mul hf.continuous).sub
        (hf.continuous.mul ((hA.isConnection t) i).1.continuous))
  refine (P.hasDerivAt_function hA t).congr_deriv ?_
  simp only [inner_sub_right, Finset.sum_sub_distrib]
  rw [integral_sub, P.integral_sum_inner_toFun_covDeriv (hA.isConnection t) hf, sub_zero]
  · exact (continuous_finsetSum _ fun i _ => (hP i).1.continuous.inner
      ((hA.velocity.isConnection t) i).1.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · exact (continuous_finsetSum _ fun i _ => (hP i).1.continuous.inner
      (hc i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end SliceTerm

end Parts

end FurtherProofs.PropertyP
