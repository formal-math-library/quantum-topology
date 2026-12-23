/-
Critical connections of changed perturbations of the Chern-Simons function.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Gap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.DetectingTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.TermCombination
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.GapTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sum

/-!
# Changed perturbations

Small changes of a regular perturbation of the Chern-Simons function are regular.  Suppose that a
form tests whether connections near a given one have some property.  If it sees a change of the
perturbation, then after a small change of this kind the critical connections nearby have the
property.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.HasTwist.of_gaugeTransform`: gauge transformations
  keep the twist.
* `FurtherProofs.InstantonKnot.SliceTerm.IsCritical.curvature_eq_zero`: critical connections are
  flat where the perturbation vanishes.
* `FurtherProofs.InstantonKnot.SliceTerm.IsRegular.eventually_isRegular_add_combination`: small
  changes of regular perturbations.
* `FurtherProofs.InstantonKnot.SliceTerm.eventually_of_testForm`: test forms.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

section Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}

/-- Gauge transformations keep the twist. -/
theorem QuaternionBundle.HasTwist.of_gaugeTransform {s : Set M}
    {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {g : M → ℍ[ℝ]} (hg : g ∈ F.gaugeGroup)
    (h : F.HasTwist s (F.gaugeTransform g A)) : F.HasTwist s A := by
  intro f f' hf hf' x hx
  have h0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hg
  have h1 {f : M → ℍ[ℝ]} {x : M} (hf : F.IsSmoothAt f x ∧ ∀ i,
      F.deriv i f x + A x i * f x - f x * A x i = 0) :
      F.IsSmoothAt (fun y => (g y)⁻¹ * f y * g y) x ∧ ∀ i,
        F.deriv i (fun y => (g y)⁻¹ * f y * g y) x +
          F.gaugeTransform g A x i * ((g x)⁻¹ * f x * g x) -
            (g x)⁻¹ * f x * g x * F.gaugeTransform g A x i = 0 := by
    refine ⟨isSmoothAt_mul (isSmoothAt_mul (isSmoothAt_inv (hg.1.isSmoothAt x) (h0 x)) hf.1)
      (hg.1.isSmoothAt x), fun i => ?_⟩
    have h2 := covForm_gaugeTransform (A := A) (hg.1.isSmoothAt x) (h0 x) hf.1.isDiffAt i
    rw [covForm_apply, covForm_apply, Ring.lie_def, Ring.lie_def, ← add_sub_assoc, ← add_sub_assoc,
      hf.2 i, mul_zero, zero_mul] at h2
    exact h2
  have h2 := h _ _ (fun x hx => h1 (hf x hx)) (fun x hx => h1 (hf' x hx)) x hx
  have h3 := congrArg (fun a => g x * a * (g x)⁻¹) h2
  simpa [mul_assoc, h0 x] using h3

end Gauge

namespace SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S : SliceTerm F} {ι : Type*} [Fintype ι]

omit [T2Space N] in
/-- The gradient of `S` at a critical connection of a changed term. -/
theorem IsCritical.gradient_eq {Q : SliceTerm F} {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : (S + Q).IsCritical A) (x : N) : S.gradient A x = -Q.toFun A x := PiLp.ext fun i => by
  rw [gradient_apply, PiLp.neg_apply, eq_neg_iff_add_eq_zero, add_assoc]
  exact hA.2 i x

/-- **Small changes** of a regular term are regular. -/
theorem IsRegular.eventually_isRegular_add_combination [ConnectedSpace N] (hS : S.IsRegular)
    (R : ι → SliceTerm F) : ∀ᶠ c in 𝓝 (0 : ι → ℝ), (S + combination R c).IsRegular := by
  obtain ⟨δ, hδ, c₀, hc₀, h⟩ := S.exists_norm_le_hessian hS
  have h1 : ∀ᶠ c : ι → ℝ in 𝓝 0, ∑ j, |c j| * ((R j).bound : ℝ) < δ := by
    have h1 : Continuous fun c : ι → ℝ => ∑ j, |c j| * ((R j).bound : ℝ) := by fun_prop
    exact (h1.tendsto 0).eventually_lt_const (by simpa using hδ)
  have h2 : ∀ᶠ c : ι → ℝ in 𝓝 0, ∑ j, |c j| * ((R j).majorant.bound : ℝ) < c₀ := by
    have h1 : Continuous fun c : ι → ℝ => ∑ j, |c j| * ((R j).majorant.bound : ℝ) := by fun_prop
    exact (h1.tendsto 0).eventually_lt_const (by simpa using hc₀)
  filter_upwards [h1, h2] with c h1 h2 A hA u hu
  have h3 := h A hA.1 (fun x => by
    rw [hA.gradient_eq, norm_neg, combination_toFun, Finset.sum_apply]
    refine (norm_sum_le_of_le _ fun j _ => ?_).trans h1.le
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (enorm_le_coe.1 ((R j).enorm_le x hA.1)))
      (norm_nonneg _)) u
  have h4 : S.hessian hA.1 u = -(combination R c).hessianTerm hA.1 u := by
    rw [eq_neg_iff_add_eq_zero, ← hu]
    exact (add_assoc _ _ _).trans (congrArg (F.hessian hA.1.1 u + ·) (DFunLike.ext _ _ fun x =>
      Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (add_zero 0) rfl))))
  have h5 : ‖(combination R c).hessianTerm hA.1 u‖ ≤
      (∑ j, |c j| * ((R j).majorant.bound : ℝ)) * ‖u‖ := by
    rw [hessianTerm_combination, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((R j).norm_hessianTerm_le hA.1 u) (abs_nonneg _)
  rw [h4, norm_neg] at h3
  by_contra h0
  exact (h3.trans h5).not_gt (mul_lt_mul_of_pos_right h2 (norm_pos_iff.2 h0))

omit [I.Boundaryless] [T2Space N] [CompactSpace N] in
/-- Where its term vanishes a critical connection is flat. -/
theorem IsCritical.curvature_eq_zero {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : S.IsCritical A)
    {x : N} (hx : S.toFun A x = 0) (i j : Fin 3) : F.curvature A i j x = 0 := by
  have h1 (k : Fin 3) : F.curvature A (k + 1) (k + 2) x = 0 := by
    have h2 := hA.2 k x
    rwa [hx, PiLp.zero_apply, add_zero] at h2
  have h2 : ∀ i j : Fin 3, i = j ∨ ∃ k, i = k + 1 ∧ j = k + 2 ∨ i = k + 2 ∧ j = k + 1 := by decide
  obtain rfl | ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h2 i j
  · linear_combination (norm := module) (1 / 2 : ℝ) • F.curvature_swap A i i x
  · exact h1 k
  · rw [F.curvature_swap, h1, neg_zero]

omit [T2Space N] in
/-- **Test forms.**  At connections near `X` without the property `p` the form `u` sees the gradient
of `S` to second order only.  If it sees the term `P` at `X`, then for small positive `s` the
critical connections of `S + s • P` near `X` have the property `p`. -/
theorem eventually_of_testForm {X u : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hX : F.IsConnection X)
    (hu : F.IsConnection u) {p : (N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → Prop} {C : ℝ}
    (hC : ∀ A, ∀ m ≤ 1, F.IsConnection A → (∀ y, ‖A y - X y‖ ≤ m) → ¬p A →
      |∫ y, ⟪S.gradient A y, u y⟫ ∂T.volume| ≤ C * m ^ 2) {P : SliceTerm F}
    (hP : ∫ y, ⟪P.toFun X y, u y⟫ ∂T.volume ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ A, F.IsConnection A → (∀ y, S.gradient A y = -(s • P.toFun A y)) →
      (∀ y, ‖A y - X y‖ ≤ c * s) → p A := by
  set κ := ∫ y, ⟪P.toFun X y, u y⟫ ∂T.volume
  obtain ⟨U, hU⟩ := isCompact_univ.exists_bound_of_continuousOn hu.1.continuous_norm.continuousOn
  simp only [norm_norm] at hU
  set D := C * c ^ 2 + P.bound * c * |U| * T.volume.real univ
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, s * D < |κ| ∧ c * s ≤ 1 := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds (.and ?_ ?_)
    · exact (((continuous_id.mul continuous_const).tendsto (0 : ℝ))).eventually_lt_const
        (by simpa using hP)
    · exact (((continuous_const.mul continuous_id).tendsto (0 : ℝ))).eventually_le_const (by simp)
  filter_upwards [h1, self_mem_nhdsWithin] with s hs (hs0 : 0 < s) A hA hg hAX
  by_contra hp
  have h2 := hC A _ hs.2 hA hAX hp
  have h3 : ∫ y, ⟪S.gradient A y, u y⟫ ∂T.volume = -(s * ∫ y, ⟪P.toFun A y, u y⟫ ∂T.volume) := by
    rw [← integral_const_mul, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun y => by
      simp only [hg y, inner_neg_left, real_inner_smul_left])
  have h4 : |∫ y, ⟪P.toFun A y, u y⟫ ∂T.volume - κ| ≤
      P.bound * (c * s) * |U| * T.volume.real univ := by
    rw [← integral_sub (P.integrable_inner hA hu) (P.integrable_inner hX hu), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun y => ?_)
    rw [← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul
      (P.norm_toFun_sub_le hA hX (by positivity) hAX y) ((hU y (mem_univ y)).trans (le_abs_self U))
      (norm_nonneg _) (by positivity))
  rw [h3, abs_neg, abs_mul, abs_of_pos hs0] at h2
  have h5 : |∫ y, ⟪P.toFun A y, u y⟫ ∂T.volume| ≤ C * c ^ 2 * s :=
    le_of_mul_le_mul_left (h2.trans_eq (by ring)) hs0
  have h6 := abs_sub_abs_le_abs_sub κ (∫ y, ⟪P.toFun A y, u y⟫ ∂T.volume)
  rw [abs_sub_comm] at h6
  exact hs.1.not_ge (by linear_combination h6 + h4 + h5)

end SliceTerm

end FurtherProofs.InstantonKnot
