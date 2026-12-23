/-
Smooth slice terms along lines of connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceBound
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SmoothTermSum
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SliceOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TimeWeight
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SlicePath

/-!
# Smooth slice terms along lines

The function of a smooth slice term over a closed orbifold is smooth along the lines in the space of
connections.  Its derivatives along the lines with bounded directions are bounded, and so are those
of the gradient.

## Main results

* `FurtherProofs.Orbifold.SliceField.exists_orderSize_iteratedDeriv_le`: the covariant derivatives
  of the derivatives of the gradient along lines.
* `FurtherProofs.Orbifold.SliceField.IsBound.norm_iteratedDeriv_le`: the derivatives of the
  gradient along lines.
* `FurtherProofs.Orbifold.SliceTerm.contDiff_function_line`,
  `FurtherProofs.Orbifold.SliceTerm.abs_iteratedDeriv_function_le`: the derivatives of the
  function along lines.
-/

open scoped ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

/-- **Derivatives of all orders under the integral.** -/
private theorem contDiff_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : ℝ → α → ℝ} (h1 : ∀ x, ContDiff ℝ ∞ fun s => g s x)
    (h2 : ∀ j s, AEStronglyMeasurable (fun x => iteratedDeriv j (fun s => g s x) s) μ)
    (h3 : ∀ j, ∃ K, ∀ s x, ‖iteratedDeriv j (fun s => g s x) s‖ ≤ K) :
    ContDiff ℝ ∞ (fun s => ∫ x, g s x ∂μ) ∧ ∀ j, iteratedDeriv j (fun s => ∫ x, g s x ∂μ) =
      fun s => ∫ x, iteratedDeriv j (fun s => g s x) s ∂μ := by
  have h4 (j : ℕ) (s : ℝ) : HasDerivAt (fun s => ∫ x, iteratedDeriv j (fun s => g s x) s ∂μ)
      (∫ x, iteratedDeriv (j + 1) (fun s => g s x) s ∂μ) s := by
    obtain ⟨K, hK⟩ := h3 j
    obtain ⟨K', hK'⟩ := h3 (j + 1)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem (.of_forall (h2 j))
      (Integrable.of_bound (h2 j s) K (.of_forall (hK s))) (h2 (j + 1) s)
      (.of_forall fun x s _ => hK' s x) (integrable_const K') (.of_forall fun x s _ => ?_)).2
    rw [iteratedDeriv_succ]
    exact ((h1 x).differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j)
      s).hasDerivAt
  have h5 (j : ℕ) : iteratedDeriv j (fun s => ∫ x, g s x ∂μ) =
      fun s => ∫ x, iteratedDeriv j (fun s => g s x) s ∂μ := by
    induction j with
    | zero => simp only [iteratedDeriv_zero]
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext fun s => (h4 j s).deriv
  refine ⟨contDiff_of_differentiable_iteratedDeriv fun j _ => ?_, h5⟩
  rw [h5]
  exact fun s => (h4 j s).differentiableAt

/-- Derivatives of all orders of the image under a linear map. -/
theorem iteratedDeriv_clm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) {f : ℝ → V} (hf : ContDiff ℝ ∞ f)
    (j : ℕ) (s : ℝ) : iteratedDeriv j (fun s => L (f s)) s = L (iteratedDeriv j f s) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  exact congrArg (fun M => M fun _ => 1)
    (L.iteratedFDeriv_comp_left hf.contDiffAt (i := j) (by exact_mod_cast le_top))

/-- A function which is the identity near zero and has bounded derivatives. -/
private theorem exists_eventuallyEq_id : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ k, ∃ C, ∀ t, |iteratedDeriv k χ t| ≤ C) ∧ ∀ᶠ t in 𝓝 0, χ t = t := by
  let ψ : ContDiffBump (0 : ℝ) := default
  have h1 : ContDiff ℝ ∞ fun t => ψ t * t := ψ.contDiff.mul contDiff_id
  refine ⟨_, h1, fun k => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := (h1.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)
      ).bounded_above_of_compact_support ((ψ.hasCompactSupport.mul_right).iteratedFDeriv k)
    refine ⟨C, fun t => ?_⟩
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC t
  · filter_upwards [ψ.eventuallyEq_one] with t ht
    rw [ht, Pi.one_apply, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

section Orders

variable [I.Boundaryless]

/-- The covariant derivatives of a line of connections. -/
private theorem exists_orderSize_line_le (F : QuaternionBundle T) (m : ℕ) : ∃ C : ℝ≥0, ∀ A a,
    F.IsConnection A → F.IsConnection a → ∀ x, F.forms.cylinder.orderSize m
      (fun p : ℝ × N => (A + p.1 • a) p.2) (0, x) ≤
        F.forms.orderSize m A x + C * F.forms.orderSize m a x := by
  obtain ⟨χ, h1, h2, h3⟩ := exists_eventuallyEq_id
  obtain ⟨C, hC⟩ := T.exists_orderSize_smul_le m h1 h2
  refine ⟨C, fun A a hA ha x => ?_⟩
  have h4 := hA.path.isSmooth
  have h5 := ha.path.isSmooth
  have h6 : F.forms.cylinder.IsSmooth fun p : ℝ × N => χ p.1 • a p.2 :=
    h5.smul (h1.contMDiff.comp contMDiff_fst)
  rw [← F.forms.orderSize_cylinder m hA.1 (0, x), ← F.forms.orderSize_cylinder m ha.1 (0, x)]
  refine Eq.trans_le (MetricBundle.orderSize_congr_of_eventuallyEq m ?_)
    ((MetricBundle.orderSize_add_le m h4 h6 (0, x)).trans (add_le_add_right (hC _ _ _ h5 _) _))
  filter_upwards [continuousAt_fst.eventually h3] with p hp
  simp [hp]

/-- The covariant derivatives of the derivatives in time. -/
private theorem orderSize_iteratedDeriv_le {f : ℝ × N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hf : F.forms.cylinder.IsSmooth f) (m j : ℕ) (t : ℝ) (x : N) :
    F.forms.orderSize m (fun y => iteratedDeriv j (fun s => f (s, y)) t) x ≤
      F.forms.cylinder.orderSize (m + j) f (t, x) := by
  induction j generalizing f with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact F.forms.orderSize_slice_le m hf t x
  | succ j ih =>
    have h1 (y : N) : iteratedDeriv (j + 1) (fun s => f (s, y)) t =
        iteratedDeriv j (fun s => F.forms.cylinder.deriv 0 f (s, y)) t := by
      rw [iteratedDeriv_succ']
      exact congrArg (fun g => iteratedDeriv j g t) (funext fun s =>
        (MetricBundle.hasDerivAt_cylinder (hf.isDiffAt (s, y))).deriv)
    simp only [h1]
    exact (ih hf.cylinder_deriv_zero).trans (F.forms.orderSize_deriv_zero_le (m + j) hf (t, x))

end Orders

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]

namespace SliceField

variable {P : SliceField F}

/-- The averages of a bounded function. -/
private theorem majorant_le (P : SliceField F) {u : N → ℝ≥0∞} {K : ℝ≥0} (h : ∀ y, u y ≤ K)
    (x : N) : P.majorant.toFun u x ≤ K * P.bound := by
  refine (P.majorant.mono (fun y => (h y).trans_eq (mul_one _).symm) x).trans
    ((congrFun (P.majorant.smul K measurable_const) x).trans_le ?_)
  exact mul_le_mul_right (P.majorant_one_le x) _

/-- **The covariant derivatives of the derivatives of the gradient** along lines. -/
theorem exists_orderSize_iteratedDeriv_le [I.Boundaryless] (F : QuaternionBundle T) (m j : ℕ)
    (K : ℝ≥0) : ∃ D : ℝ≥0, ∀ (P : SliceField F) (C : ℝ≥0), P.IsBound (m + j) C →
      ∀ A a, F.IsConnection A → F.IsConnection a → (∀ x, F.forms.orderSize (m + j) A x ≤ K) →
        (∀ x, F.forms.orderSize (m + j) a x ≤ K) → ∀ x, F.forms.orderSize m
          (fun x => iteratedDeriv j (fun s : ℝ => P.toFun (A + s • a) x) 0) x ≤
            (C * (1 + D * C) ^ (m + j) : ℝ≥0) := by
  obtain ⟨D, hD⟩ := exists_orderSize_line_le F (m + j)
  refine ⟨K + D * K, fun P C hC A a hA ha hAK haK x => ?_⟩
  set R : ℝ≥0 := 1 + (K + D * K) * C
  refine (orderSize_iteratedDeriv_le (P.isConnectionPath (hA.line ha)).isSmooth m j 0 x).trans
    ((hC.orderSize_le 0 x (hA.line ha) le_self_add fun i hi him => ?_).trans_eq
      (by push_cast; rfl))
  have h1 (y : N) : F.forms.cylinder.orderSize i (fun p : ℝ × N => (A + p.1 • a) p.2) (0, y) ≤
      (K + D * K : ℝ≥0) := by
    refine (MetricBundle.orderSize_le_orderSize him).trans ((hD A a hA ha y).trans ?_)
    push_cast
    exact add_le_add (hAK y) (mul_le_mul_right (haK y) _)
  refine (P.majorant_le h1 x).trans ?_
  exact_mod_cast ((mul_le_mul_right hC.bound_le _).trans le_add_self).trans
    (le_self_pow₀ le_self_add (Nat.one_le_iff_ne_zero.1 hi) : R ≤ R ^ i)

/-- **The derivatives of the gradient** along lines with bounded directions. -/
theorem IsBound.norm_iteratedDeriv_le {j : ℕ} {C R : ℝ≥0} (hC : P.IsBound (j - 1) C)
    {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) (ha : F.IsConnection a)
    (hR : ∀ x, ‖a x‖ ≤ R) (s : ℝ) (x : N) :
    ‖iteratedDeriv j (fun s : ℝ => P.toFun (A + s • a) x) s‖ ≤ (C * (R * C) ^ j : ℝ≥0) := by
  cases j with
  | zero =>
    rw [iteratedDeriv_zero, pow_zero, mul_one]
    exact enorm_le_coe.1 ((P.enorm_le x (hA.add (ha.const_smul s))).trans
      (ENNReal.coe_le_coe.2 hC.bound_le))
  | succ j =>
    have h1 := congrFun (iteratedDeriv_comp_const_add (j + 1)
      (fun s : ℝ => P.toFun (A + s • a) x) s) 0
    simp only [add_zero, add_smul, ← add_assoc] at h1
    rw [← h1]
    refine enorm_le_coe.1 ((hC.iteratedDeriv_le x (hA.add (ha.const_smul s)) ha).trans ?_)
    push_cast
    refine mul_le_mul_right (pow_le_pow_left' ((P.majorant_le
      (fun y => enorm_le_coe.2 (hR y)) x).trans ?_) _) _
    exact mul_le_mul_right (ENNReal.coe_le_coe.2 hC.bound_le) _

end SliceField

namespace SliceTerm

variable [I.Boundaryless] [CompactSpace N] {S : SliceTerm F}
  {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The derivatives of the function along a line. -/
private theorem iteratedDeriv_function_line (hS : S.IsSmoothTerm) (hA : F.IsConnection A)
    (ha : F.IsConnection a) : ContDiff ℝ ∞ (fun s : ℝ => S.function (A + s • a)) ∧
      ∀ (j : ℕ) (s : ℝ), iteratedDeriv (j + 1) (fun s : ℝ => S.function (A + s • a)) s =
        ∫ x, ⟪a x, iteratedDeriv j (fun s : ℝ => S.toFun (A + s • a) x) s⟫ ∂T.volume := by
  have h1 (s : ℝ) : HasDerivAt (fun s : ℝ => S.function (A + s • a))
      (∫ x, ⟪a x, S.toFun (A + s • a) x⟫ ∂T.volume) s := by
    have h2 := S.hasDerivAt_function s (hA.line ha)
    have h3 (x : N) : deriv (fun s : ℝ => (A + s • a) x) s = a x :=
      (((hasDerivAt_id s).smul_const (a x)).const_add (A x)).deriv.trans (one_smul ℝ (a x))
    simpa only [h3, real_inner_comm] using h2
  have hc (x : N) : ContDiff ℝ ∞ fun s : ℝ => S.toFun (A + s • a) x :=
    hS.contDiff_line hA.path ha.path 0 x
  have h2 (j : ℕ) (s : ℝ) (x : N) :
      iteratedDeriv j (fun s : ℝ => ⟪a x, S.toFun (A + s • a) x⟫) s =
        ⟪a x, iteratedDeriv j (fun s : ℝ => S.toFun (A + s • a) x) s⟫ :=
    iteratedDeriv_clm (innerSL ℝ (a x)) (hc x) j s
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn ha.1.continuous_norm.continuousOn
  have haR (x : N) : ‖a x‖ ≤ R.toNNReal :=
    ((le_abs_self _).trans (hR x (mem_univ x))).trans (Real.le_coe_toNNReal R)
  obtain ⟨h3, h4⟩ := contDiff_integral (μ := T.volume)
    (g := fun s x => ⟪a x, S.toFun (A + s • a) x⟫) (fun x => contDiff_const.inner ℝ (hc x))
    (fun j s => by
      simp only [h2]
      exact (ha.1.stronglyMeasurable.inner (((hS.isSmoothFamily_line hA.path ha.path
        ).iteratedDeriv_snd j).isSmooth (mem_univ ((0 : ℝ), s))).stronglyMeasurable
          ).aestronglyMeasurable) fun j => by
      obtain ⟨C, hC⟩ := hS.exists_isBound (j - 1)
      refine ⟨R.toNNReal * (C * (R.toNNReal * C) ^ j : ℝ≥0), fun s x => ?_⟩
      rw [h2]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (haR x)
        (hC.norm_iteratedDeriv_le hA ha haR s x) (norm_nonneg _) (NNReal.coe_nonneg _))
  have h5 := funext fun s => (h1 s).deriv
  refine ⟨contDiff_infty_iff_deriv.2 ⟨fun s => (h1 s).differentiableAt, h5 ▸ h3⟩, fun j s => ?_⟩
  rw [iteratedDeriv_succ', h5, h4]
  simp only [h2]

/-- **The function is smooth** along lines. -/
theorem contDiff_function_line (hS : S.IsSmoothTerm) (hA : F.IsConnection A)
    (ha : F.IsConnection a) : ContDiff ℝ ∞ fun s : ℝ => S.function (A + s • a) :=
  (iteratedDeriv_function_line hS hA ha).1

/-- **The derivatives of the function** along lines with bounded directions. -/
theorem abs_iteratedDeriv_function_le (hS : S.IsSmoothTerm) {j : ℕ} {C : ℝ≥0}
    (hC : ∀ i ≤ j, S.IsBound i C) (hA : F.IsConnection A) (ha : F.IsConnection a)
    (h1 : ∀ x, ‖a x‖ ≤ 1) : |iteratedDeriv j (fun s : ℝ => S.function (A + s • a)) 0| ≤
      (1 + T.volume.real univ) * (C * (1 + C) ^ j) := by
  have hv : 0 ≤ T.volume.real univ := measureReal_nonneg
  have hC0 : (0 : ℝ) ≤ C := C.2
  cases j with
  | zero =>
    rw [iteratedDeriv_zero, pow_zero, mul_one]
    have h2 : (S.bound : ℝ) ≤ C := (hC 0 le_rfl).bound_le
    nlinarith [S.abs_function_le (hA.add (ha.const_smul (0 : ℝ)))]
  | succ j =>
    rw [(iteratedDeriv_function_line hS hA ha).2]
    have h2 (x : N) : ‖⟪a x, iteratedDeriv j (fun s : ℝ => S.toFun (A + s • a) x) 0⟫‖ ≤
        C * (1 + C) ^ (j + 1) := by
      refine (norm_inner_le_norm _ _).trans ((mul_le_mul (h1 x) ((hC (j - 1) (by omega)
        ).norm_iteratedDeriv_le (R := 1) hA ha h1 0 x) (norm_nonneg _) zero_le_one).trans ?_)
      push_cast
      rw [one_mul, one_mul]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hC0 (le_add_of_nonneg_left zero_le_one)
        j).trans (pow_le_pow_right₀ (le_add_of_nonneg_right hC0) j.le_succ)) hC0
    refine (norm_integral_le_of_norm_le_const (.of_forall h2)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end SliceTerm

end FurtherProofs.Orbifold
