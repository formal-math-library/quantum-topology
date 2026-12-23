/-
Evolution equations whose scalar part becomes positive.
-/
import Canon.Lemmas.FloerAnalysis.CR.ModelSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ScalarPart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WithForms
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Solutions of scalar parts

Let the part of an evolution equation in the direction of a section over the slice be a scalar
equation `ν' + l ν = g`.  If it is invertible and if the coefficient `l` is changed from a negative
to a positive number, then the equation becomes invertible with one further condition: the product
with a positive multiple of the section.

## Main results

* `FurtherProofs.InstantonKnot.hasDerivAt_inner_slicePath`: the scalar equation.
* `FurtherProofs.InstantonKnot.isInvertible_withForms_of_scalarPart`: the changed equation.
-/

open scoped Manifold ContDiff BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

/-- The primitive of a function which changes its sign. -/
private theorem exists_le_integral {a : ℝ → ℝ} (ha : Continuous a) {r : ℝ} (hr : 0 < r)
    (h₀ : ∀ᶠ t in atBot, a t ≤ -r) (h₁ : ∀ᶠ t in atTop, r ≤ a t) :
    ∃ C, ∀ t, r * |t| - C ≤ ∫ s in 0..t, a s := by
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.1 h₀
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 h₁
  set R := max |T₀| |T₁|
  have hR : 0 ≤ R := (abs_nonneg _).trans (le_max_left _ _)
  have hi (s t : ℝ) := ha.intervalIntegrable (μ := volume) s t
  have hc : Continuous fun t => ∫ s in 0..t, a s := intervalIntegral.continuous_primitive hi 0
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn (s := Icc (-R) R)
  have hM0 (t : ℝ) (ht : t ∈ Icc (-R) R) : -M ≤ ∫ s in 0..t, a s := (abs_le.1 (hM t ht)).1
  refine ⟨M + r * R, fun t => ?_⟩
  rcases le_or_gt |t| R with ht | ht
  · have := hM0 t (abs_le.1 ht)
    nlinarith
  rcases lt_abs.1 ht with h | h
  · have h1 := intervalIntegral.integral_mono_on h.le (intervalIntegrable_const (c := r)) (hi R t)
      fun s hs => hT₁ s ((le_abs_self T₁).trans ((le_max_right _ _).trans hs.1))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 R) (hi R t)
    have h3 := hM0 R ⟨by linarith, le_rfl⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    rw [abs_of_pos (hR.trans_lt h), ← h2]
    linarith
  · have h1 := intervalIntegral.integral_mono_on (by linarith : t ≤ -R) (hi t (-R))
      (intervalIntegrable_const (c := -r)) fun s hs => hT₀ s (by
        linarith [hs.2, neg_abs_le T₀, le_max_left |T₀| |T₁|])
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t (-R))
    have h3 := hM0 (-R) ⟨le_rfl, by linarith⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    rw [abs_of_neg (by linarith)]
    linarith

/-- **A positive solution** of a scalar equation whose coefficient becomes positive. -/
private theorem exists_positive {a : ℝ → ℝ} (ha : Continuous a) {r : ℝ} (hr : 0 < r)
    (h₀ : ∀ᶠ t in atBot, a t ≤ -r) (h₁ : ∀ᶠ t in atTop, r ≤ a t) :
    ∃ (u : ℝ → ℝ) (C : ℝ), ∀ t, 0 < u t ∧ HasDerivAt u (-(a t * u t)) t ∧
      u t ≤ C * Real.exp (-r * |t|) := by
  obtain ⟨C, hC⟩ := exists_le_integral ha hr h₀ h₁
  refine ⟨fun t => Real.exp (-∫ s in 0..t, a s), Real.exp C, fun t => ⟨Real.exp_pos _,
    (ha.integral_hasStrictDerivAt 0 t).hasDerivAt.neg.exp.congr_deriv (by simp [mul_comm]), ?_⟩⟩
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [hC t])

/-- **Solutions of a scalar equation** whose coefficient becomes positive. -/
private theorem exists_solution {a u : ℝ → ℝ} {C r : ℝ} (hu : ∀ t, 0 < u t ∧
    HasDerivAt u (-(a t * u t)) t ∧ u t ≤ C * Real.exp (-r * |t|)) {m : ℝ → ℝ} (hm : Continuous m)
    (hmc : HasCompactSupport m) : ∃ (v : ℝ → ℝ) (C : ℝ), ∀ t, HasDerivAt v (m t - a t * v t) t ∧
      |v t| ≤ C * Real.exp (-r * |t|) := by
  have hc : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).2.1.continuousAt
  have hg : Continuous fun t => (u t)⁻¹ * m t := (hc.inv₀ fun t => (hu t).1.ne').mul hm
  have hgi := hg.integrable_of_hasCompactSupport (μ := volume) hmc.mul_left
  refine ⟨fun t => u t * ∫ s in 0..t, (u s)⁻¹ * m s, C * ∫ t, ‖(u t)⁻¹ * m t‖, fun t => ⟨?_, ?_⟩⟩
  · refine ((hu t).2.1.mul (hg.integral_hasStrictDerivAt 0 t).hasDerivAt).congr_deriv ?_
    rw [mul_inv_cancel_left₀ (hu t).1.ne']
    ring
  · have h1 : |∫ s in 0..t, (u s)⁻¹ * m s| ≤ ∫ t, ‖(u t)⁻¹ * m t‖ :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
        (setIntegral_le_integral hgi.norm (.of_forall fun _ => norm_nonneg _))
    rw [abs_mul, abs_of_pos (hu t).1, mul_right_comm]
    exact mul_le_mul (hu t).2.2 h1 (abs_nonneg _) ((hu t).1.le.trans (hu t).2.2)

/-- Solutions without right-hand side are multiples of a positive function. -/
private theorem eq_mul_of_hasDerivAt {a u v : ℝ → ℝ}
    (hu : ∀ t, 0 < u t ∧ HasDerivAt u (-(a t * u t)) t)
    (hv : ∀ t, HasDerivAt v (-(a t * v t)) t) (t : ℝ) : v t = v 0 / u 0 * u t := by
  have h (t : ℝ) : HasDerivAt (fun t => v t / u t) 0 t :=
    ((hv t).div (hu t).2 (hu t).1.ne').congr_deriv (by ring)
  have h1 : v t / u t = v 0 / u 0 := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) t 0
  rw [← h1, div_mul_cancel₀ _ (hu t).1.ne']

/-- Bounded solutions of `v' + l v = 0` vanish. -/
private theorem eq_zero_of_hasDerivAt {l : ℝ} (hl : l ≠ 0) {v : ℝ → ℝ}
    (hv : ∀ t, HasDerivAt v (-(l * v t)) t) {M : ℝ} (hM : ∀ t, |v t| ≤ M) (t : ℝ) : v t = 0 := by
  have h1 (t : ℝ) : 0 < Real.exp (-(l * t)) ∧
      HasDerivAt (fun t => Real.exp (-(l * t))) (-(l * Real.exp (-(l * t)))) t :=
    ⟨Real.exp_pos _, ((hasDerivAt_id t).const_mul l).neg.exp.congr_deriv (by simp [mul_comm])⟩
  have h2 (t : ℝ) : v t = v 0 * Real.exp (-(l * t)) := by
    simpa using eq_mul_of_hasDerivAt (a := fun _ => l) h1 hv t
  by_contra h0
  have h3 : 0 < |v 0| := abs_pos.2 fun h3 => h0 (by rw [h2, h3, zero_mul])
  have h4 := hM (-(M / |v 0| / l))
  rw [h2, abs_mul, Real.abs_exp, mul_neg, mul_div_cancel₀ _ hl, neg_neg] at h4
  have h5 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (M / |v 0|)) h3.le
  rw [mul_add, mul_div_cancel₀ _ h3.ne'] at h5
  linarith

/-- Functions with compact support decay at both ends. -/
private theorem exists_abs_le_exp {g : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (r : ℝ) : ∃ C, ∀ t, |g t| ≤ C * Real.exp (-r * |t|) := by
  have h1 : Continuous fun t => g t * Real.exp (r * |t|) := by fun_prop
  obtain ⟨C, hC⟩ := h1.bounded_above_of_compact_support hgc.mul_right
  refine ⟨C, fun t => ?_⟩
  have h2 := mul_le_mul_of_nonneg_right (hC t) (Real.exp_pos (-(r * |t|))).le
  rwa [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, mul_assoc, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, mul_one, ← neg_mul] at h2

/-- Continuous functions which decay at both ends are square integrable. -/
private theorem memLp_of_norm_le_exp {G : Type*} [NormedAddCommGroup G] {g : ℝ → G}
    (hg : Continuous g) {C r : ℝ} (hr : 0 < r) (h : ∀ t, ‖g t‖ ≤ C * Real.exp (-r * |t|)) :
    MemLp g 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2 <|
    ((FloerAnalysis.integrable_exp_neg_const_mul_abs (mul_pos two_pos hr)).const_mul (C ^ 2)).mono'
      (by fun_prop) (.of_forall fun t => ?_)
  have h1 : C ^ 2 * Real.exp (-(2 * r) * |t|) = (C * Real.exp (-r * |t|)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [norm_pow, norm_norm, h1]
  exact pow_le_pow_left₀ (norm_nonneg _) (h t) 2

namespace FurtherProofs.InstantonKnot

/-- An operator which is onto, and whose kernel is a line, is invertible with one condition. -/
private theorem isInvertible_withForms_of_surjective {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {L : E →L[ℝ] F} {ℓ : E →L[ℝ] Fin 1 → ℝ} (h : ∀ x, L x = 0 → ℓ x = 0 → x = 0)
    (hL : Function.Surjective L) {w : E} (hw : L w = 0) (hw' : ℓ w 0 ≠ 0) :
    (withForms L ℓ).IsInvertible := by
  have h1 : (L.prod ℓ).ker = ⊥ := LinearMap.ker_eq_bot'.2 fun x hx =>
    h x (congrArg Prod.fst hx) (congrArg Prod.snd hx)
  have h2 : (L.prod ℓ).range = ⊤ := LinearMap.range_eq_top.2 fun ⟨g, y⟩ => by
    obtain ⟨x, rfl⟩ := hL g
    refine ⟨x + ((y 0 - ℓ x 0) / ℓ w 0) • w, Prod.ext ?_ (funext fun i => ?_)⟩
    · show L _ = _
      rw [map_add, map_smul, hw, smul_zero, add_zero]
    · obtain rfl := Subsingleton.elim i 0
      show ℓ _ 0 = _
      rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hw',
        add_sub_cancel]
  have h3 : (L.prod ℓ).IsInvertible :=
    ⟨.ofBijective _ h1 h2, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  exact h3.comp ⟨ContinuousLinearEquiv.prodUnique ℝ E (Fin 0 → ℝ), rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} (h : IsParallelSymbol F F β)
  (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
  (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
  {φ : SmoothSection F}

include hs hcl

/-- **The scalar equation** for the part of a solution in the direction of a section, if the
right-hand side is continuous. -/
theorem hasDerivAt_inner_slicePath
    {B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {l : ℝ → ℝ}
    (hB : ∀ t (v : SmoothSection F), ⟪(φ : Completion (SmoothSection F)),
      h.operator v + B t v⟫ = l t * ⟪φ, v⟫) {J : F.cylinder.jets}
    {g : ℝ → Completion (SmoothSection F)} (hg : Continuous g)
    (hJ : F.sliceEquiv (F.evolution β B J) =ᵐ[volume] g) (t : ℝ) :
    HasDerivAt (fun t => ⟪(φ : Completion (SmoothSection F)), F.slicePath J t⟫)
      (⟪(φ : Completion (SmoothSection F)), g t⟫ -
        l t * ⟪(φ : Completion (SmoothSection F)), F.slicePath J t⟫) t := by
  have hA := h.isSymmetric_operator hs
  have h1 := (h.isTimeOperator hs hcl).isWeak (fun v w => by simp [hA v w]) hg hJ φ t
  have h2 (x : Completion (SmoothSection F)) :
      ⟪x, (h.operator φ : Completion (SmoothSection F))⟫ + ⟪B t x, φ⟫ =
        l t * ⟪(φ : Completion (SmoothSection F)), x⟫ := by
    refine Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun v => ?_
    have h3 := hB t v
    rw [inner_add_right, Completion.inner_coe, ← hA] at h3
    rw [Completion.inner_coe, Completion.inner_coe, real_inner_comm, ← h3,
      real_inner_comm (B t v)]
  refine (h1.congr_of_eventuallyEq (.of_forall fun s => real_inner_comm _ _)).congr_deriv ?_
  rw [← h2, real_inner_comm, sub_sub]
  simp

variable {B₀ P : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  (hP : ∀ v : SmoothSection F, P v = ⟪φ, v⟫ • (φ : Completion (SmoothSection F))) {f : ℝ → ℝ}
  {B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  (hB : ∀ t, B t = B₀ + f t • P)

omit h hs hcl [MeasurableSpace N] [BorelSpace N] in
include hP hB in
/-- The coefficient is bounded. -/
private theorem abs_le_of_forall_eq (hφ : ‖φ‖ = 1) (t : ℝ) : |f t| ≤ ‖B‖ + ‖B₀‖ := by
  have hφ' : ‖(φ : Completion (SmoothSection F))‖ = 1 := (Completion.norm_coe φ).trans hφ
  have h1 : f t • (φ : Completion (SmoothSection F)) = B t φ - B₀ φ := by
    rw [hB, add_apply, add_sub_cancel_left, smul_apply, hP, real_inner_self_eq_norm_sq, hφ, one_pow,
      one_smul]
  have h2 := (B t).le_of_opNorm_le (B.norm_coe_le_norm t) (φ : Completion (SmoothSection F))
  have h3 := B₀.le_opNorm (φ : Completion (SmoothSection F))
  rw [hφ', mul_one] at h2 h3
  have h4 := (congrArg norm h1).trans_le ((norm_sub_le _ _).trans (add_le_add h2 h3))
  rwa [norm_smul, hφ', mul_one] at h4

omit hs hcl in
include hP hB in
/-- The equation with another coefficient. -/
private theorem coeFn_evolution (J : F.cylinder.jets) : F.sliceEquiv (F.evolution β B J) =ᵐ[volume]
    fun t => F.sliceEquiv (F.evolution β (.const ℝ B₀) J) t +
      (f t * ⟪(φ : Completion (SmoothSection F)), F.slicePath J t⟫) •
        (φ : Completion (SmoothSection F)) := by
  have h1 : F.evolution β B J = F.evolution β (.const ℝ B₀) J +
      F.sliceTerm (B - .const ℝ B₀) (F.cylinder.jetValue J) := by
    rw [← MetricBundle.evolution_add, add_sub_cancel]
  have h2 (x : Completion (SmoothSection F)) :
      P x = ⟪(φ : Completion (SmoothSection F)), x⟫ • (φ : Completion (SmoothSection F)) :=
    Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun v => by
      rw [hP, Completion.inner_coe]
  rw [h1, map_add]
  filter_upwards [Lp.coeFn_add (F.sliceEquiv (F.evolution β (.const ℝ B₀) J))
    (F.sliceEquiv (F.sliceTerm (B - .const ℝ B₀) (F.cylinder.jetValue J))),
    F.coeFn_sliceEquiv_sliceTerm (B - .const ℝ B₀) (F.cylinder.jetValue J),
    MetricBundle.coeFn_sliceEquiv_jetValue J] with t h3 h4 h5
  rw [h3, Pi.add_apply, h4, h5, BoundedContinuousFunction.sub_apply, hB,
    BoundedContinuousFunction.const_apply, add_sub_cancel_left, smul_apply, h2, smul_smul]


variable (h0 : (F.evolution β (.const ℝ B₀)).IsInvertible) {l : ℝ} (hl : l < 0) (hφ : ‖φ‖ = 1)
  (hB₀ : ∀ v : SmoothSection F, ⟪(φ : Completion (SmoothSection F)),
    h.operator v + B₀ v⟫ = l * ⟪φ, v⟫)

include h0 hl hφ hB₀

/-- **Solutions with a given scalar part.** -/
private theorem exists_slicePath_eq {u w : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (w t - l * u t) t)
    (hw : Continuous w) {C C' r : ℝ} (hr : 0 < r) (hu' : ∀ t, |u t| ≤ C * Real.exp (-r * |t|))
    (hw' : ∀ t, |w t| ≤ C' * Real.exp (-r * |t|)) : ∃ J : F.cylinder.jets,
      (F.sliceEquiv (F.evolution β (.const ℝ B₀) J) =ᵐ[volume]
        fun t => w t • (φ : Completion (SmoothSection F))) ∧
      ∀ t, ⟪(φ : Completion (SmoothSection F)), F.slicePath J t⟫ = u t := by
  have hφ' : ‖(φ : Completion (SmoothSection F))‖ = 1 := (Completion.norm_coe φ).trans hφ
  have hg : Continuous fun t => w t • (φ : Completion (SmoothSection F)) :=
    hw.smul continuous_const
  have hg' := memLp_of_norm_le_exp hg hr fun t => by
    rw [norm_smul, hφ', mul_one]
    exact hw' t
  obtain ⟨J, hJ⟩ := h0.surjective (F.sliceEquiv.symm hg'.toLp)
  have h1 : F.sliceEquiv (F.evolution β (.const ℝ B₀) J) =ᵐ[volume]
      fun t => w t • (φ : Completion (SmoothSection F)) := by
    rw [hJ, F.sliceEquiv.apply_symm_apply]
    exact hg'.coeFn_toLp
  refine ⟨J, h1, fun t => sub_eq_zero.1 (eq_zero_of_hasDerivAt hl.ne (v := fun t =>
    ⟪(φ : Completion (SmoothSection F)), F.slicePath J t⟫ - u t) (fun t => ?_)
      (M := ‖F.slicePath J‖ + |C|) (fun t => ?_) t)⟩
  · refine ((hasDerivAt_inner_slicePath h hs hcl (B := .const ℝ B₀) (l := fun _ => l)
      (fun _ => hB₀) hg h1 t).sub (hu t)).congr_deriv ?_
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hφ']
    ring
  · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hφ', one_mul]
      exact (F.slicePath J).norm_coe_le_norm t
    · refine (hu' t).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.2 ?_)))
      nlinarith [abs_nonneg t]

set_option maxHeartbeats 400000 in
include hP hB in
/-- **An equation whose scalar part becomes positive** is invertible with one further condition. -/
theorem isInvertible_withForms_of_scalarPart (hf : Continuous f) (hf₀ : ∀ᶠ t in atBot, f t = 0)
    {r : ℝ} (hr : 0 < r) (hf₁ : ∀ᶠ t in atTop, r ≤ l + f t)
    (hR : IsClosed (range (F.evolution β B)))
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχ0 : ∀ t, 0 ≤ χ t) (hχ1 : χ ≠ 0)
    {ψ : Lp V 2 T.cylinder.volume}
    (hψ : F.sliceEquiv ψ =ᵐ[volume] fun t => χ t • (φ : Completion (SmoothSection F)))
    {ℓ : F.cylinder.jets →L[ℝ] Fin 1 → ℝ} (hℓ : ∀ J i, ℓ J i = ⟪ψ, F.cylinder.jetValue J⟫) :
    (withForms (F.evolution β B) ℓ).IsInvertible := by
  have hM := abs_le_of_forall_eq hP hB hφ
  set M := ‖B‖ + ‖B₀‖
  obtain ⟨r', hr', hr₁, hr₂⟩ : ∃ r' > 0, r' ≤ r ∧ r' ≤ -l :=
    ⟨min r (-l), lt_min hr (neg_pos.2 hl), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨u, C, hu⟩ := exists_positive (a := fun t => l + f t) (continuous_const.add hf) hr'
    (hf₀.mono fun t ht => by rw [ht]; linarith) (hf₁.mono fun t ht => hr₁.trans ht)
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).2.1.continuousAt
  have hℓ' (J : F.cylinder.jets) (i : Fin 1) :
      ℓ J i = ∫ t, χ t * ⟪(φ : Completion (SmoothSection F)), F.slicePath J t⟫ := by
    rw [hℓ, ← F.sliceEquiv.inner_map_map, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ, MetricBundle.coeFn_sliceEquiv_jetValue J] with t h1 h2
    rw [h1, h2, real_inner_smul_left]
  have hpos : 0 < ∫ t, χ t * u t := by
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hχ1
    exact (hχ.mul huc).integral_pos_of_hasCompactSupport_nonneg_nonzero hχc.mul_right
      (fun t => mul_nonneg (hχ0 t) (hu t).1.le) (x := s) (mul_ne_zero hs (hu s).1.ne')
  have hw {v : ℝ → ℝ} {D : ℝ} (hv : ∀ t, |v t| ≤ D * Real.exp (-r' * |t|)) (t : ℝ) :
      |f t * v t| ≤ M * D * Real.exp (-r' * |t|) := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (hM t) (hv t) (abs_nonneg _) ((abs_nonneg _).trans (hM t))
  have hu' (t : ℝ) : |u t| ≤ C * Real.exp (-r' * |t|) := (abs_of_pos (hu t).1).trans_le (hu t).2.2
  -- the kernel
  obtain ⟨J₀, h1, h2⟩ := exists_slicePath_eq h hs hcl h0 hl hφ hB₀ (u := u)
    (w := fun t => -(f t * u t)) (fun t => (hu t).2.1.congr_deriv (by ring)) (hf.mul huc).neg hr'
    hu' fun t => (abs_neg _).trans_le (hw hu' t)
  have h3 : F.evolution β B J₀ = 0 := F.sliceEquiv.injective <| Lp.ext <| by
    rw [map_zero]
    filter_upwards [coeFn_evolution hP hB J₀, h1,
      Lp.coeFn_zero (Completion (SmoothSection F)) 2 volume] with t h3 h4 h5
    rw [h3, h4, h2, h5, ← add_smul, neg_add_cancel, zero_smul]
    rfl
  -- the range
  have h4 (J : F.cylinder.jets) :
      F.evolution β (.const ℝ B₀) J ∈ range (F.evolution β B) := by
    refine MetricBundle.jets_induction (P := fun J =>
      F.evolution β (.const ℝ B₀) J ∈ range (F.evolution β B))
        (hR.preimage (F.evolution β (.const ℝ B₀)).continuous) (fun J w hw' hJ => ?_) J
    set m : ℝ → ℝ := fun t => f t * ⟪(φ : Completion (SmoothSection F)), F.slicePath J t⟫
    have hm : Continuous m := hf.mul (continuous_const.inner (F.slicePath J).continuous)
    have hmc : HasCompactSupport m := (hJ.isSmooth.hasCompactSupport_path hw').mono fun t ht h3 =>
      ht (by simp [m, hJ.slicePath_apply, show hJ.isSmooth.path t = 0 from h3])
    obtain ⟨v, C₁, hv⟩ := exists_solution hu hm.neg hmc.neg
    obtain ⟨C₂, hm'⟩ := exists_abs_le_exp hm hmc r'
    have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).1.continuousAt
    obtain ⟨J', h4, h5⟩ := exists_slicePath_eq h hs hcl h0 hl hφ hB₀ (u := v)
      (w := fun t => -m t - f t * v t) (fun t => (hv t).1.congr_deriv (by rw [Pi.neg_apply]; ring))
      (hm.neg.sub (hf.mul hvc)) hr' (fun t => (hv t).2) (C' := C₂ + M * C₁) fun t => by
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, add_mul]
        exact add_le_add (hm' t) (hw (fun t => (hv t).2) t)
    refine ⟨J + J', F.sliceEquiv.injective (Lp.ext ?_)⟩
    rw [map_add, map_add]
    filter_upwards [coeFn_evolution hP hB J, coeFn_evolution hP hB J', h4,
      Lp.coeFn_add (F.sliceEquiv (F.evolution β B J)) (F.sliceEquiv (F.evolution β B J'))]
      with t h6 h7 h8 h9
    rw [h9, Pi.add_apply, h6, h7, h8, h5, ← add_smul, add_assoc, ← add_smul, sub_add_cancel]
    simp [m]
  have h5 (g : Lp V 2 T.cylinder.volume) : ∃ J, F.evolution β B J = g := by
    obtain ⟨J, rfl⟩ := h0.surjective g
    exact h4 J
  -- both together
  have h6 (J : F.cylinder.jets) (hJ : F.evolution β B J = 0) (hJ' : ℓ J = 0) : J = 0 := by
    have h7 := eq_mul_of_hasDerivAt (fun t => ⟨(hu t).1, (hu t).2.1⟩) fun t =>
      (hasDerivAt_inner_slicePath h hs hcl (φ := φ) (l := fun t => l + f t) (fun t v => by
        rw [hB, add_apply, ← add_assoc, inner_add_right, hB₀, smul_apply, hP, smul_smul,
          real_inner_smul_right, real_inner_self_eq_norm_sq, Completion.norm_coe, hφ]
        ring) continuous_const (g := fun _ => 0) (by
          rw [hJ, map_zero]
          exact Lp.coeFn_zero _ _ _) t).congr_deriv (by rw [inner_zero_right, zero_sub])
    set a := ⟪(φ : Completion (SmoothSection F)), F.slicePath J 0⟫ / u 0
    have h8 : a * ∫ t, χ t * u t = 0 := by
      refine Eq.trans ?_ ((hℓ' J 0).symm.trans (congrFun hJ' 0))
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun t => by simp only [h7]; ring)
    refine h0.injective ((F.sliceEquiv.injective (Lp.ext ?_)).trans (map_zero _).symm)
    filter_upwards [coeFn_evolution hP hB J,
      Lp.coeFn_zero (Completion (SmoothSection F)) 2 volume] with t h9 h10
    rw [hJ, map_zero, h10, h7, (mul_eq_zero.1 h8).resolve_right hpos.ne'] at h9
    rw [map_zero, h10]
    simpa using h9.symm
  exact isInvertible_withForms_of_surjective h6 h5 h3
    (by simpa only [hℓ', h2] using hpos.ne')

end FurtherProofs.InstantonKnot
