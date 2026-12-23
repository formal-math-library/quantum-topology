/-
The model system on the half-space is invertible on weighted Sobolev classes.
-/
import Canon.Lemmas.FurtherTheorems.NahmPole.ModelEstimate
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The model system is invertible

On the closure of the test functions in the weighted norm of first order the model system is
bounded below by the a priori inequality, so its range is closed, and it is dense because the
images of the test functions have no annihilator.  A solution of the homogeneous system annihilates
the images under the formal adjoint, which is of the same form, so it is zero.

## Main definitions

* `FurtherTheorems.NahmPole.IsModelJet μ t bas lam z`: a class with its first weak derivatives.
* `FurtherTheorems.NahmPole.modelMap μ t A a`: the system on such families.

## Main results

* `FurtherTheorems.NahmPole.exists_model_solution`: the system has a solution for every right side.
* `FurtherTheorems.NahmPole.eq_zero_of_model`: the solution is unique.
-/

open MeasureTheory Set Filter Topology NahmPole TestFunction
open scoped RealInnerProductSpace ContDiff Distributions LineDeriv

noncomputable section

namespace FurtherTheorems.NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*}

/-- The half-space `t > 0`. -/
def halfSpace (t : E →L[ℝ] ℝ) : TopologicalSpace.Opens E :=
  ⟨{x | 0 < t x}, isOpen_lt continuous_const t.continuous⟩

/-- The square integrable classes on the half-space. -/
abbrev HalfLp (μ : Measure E) (t : E →L[ℝ] ℝ) (F : Type*) [NormedAddCommGroup F] : Type _ :=
  Lp F 2 (μ.restrict {x | 0 < t x})

variable (μ : Measure E) (t : E →L[ℝ] ℝ)

section Class

variable [IsFiniteMeasureOnCompacts μ]

/-- A power of the normal coordinate times a test function is square integrable. -/
theorem memLp_weight_smul (p : ℝ) (ψ : 𝓓(halfSpace t, F)) :
    MemLp (fun x => t x ^ p • ψ x) 2 (μ.restrict {x | 0 < t x}) :=
  ((contDiff_weight_smul (n := ⊤) ψ.contDiff (fun _ hx => ψ.tsupport_subset hx)
    p).continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport.smul_left).restrict _

/-- The class of `t ^ p ψ`. -/
def weightClass (p : ℝ) : 𝓓(halfSpace t, F) →ₗ[ℝ] HalfLp μ t F where
  toFun ψ := (memLp_weight_smul μ t p ψ).toLp _
  map_add' ψ ψ' := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by simp)
  map_smul' r ψ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun x => by simp [smul_comm r])

theorem coeFn_weightClass (p : ℝ) (ψ : 𝓓(halfSpace t, F)) :
    weightClass μ t p ψ =ᵐ[μ.restrict {x | 0 < t x}] fun x => t x ^ p • ψ x :=
  (memLp_weight_smul μ t p ψ).coeFn_toLp

/-- The class of a test function with its first derivatives in the weights of the first order. -/
def testJet (bas : Option ι → E) (lam : ℝ) :
    𝓓(halfSpace t, F) →ₗ[ℝ] (Option (Option ι) → HalfLp μ t F) :=
  LinearMap.pi fun o => o.elim (weightClass μ t (-lam - 1 / 2)) fun o =>
    weightClass μ t (1 / 2 - lam) ∘ₗ (lineDerivCLM ℝ (bas o)).toLinearMap

end Class

/-- The model system on classes. -/
def modelMap [Fintype ι] (A : F →L[ℝ] F) (a : ι → F →L[ℝ] F) :
    (Option (Option ι) → HalfLp μ t F) →L[ℝ] HalfLp μ t F :=
  let π : ∀ _ : Option (Option ι), (Option (Option ι) → HalfLp μ t F) →L[ℝ] HalfLp μ t F :=
    ContinuousLinearMap.proj
  π (some none) + (A.compLpL 2 _).comp (π none) + ∑ i, ((a i).compLpL 2 _).comp (π (some (some i)))

omit [BorelSpace E] in
theorem modelMap_apply [Fintype ι] (A : F →L[ℝ] F) (a : ι → F →L[ℝ] F)
    (z : Option (Option ι) → HalfLp μ t F) :
    modelMap μ t A a z = z (some none) + A.compLpL 2 _ (z none) +
      ∑ i, (a i).compLpL 2 _ (z (some (some i))) := by
  simp [modelMap]

omit [BorelSpace E] in
/-- Its values. -/
theorem coeFn_modelMap [Fintype ι] (A : F →L[ℝ] F) (a : ι → F →L[ℝ] F)
    (z : Option (Option ι) → HalfLp μ t F) :
    modelMap μ t A a z =ᵐ[μ.restrict {x | 0 < t x}] fun x =>
      z (some none) x + A (z none x) + ∑ i, a i (z (some (some i)) x) := by
  rw [modelMap_apply]
  filter_upwards [Lp.coeFn_add (z (some none) + A.compLpL 2 _ (z none))
      (∑ i, (a i).compLpL 2 _ (z (some (some i)))), Lp.coeFn_add (z (some none))
      (A.compLpL 2 _ (z none)), A.coeFn_compLpL (z none),
    Lp.coeFn_finsetSum Finset.univ fun i => (a i).compLpL 2 _ (z (some (some i))),
    eventually_all.2 fun i => (a i).coeFn_compLpL (z (some (some i)))] with x h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, Finset.sum_apply]
  simp only [h5]

/-- The components of a family are a function and its first derivatives in the weak sense, in
the weights of the first order. -/
def IsModelJet (bas : Option ι → E) (lam : ℝ) (z : Option (Option ι) → HalfLp μ t F) : Prop :=
  ∀ o, ∀ ψ : 𝓓(halfSpace t, F),
    ∫ x in {x | 0 < t x}, ⟪fderiv ℝ ψ x (bas o), t x ^ (lam + 1 / 2) • z none x⟫ ∂μ =
      -∫ x in {x | 0 < t x}, ⟪ψ x, t x ^ (lam - 1 / 2) • z (some o) x⟫ ∂μ

variable {μ t} {bas : Option ι → E} {A : F →L[ℝ] F} {a : ι → F →L[ℝ] F} {lam : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of a test function along a vector. -/
theorem lineDeriv_test (ψ : 𝓓(halfSpace t, F)) (w x : E) :
    (lineDerivCLM ℝ w ψ : 𝓓(halfSpace t, F)) x = fderiv ℝ ψ x w := by
  rw [lineDerivCLM_eq_fderivCLM, fderivCLM_apply_of_le _ (by simp)]

/-- The values of the model system on the classes of a test function. -/
theorem modelMap_testJet [IsFiniteMeasureOnCompacts μ] [Fintype ι] (ψ : 𝓓(halfSpace t, F)) :
    modelMap μ t A a (testJet μ t bas lam ψ) =ᵐ[μ.restrict {x | 0 < t x}] fun x =>
      t x ^ (1 / 2 - lam) •
        poleSystem t (bas none) (fun i => bas (some i)) A (fun i _ => a i) ψ x := by
  have hS : MeasurableSet {x | 0 < t x} := (isOpen_lt continuous_const t.continuous).measurableSet
  filter_upwards [coeFn_modelMap μ t A a (testJet μ t bas lam ψ),
    coeFn_weightClass μ t (-lam - 1 / 2) ψ, eventually_all.2 fun o =>
      coeFn_weightClass μ t (1 / 2 - lam) (lineDerivCLM ℝ (bas o) ψ : 𝓓(halfSpace t, F)),
    ae_restrict_mem hS] with x h1 h2 h3 hx
  rw [h1]
  have hx : 0 < t x := hx
  have e : t x ^ (-lam - 1 / 2) = t x ^ (1 / 2 - lam) * (t x)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx]
    ring_nf
  simp only [lineDeriv_test] at h3
  simp only [testJet, LinearMap.pi_apply, Option.elim_none, Option.elim_some, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, h2, h3, poleSystem, smul_add, Finset.smul_sum, map_smul, e,
    mul_smul]

omit [BorelSpace E] in
/-- The square of the norm of a class. -/
theorem norm_sq_eq_integral {f : HalfLp μ t F} {g : E → F} {p : ℝ}
    (hS : MeasurableSet {x | 0 < t x}) (hf : f =ᵐ[μ.restrict {x | 0 < t x}] fun x => t x ^ p • g x)
    (hg : ∀ x, ¬0 < t x → g x = 0) : ‖f‖ ^ 2 = ∫ x, t x ^ (2 * p) * ‖g x‖ ^ 2 ∂μ := by
  have h0 : ∀ x ∉ {x | 0 < t x}, t x ^ (2 * p) * ‖g x‖ ^ 2 = 0 := fun x hx => by simp [hg x hx]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  refine integral_congr_ae ?_
  filter_upwards [hf, ae_restrict_mem hS] with x h hx
  have hx : 0 < t x := hx
  rw [h, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le p), ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num [mul_comm p]

/-- The pairing of a class with a weighted test function. -/
theorem integral_inner_weight [IsFiniteMeasureOnCompacts μ] (p : ℝ) (ψ : 𝓓(halfSpace t, F))
    (f : HalfLp μ t F) :
    ∫ x in {x | 0 < t x}, ⟪ψ x, t x ^ p • f x⟫ ∂μ = ⟪weightClass μ t p ψ, f⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_weightClass μ t p ψ] with x hx
  rw [hx, real_inner_smul_left, real_inner_smul_right]

/-- Weak derivatives as a closed condition. -/
theorem isModelJet_iff [IsFiniteMeasureOnCompacts μ] {z : Option (Option ι) → HalfLp μ t F} :
    IsModelJet μ t bas lam z ↔ ∀ o, ∀ ψ : 𝓓(halfSpace t, F),
      ⟪weightClass μ t (lam + 1 / 2) (lineDerivCLM ℝ (bas o) ψ : 𝓓(halfSpace t, F)), z none⟫ =
        -⟪weightClass μ t (lam - 1 / 2) ψ, z (some o)⟫ := by
  simp only [IsModelJet, ← integral_inner_weight, lineDeriv_test]

theorem IsModelJet.sub [IsFiniteMeasureOnCompacts μ] {z z' : Option (Option ι) → HalfLp μ t F}
    (hz : IsModelJet μ t bas lam z) (hz' : IsModelJet μ t bas lam z') :
    IsModelJet μ t bas lam (z - z') := by
  rw [isModelJet_iff] at hz hz' ⊢
  intro o ψ
  simp only [Pi.sub_apply, inner_sub_right, hz, hz']
  ring

variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

/-- The classes of a test function and its derivatives satisfy the condition. -/
theorem isModelJet_testJet (ψ : 𝓓(halfSpace t, F)) :
    IsModelJet μ t bas lam (testJet μ t bas lam ψ) := by
  intro o φ
  have hS : MeasurableSet {x | 0 < t x} := (isOpen_lt continuous_const t.continuous).measurableSet
  have key := DiracSystem.integral_inner_fderiv_eq (μ := μ) (u := φ) (w := ψ)
    (B := fun _ => ContinuousLinearMap.id ℝ F) (φ.contDiff.of_le (WithTop.coe_le_coe.2 le_top))
    (ψ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)) contDiff_const φ.hasCompactSupport (bas o)
  simp only [fderiv_const_apply, zero_apply, inner_zero_right, zero_add,
    ContinuousLinearMap.id_apply] at key
  have hφ0 : ∀ x ∉ {x | 0 < t x}, x ∉ tsupport φ := fun x hx hxs => hx (φ.tsupport_subset hxs)
  have h1 : ∀ x ∉ {x | 0 < t x}, ⟪fderiv ℝ φ x (bas o), ψ x⟫ = 0 := fun x hx => by
    simp [fderiv_of_notMem_tsupport ℝ (hφ0 x hx)]
  have h2 : ∀ x ∉ {x | 0 < t x}, ⟪φ x, fderiv ℝ ψ x (bas o)⟫ = 0 := fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport (hφ0 x hx)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h1,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h2] at key
  have hp : ∀ {x}, 0 < t x → ∀ {p q : ℝ}, p + q = 0 → ∀ y : F, t x ^ p • t x ^ q • y = y :=
    fun hx p q hpq y => by rw [smul_smul, ← Real.rpow_add hx, hpq, Real.rpow_zero, one_smul]
  convert key using 1
  · refine integral_congr_ae ?_
    filter_upwards [coeFn_weightClass μ t (-lam - 1 / 2) ψ, ae_restrict_mem hS] with x h hx
    rw [show testJet μ t bas lam ψ none = weightClass μ t (-lam - 1 / 2) ψ from rfl, h,
      hp hx (by ring)]
  · congr 1
    refine integral_congr_ae ?_
    filter_upwards [coeFn_weightClass μ t (1 / 2 - lam)
      (lineDerivCLM ℝ (bas o) ψ : 𝓓(halfSpace t, F)), ae_restrict_mem hS] with x h hx
    rw [show testJet μ t bas lam ψ (some o) = weightClass μ t (1 / 2 - lam)
      (lineDerivCLM ℝ (bas o) ψ : 𝓓(halfSpace t, F)) from rfl, h, hp hx (by ring), lineDeriv_test]

variable [Fintype ι] {G : ι → ι → ℝ} {m : ℝ}

/-- The model system bounds the test functions in the weighted norm of first order. -/
theorem exists_norm_testJet_le
    (h : PoleData t (bas none) (fun i => bas (some i)) A (fun i _ => a i) (fun i j _ => G i j) m)
    {c : ℝ} (hc : 0 < c)
    (hpos : ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j * ⟪p i, p j⟫) (hlam : |lam| < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : 𝓓(halfSpace t, F)) (o : Option (Option ι)),
      ‖testJet μ t bas lam ψ o‖ ≤ C * ‖modelMap μ t A a (testJet μ t bas lam ψ)‖ := by
  have hS : MeasurableSet {x | 0 < t x} := (isOpen_lt continuous_const t.continuous).measurableSet
  obtain ⟨C, hC, hest⟩ := exists_model_estimate (μ := μ) h hc hpos hlam
  refine ⟨√C, Real.sqrt_nonneg C, fun ψ o => ?_⟩
  have hψ0 : ∀ x, ¬0 < t x → x ∉ tsupport ψ := fun x hx hxs => hx (ψ.tsupport_subset hxs)
  have key := hest ψ (ψ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)) ψ.hasCompactSupport
    ψ.tsupport_subset
  have e1 : ‖modelMap μ t A a (testJet μ t bas lam ψ)‖ ^ 2 = _ :=
    norm_sq_eq_integral hS (modelMap_testJet ψ) fun x hx => poleSystem_eq_zero (hψ0 x hx)
  have e2 : ‖testJet μ t bas lam ψ none‖ ^ 2 = _ :=
    norm_sq_eq_integral hS (coeFn_weightClass μ t (-lam - 1 / 2) ψ)
      fun x hx => image_eq_zero_of_notMem_tsupport (hψ0 x hx)
  have e3 : ∀ o, ‖testJet μ t bas lam ψ (some o)‖ ^ 2 =
      ∫ x, t x ^ (2 * (1 / 2 - lam)) * ‖fderiv ℝ ψ x (bas o)‖ ^ 2 ∂μ := fun o =>
    norm_sq_eq_integral hS ((coeFn_weightClass μ t (1 / 2 - lam)
        (lineDerivCLM ℝ (bas o) ψ : 𝓓(halfSpace t, F))).trans
        (ae_of_all _ fun x => by simp only [lineDeriv_test]))
      fun x hx => by simp [fderiv_of_notMem_tsupport ℝ (hψ0 x hx)]
  have hn : ∀ (p : ℝ) (g : E → F), (∀ x, ¬0 < t x → g x = 0) →
      0 ≤ ∫ x, t x ^ p * ‖g x‖ ^ 2 ∂μ := fun p g hg => integral_nonneg fun x => by
    by_cases hx : 0 < t x
    · positivity
    · simp [hg x hx]
  have n2 := hn (-2 * lam - 1) ψ fun x hx => image_eq_zero_of_notMem_tsupport (hψ0 x hx)
  have n3 := fun o => hn (-2 * lam + 1) (fun x => fderiv ℝ ψ x (bas o)) fun x hx => by
    simp [fderiv_of_notMem_tsupport ℝ (hψ0 x hx)]
  rw [show 2 * (1 / 2 - lam) = -2 * lam + 1 by ring] at e1
  rw [show 2 * (-lam - 1 / 2) = -2 * lam - 1 by ring] at e2
  simp only [show 2 * (1 / 2 - lam) = -2 * lam + 1 by ring] at e3
  rw [← e1] at key
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => n3 (some i)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hC]
  rcases o with _ | _ | i
  · rw [e2]
    linarith [n3 none]
  · rw [e3]
    linarith
  · rw [e3]
    linarith [n3 none, Finset.single_le_sum (fun i _ => n3 (some i)) (Finset.mem_univ i)]

variable [FiniteDimensional ℝ F]

/-- **The model system has a solution for every right side**, bounded by it in the weighted norm
of first order. -/
theorem exists_model_solution {b : Module.Basis (Option ι) ℝ E}
    (h : PoleData t (b none) (fun i => b (some i)) A (fun i _ => a i) (fun i j _ => G i j) m)
    {c : ℝ} (hc : 0 < c)
    (hpos : ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j * ⟪p i, p j⟫) (hlam : |lam| < m) :
    ∃ C : ℝ, ∀ f : HalfLp μ t F, ∃ z : Option (Option ι) → HalfLp μ t F,
      IsModelJet μ t b lam z ∧ modelMap μ t A a z = f ∧ ∀ o, ‖z o‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hest⟩ := exists_norm_testJet_le (μ := μ) (bas := b) h hc hpos hlam
  set D := (LinearMap.range (testJet (F := F) μ t b lam)).topologicalClosure
  set T := modelMap μ t A a
  have hD : ∀ P : (Option (Option ι) → HalfLp μ t F) → Prop, IsClosed {z | P z} →
      (∀ ψ, P (testJet μ t b lam ψ)) → ∀ z ∈ D, P z := fun P hP h0 z hz =>
    closure_minimal (by rintro _ ⟨ψ, rfl⟩; exact h0 ψ) hP hz
  have hbound : ∀ z ∈ D, ∀ o, ‖z o‖ ≤ C * ‖T z‖ := hD _
    (by
      simp only [ofPred_forall]
      exact isClosed_iInter fun o => isClosed_le (continuous_apply o).norm
        (continuous_const.mul T.continuous.norm)) hest
  have hjet : ∀ z ∈ D, IsModelJet μ t b lam z := hD _
    (by
      simp only [isModelJet_iff, ofPred_forall]
      exact isClosed_iInter fun o => isClosed_iInter fun ψ => isClosed_eq
        (continuous_const.inner (continuous_apply none))
        (continuous_const.inner (continuous_apply (some o))).neg) isModelJet_testJet
  have : CompleteSpace D := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set TD := T.comp D.subtypeL
  have hanti : AntilipschitzWith C.toNNReal TD := TD.antilipschitz_of_bound fun z => by
    rw [Real.coe_toNNReal C hC]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 (hbound z z.2)
  have hclosed : IsClosed (LinearMap.range TD.toLinearMap : Set (HalfLp μ t F)) := by
    have := hanti.isClosed_range TD.uniformContinuous
    exact this
  have : CompleteSpace (LinearMap.range TD.toLinearMap) := hclosed.completeSpace_coe
  have htop : LinearMap.range TD.toLinearMap = ⊤ := by
    refine Submodule.orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2 fun k hk => ?_)
    refine (Lp.eq_zero_iff_ae_eq_zero).2 (ae_eq_zero_of_annihilates h b rfl (fun _ => rfl) hc hpos
      hlam (Lp.memLp k) fun ψ hψ hψs hψS => ?_)
    have hψ0 : ∀ x ∉ {x | 0 < t x}, x ∉ tsupport ψ := fun x hx hxs => hx (hψS hxs)
    let φ : 𝓓(halfSpace t, F) := ⟨ψ, hψ, hψs, hψS⟩
    have hφ : testJet μ t b lam φ ∈ D := Submodule.le_topologicalClosure _ ⟨φ, rfl⟩
    have h0 : ⟪T (testJet μ t b lam φ), k⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).1 hk _ ⟨⟨_, hφ⟩, rfl⟩
    rw [L2.inner_def] at h0
    refine Eq.trans ?_ h0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [poleSystem_eq_zero (hψ0 x hx), inner_zero_left]]
    refine integral_congr_ae ?_
    filter_upwards [modelMap_testJet (μ := μ) (A := A) (a := a) (bas := b) (lam := lam) φ] with x hx
    rw [hx, real_inner_smul_left, real_inner_smul_right]
    rfl
  refine ⟨C, fun f => ?_⟩
  obtain ⟨z, hz⟩ := LinearMap.range_eq_top.1 htop f
  exact ⟨z, hjet z z.2, hz, fun o => hz ▸ hbound z z.2 o⟩

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Fintype ι]
  [FiniteDimensional ℝ F] in
/-- Multiples of transposed operators on classes. -/
theorem inner_compLpL {B B' : F →L[ℝ] F} {r : ℝ} (h : ∀ p q, ⟪B p, q⟫ = r * ⟪p, B' q⟫)
    (f g : HalfLp μ t F) : ⟪B.compLpL 2 _ f, g⟫ = r * ⟪f, B'.compLpL 2 _ g⟫ := by
  rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [B.coeFn_compLpL f, B'.coeFn_compLpL g] with x h1 h2
  rw [h1, h2, h]

omit [FiniteDimensional ℝ E] [Fintype ι] [FiniteDimensional ℝ F] in
/-- An operator on the values of a weighted test function. -/
theorem compLpL_weightClass (B : F →L[ℝ] F) (p : ℝ) (φ : 𝓓(halfSpace t, F)) :
    B.compLpL 2 _ (weightClass μ t p φ) = weightClass μ t p (postcompCLM B φ) := by
  refine Lp.ext ?_
  filter_upwards [B.coeFn_compLpL (weightClass μ t p φ), coeFn_weightClass μ t p φ,
    coeFn_weightClass μ t p (postcompCLM B φ)] with x h1 h2 h3
  rw [h1, h2, h3, map_smul]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The formal adjoint of the model system. -/
theorem inner_modelMap_testJet {b : Option ι → E} (hA : ∀ p q, ⟪A p, q⟫ = ⟪p, A q⟫)
    (ha : ∀ i p q, ⟪a i p, q⟫ = -⟪p, a i q⟫) {z : Option (Option ι) → HalfLp μ t F}
    (hz : IsModelJet μ t b lam z) (φ : 𝓓(halfSpace t, F)) :
    ⟪modelMap μ t (-A) (fun i => -a i) (testJet μ t b (-lam) φ), z none⟫ =
      -⟪weightClass μ t (lam - 1 / 2) φ, modelMap μ t A a z⟫ := by
  rw [isModelJet_iff] at hz
  have h1 : testJet μ t b (-lam) φ none = weightClass μ t (lam - 1 / 2) φ := by
    show weightClass μ t (- -lam - 1 / 2) φ = _
    rw [neg_neg]
  have h2 : ∀ o, testJet μ t b (-lam) φ (some o) =
      weightClass μ t (lam + 1 / 2) (lineDerivCLM ℝ (b o) φ : 𝓓(halfSpace t, F)) := fun o => by
    show weightClass μ t (1 / 2 - -lam) _ = _
    rw [sub_neg_eq_add, add_comm]
    rfl
  rw [modelMap_apply, modelMap_apply]
  simp only [inner_add_left, inner_add_right, sum_inner, inner_sum, h1, h2, hz]
  have h3 : ∀ i, ⟪(-a i).compLpL 2 _ (weightClass μ t (lam + 1 / 2)
      (lineDerivCLM ℝ (b (some i)) φ : 𝓓(halfSpace t, F))), z none⟫ =
      -⟪weightClass μ t (lam - 1 / 2) φ, (a i).compLpL 2 _ (z (some (some i)))⟫ := fun i => by
    have h4 : postcompCLM (-a i) (lineDerivCLM ℝ (b (some i)) φ : 𝓓(halfSpace t, F)) =
        lineDerivCLM ℝ (b (some i)) (postcompCLM (-a i) φ) := by
      ext x
      have hd := (-a i).hasFDerivAt.comp x
        (φ.contDiff.differentiable (by simp) x).hasFDerivAt
      rw [lineDeriv_test, postcompCLM_apply, postcompCLM_apply, hd.fderiv, Function.comp_apply,
        lineDeriv_test]
      rfl
    rw [compLpL_weightClass, h4, hz, ← compLpL_weightClass,
      inner_compLpL (B' := a i) (r := 1) fun p q => by simp [ha], one_mul]
  simp only [h3, inner_compLpL (B := -A) (B' := A) (r := -1) fun p q => by simp [hA],
    Finset.sum_neg_distrib]
  ring

/-- **The solution of the model system is unique.** -/
theorem eq_zero_of_model {b : Module.Basis (Option ι) ℝ E}
    (h : PoleData t (b none) (fun i => b (some i)) A (fun i _ => a i) (fun i j _ => G i j) m)
    {c : ℝ} (hc : 0 < c)
    (hpos : ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j * ⟪p i, p j⟫) (hlam : |lam| < m)
    {z : Option (Option ι) → HalfLp μ t F} (hz : IsModelJet μ t b lam z)
    (h0 : modelMap μ t A a z = 0) : z = 0 := by
  have hSo : IsOpen {x | 0 < t x} := isOpen_lt continuous_const t.continuous
  have hz0 : z none = 0 := by
    refine (Lp.eq_zero_iff_ae_eq_zero).2 (ae_eq_zero_of_annihilates h.neg b rfl (fun _ => rfl) hc
      hpos (lam := -lam) (by rwa [abs_neg]) (Lp.memLp _) fun ψ hψ hψs hψS => ?_)
    have hψ0 : ∀ x ∉ {x | 0 < t x}, x ∉ tsupport ψ := fun x hx hxs => hx (hψS hxs)
    let φ : 𝓓(halfSpace t, F) := ⟨ψ, hψ, hψs, hψS⟩
    have key := inner_modelMap_testJet h.symm (fun i => h.skew i 0) hz φ
    rw [h0, inner_zero_right, neg_zero, L2.inner_def] at key
    refine Eq.trans ?_ key
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [poleSystem_eq_zero (hψ0 x hx), inner_zero_left]]
    refine integral_congr_ae ?_
    filter_upwards [modelMap_testJet (μ := μ) (A := -A) (a := fun i => -a i) (bas := b)
      (lam := -lam) φ] with x hx
    rw [hx, real_inner_smul_left, real_inner_smul_right]
    rfl
  funext o
  rcases o with _ | o
  · exact hz0
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ((ae_restrict_iff' hSo.measurableSet).2 ?_)
  have hloc : LocallyIntegrableOn (fun x => t x ^ (lam - 1 / 2) • z (some o) x) {x | 0 < t x} μ :=
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp (z (some o))).locallyIntegrable one_le_two)).continuousOn_smul
      hSo.isLocallyClosed (t.continuous.continuousOn.rpow_const fun x hx => Or.inl (ne_of_gt hx))
  have hzero : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ {x | 0 < t x} →
      ∫ x, g x • t x ^ (lam - 1 / 2) • z (some o) x ∂μ = 0 := by
    intro g hg hgs hgS
    by_cases hi : Integrable (fun x => g x • t x ^ (lam - 1 / 2) • z (some o) x) μ
    · refine inner_self_eq_zero (𝕜 := ℝ) |>.1 ?_
      set w := ∫ x, g x • t x ^ (lam - 1 / 2) • z (some o) x ∂μ
      let φ : 𝓓(halfSpace t, F) := ⟨fun x => g x • w, hg.smul contDiff_const, hgs.smul_right,
        (tsupport_smul_subset_left g _).trans hgS⟩
      have hg0 : ∀ x ∉ {x | 0 < t x}, g x = 0 := fun x hx =>
        image_eq_zero_of_notMem_tsupport fun hxs => hx (hgS hxs)
      have key := (isModelJet_iff.1 hz) o φ
      rw [hz0, inner_zero_right, zero_eq_neg, ← integral_inner_weight] at key
      rw [← integral_inner hi]
      refine Eq.trans ?_ key
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hg0 x hx, zero_smul, inner_zero_right]]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show ⟪w, g x • _⟫ = ⟪g x • w, _⟫
      rw [real_inner_smul_left, real_inner_smul_right]
    · exact integral_undef hi
  filter_upwards [hSo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc hzero] with x hx hxS
  exact (smul_eq_zero.1 (hx hxS)).resolve_left (Real.rpow_pos_of_pos hxS _).ne'

end FurtherTheorems.NahmPole
