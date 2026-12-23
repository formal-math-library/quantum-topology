/-
The Cauchy-Riemann operator of a sphere, in a frame over the plane.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Cauchy
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Representatives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The operator of a sphere

In a complex frame over the plane the operator of a sphere is `∂ξ/∂x + i ∂ξ/∂y`, on the sections
that vanish at infinity.  There the first coordinate is measured by a function `P`, for a sphere
with first Chern number `n ≥ 0` by a polynomial of degree `n` with simple roots.  Then the operator
is onto, and a section is determined by its image and the values of its first coordinate at the
roots: these are a complex framing.

## Main definitions

* `HeegaardFloer.SphereSplicing.sphereSections`, `HeegaardFloer.SphereSplicing.sphereTargets`,
  `HeegaardFloer.SphereSplicing.sphereForms`, `HeegaardFloer.SphereSplicing.sphereOperator`: the
  operator of the sphere.
* `HeegaardFloer.SphereSplicing.valueBorder`: the values of the first coordinate at the roots.

## Main results

* `HeegaardFloer.SphereSplicing.exists_sphereSolution`,
  `HeegaardFloer.SphereSplicing.eq_zero_of_sphereOperator_eq_zero`: existence and uniqueness.
* `HeegaardFloer.SphereSplicing.isBigO_of_mem_sphereSections`: the behaviour at infinity.
* `HeegaardFloer.SphereSplicing.isComplexFraming_valueBorder`
-/

open Complex Set Filter Topology Asymptotics MeasureTheory FurtherTheory.Faithful
open FloerAnalysis.Orientation LowDimensionalTopology.TwistedHodge SingularInstanton
open scoped ContDiff Real

noncomputable section

namespace HeegaardFloer.SphereSplicing

/-- The sections over the sphere that vanish at infinity, in the frame over the plane: the frame
at infinity is the standard one with first vector multiplied by `P`. -/
def sphereSections (d : ℕ) [NeZero d] (P : ℂ → ℂ) : Set (ℂ → Fin d → ℂ) :=
  {ξ | ContDiff ℝ ∞ ξ ∧ Tendsto (fun z => firstScale d (P z)⁻¹ (ξ z)) (cocompact ℂ) (𝓝 0)}

/-- The right-hand sides over the sphere: they vanish near infinity. -/
def sphereTargets (d : ℕ) : Set (ℂ → Fin d → ℂ) :=
  {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}

/-- The linear forms that evaluate a section over the sphere at a point of the plane. -/
def sphereForms (d : ℕ) : Set ((ℂ → Fin d → ℂ) → ℝ) :=
  {q | ∃ (z : ℂ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ), q = fun ξ => ℓ (ξ z)}

/-- The operator `∂ξ/∂x + i ∂ξ/∂y` of the sphere. -/
def sphereOperator {d : ℕ} (ξ : ℂ → Fin d → ℂ) (z : ℂ) : Fin d → ℂ :=
  fderiv ℝ ξ z 1 + Complex.I • fderiv ℝ ξ z Complex.I

variable {n : ℕ} {a : Fin n → ℂ}

/-- An entire function that vanishes at the roots of a polynomial with simple roots
and is small at infinity compared with it is zero. -/
theorem eq_zero_of_tendsto_inv_mul (ha : Function.Injective a) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (h0 : ∀ k, f (a k) = 0)
    (hlim : Tendsto (fun z => (∏ k, (z - a k))⁻¹ * f z) (cocompact ℂ) (𝓝 0)) : f = 0 := by
  induction n generalizing f with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, inv_one, one_mul] at hlim
    exact hf.eq_const_of_tendsto_cocompact hlim
  | succ n ih =>
    set g : ℂ → ℂ := dslope f (a 0)
    have hfg : ∀ z, (z - a 0) * g z = f z := fun z => by
      have h := sub_smul_dslope f (a 0) z
      rw [h0, sub_zero] at h
      exact h
    have hg : Differentiable ℂ g := by
      rw [← differentiableOn_univ, differentiableOn_dslope univ_mem, differentiableOn_univ]
      exact hf
    have hne : ∀ᶠ z in cocompact ℂ, z ≠ a 0 := by
      filter_upwards [(isCompact_singleton (x := a 0)).compl_mem_cocompact] with z hz
      exact hz
    have key : g = 0 := by
      refine ih (ha.comp (Fin.succ_injective n)) hg (fun k => ?_) (hlim.congr' ?_)
      · have h1 : a k.succ - a 0 ≠ 0 := sub_ne_zero.2 (ha.ne (Fin.succ_ne_zero k))
        exact (mul_eq_zero.1 ((hfg _).trans (h0 _))).resolve_left h1
      · filter_upwards [hne] with z hz
        rw [Fin.prod_univ_succ, ← hfg z, mul_inv, mul_assoc, mul_left_comm _ (z - a 0),
          inv_mul_cancel_left₀ (sub_ne_zero.2 hz)]
        rfl
    funext z
    rw [← hfg z, key]
    simp

/-! ### Interpolation -/

/-- The polynomial of degree less than `n` with the value `y k` at `a k`. -/
def interpolation (a y : Fin n → ℂ) (z : ℂ) : ℂ :=
  ∑ k, y k * ∏ j ∈ Finset.univ.erase k, (z - a j) / (a k - a j)

theorem interpolation_apply (ha : Function.Injective a) (y : Fin n → ℂ) (i : Fin n) :
    interpolation a y (a i) = y i := by
  rw [interpolation, Finset.sum_eq_single i]
  · rw [Finset.prod_eq_one, mul_one]
    exact fun j hj => div_self (sub_ne_zero.2 (ha.ne (Finset.ne_of_mem_erase hj).symm))
  · intro k _ hk
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk.symm, Finset.mem_univ i⟩) (by simp), mul_zero]
  · simp

theorem differentiable_interpolation (a y : Fin n → ℂ) : Differentiable ℂ (interpolation a y) := by
  unfold interpolation
  fun_prop

/-- Far away the distance to a point is comparable to the distance to the origin. -/
theorem isBigO_inv_sub (c : ℂ) : (fun z : ℂ => (z - c)⁻¹) =O[cocompact ℂ] fun z => ‖z‖⁻¹ := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop (2 * ‖c‖)] with z hz
  have h0 : 0 < ‖z‖ := (mul_nonneg zero_le_two (norm_nonneg c)).trans_lt hz
  have h1 : ‖z‖ / 2 ≤ ‖z - c‖ := by linarith [norm_sub_norm_le z c]
  rw [norm_inv, norm_inv, norm_norm, ← div_eq_mul_inv, ← inv_div]
  exact inv_anti₀ (half_pos h0) h1

/-- The interpolation polynomial is small at infinity compared with the polynomial of the roots. -/
theorem isBigO_inv_mul_interpolation (a y : Fin n → ℂ) :
    (fun z => (∏ k, (z - a k))⁻¹ * interpolation a y z) =O[cocompact ℂ] fun z => ‖z‖⁻¹ := by
  have h1 : ∀ᶠ z in cocompact ℂ, (∏ k, (z - a k))⁻¹ * interpolation a y z =
      ∑ k, y k * (∏ j ∈ Finset.univ.erase k, (a k - a j))⁻¹ * (z - a k)⁻¹ := by
    filter_upwards [(finite_range a).isCompact.compl_mem_cocompact] with z hz
    have hne : ∀ k, z - a k ≠ 0 := fun k => sub_ne_zero.2 fun h => hz ⟨k, h.symm⟩
    rw [interpolation, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : ∏ j ∈ Finset.univ.erase k, (z - a j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hne j
    rw [Finset.prod_div_distrib, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    field_simp [hne k]
  exact (IsBigO.fun_sum fun k _ => (isBigO_inv_sub (a k)).const_mul_left _).congr'
    (h1.mono fun z hz => hz.symm) .rfl

/-! ### Behaviour at infinity -/

/-- The Cauchy transform of a function with compact support is of order `1 / ‖z‖`. -/
theorem isBigO_cauchyTransform {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {g : ℂ → V}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    cauchyTransform g =O[cocompact ℂ] fun z => ‖z‖⁻¹ := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
  have hint : Integrable fun w => ‖g w‖ := (hg.integrable_of_hasCompactSupport hc).norm
  refine IsBigO.of_bound (π⁻¹ * 2 * ∫ w, ‖g w‖) ?_
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop (max (2 * R) 0)]
    with z hz
  have h0 : 0 < ‖z‖ := (le_max_right _ _).trans_lt hz
  have h1 : ∀ w, ‖((π : ℂ)⁻¹ * (z - w)⁻¹) • g w‖ ≤ π⁻¹ * 2 * ‖z‖⁻¹ * ‖g w‖ := fun w => by
    by_cases hw : w ∈ tsupport g
    · have h2 : ‖z‖ / 2 ≤ ‖z - w‖ := by
        linarith [norm_sub_norm_le z w, hR w hw, (le_max_left _ _).trans_lt hz]
      rw [norm_smul, norm_mul, norm_inv, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have h3 : ‖z - w‖⁻¹ ≤ 2 * ‖z‖⁻¹ := by
        rw [← div_eq_mul_inv, ← inv_div]
        exact inv_anti₀ (half_pos h0) h2
      calc _ ≤ π⁻¹ * (2 * ‖z‖⁻¹) * ‖g w‖ := by gcongr
        _ = _ := by ring
    · rw [image_eq_zero_of_notMem_tsupport hw]
      simp
  rw [cauchyTransform_eq, norm_inv, norm_norm]
  refine (norm_integral_le_of_norm_le (hint.const_mul _) (ae_of_all _ h1)).trans_eq ?_
  rw [integral_const_mul]
  ring

/-- A function that is holomorphic near infinity and of order `1 / ‖z‖` has a derivative of order
`1 / ‖z‖ ^ 2`. -/
theorem isBigO_fderiv_of_isBigO_inv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {u : ℂ → V} (hu : ∀ᶠ z in cocompact ℂ, DifferentiableAt ℂ u z)
    (h : u =O[cocompact ℂ] fun z => ‖z‖⁻¹) :
    fderiv ℝ u =O[cocompact ℂ] fun z => (‖z‖ ^ 2)⁻¹ := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨t, ht, hts⟩ := mem_cocompact.1 (hu.and hC)
  obtain ⟨R, hR⟩ := ht.isBounded.exists_norm_le
  have hfar : ∀ w : ℂ, R < ‖w‖ → DifferentiableAt ℂ u w ∧ ‖u w‖ ≤ C * ‖w‖⁻¹ := fun w hw => by
    have h1 := hts fun hwt => (hR w hwt).not_gt hw
    exact ⟨h1.1, h1.2.trans_eq (by rw [norm_inv, norm_norm])⟩
  refine IsBigO.of_bound (4 * |C|) ?_
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop (max (2 * R) 0)]
    with z hz
  have h0 : 0 < ‖z‖ := (le_max_right _ _).trans_lt hz
  have h2 : ∀ w ∈ Metric.closedBall z (‖z‖ / 2), ‖z‖ / 2 ≤ ‖w‖ := fun w hw => by
    have := norm_sub_norm_le z w
    rw [mem_closedBall_iff_norm'] at hw
    linarith
  have h3 : ∀ w ∈ Metric.closedBall z (‖z‖ / 2), R < ‖w‖ := fun w hw => by
    linarith [h2 w hw, (le_max_left _ _).trans_lt hz]
  have h4 := norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos h0)
    (DifferentiableOn.diffContOnCl_ball (U := Metric.closedBall z (‖z‖ / 2)) (fun w hw =>
      (hfar w (h3 w hw)).1.differentiableWithinAt) subset_rfl) (C := |C| * (2 * ‖z‖⁻¹))
    fun w hw => by
      have hw' := Metric.sphere_subset_closedBall hw
      refine ((hfar w (h3 w hw')).2.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
        (by positivity))).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C))
      rw [← div_eq_mul_inv, ← inv_div]
      exact inv_anti₀ (half_pos h0) (h2 w hw')
  rw [((hfar z (h3 z (Metric.mem_closedBall_self (half_pos h0).le))).1.hasFDerivAt.restrictScalars
    ℝ).fderiv, ContinuousLinearMap.norm_restrictScalars, ← norm_deriv_eq_norm_fderiv]
  refine h4.trans_eq ?_
  rw [norm_inv, norm_pow, norm_norm]
  field_simp
  ring

/-! ### The operator of the sphere -/

variable {d : ℕ}

theorem sphereOperator_eq (ξ : ℂ → Fin d → ℂ) (z : ℂ) :
    sphereOperator ξ z = (2 : ℂ) • dzbar ξ z := by
  rw [sphereOperator, dzbar, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]

/-- The operator vanishes where a section is holomorphic, and there alone. -/
theorem differentiableAt_iff_sphereOperator_eq_zero {ξ : ℂ → Fin d → ℂ} {z : ℂ}
    (hξ : DifferentiableAt ℝ ξ z) : DifferentiableAt ℂ ξ z ↔ sphereOperator ξ z = 0 := by
  rw [differentiableAt_complex_iff_differentiableAt_real, and_iff_right hξ, sphereOperator]
  constructor <;> intro h
  · rw [h, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]
  · rw [eq_neg_of_add_eq_zero_left h, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]

theorem sphereOperator_add {ξ η : ℂ → Fin d → ℂ} (hξ : Differentiable ℝ ξ)
    (hη : Differentiable ℝ η) : sphereOperator (ξ + η) = sphereOperator ξ + sphereOperator η := by
  funext z
  simp only [sphereOperator, fderiv_add (hξ z) (hη z), add_apply, Pi.add_apply, smul_add]
  abel

theorem sphereOperator_const_smul {ξ : ℂ → Fin d → ℂ} (hξ : Differentiable ℝ ξ) (w : ℂ) :
    sphereOperator (w • ξ) = w • sphereOperator ξ := by
  funext z
  simp only [sphereOperator, fderiv_const_smul (hξ z), smul_apply, Pi.smul_apply, smul_add]
  rw [smul_comm I w]

variable [NeZero d]

/-- The sections over the sphere that vanish at infinity are a complex vector space. -/
theorem add_smul_mem_sphereSections {P : ℂ → ℂ} {ξ η : ℂ → Fin d → ℂ} (hξ : ξ ∈ sphereSections d P)
    (hη : η ∈ sphereSections d P) (w : ℂ) : ξ + w • η ∈ sphereSections d P := by
  refine ⟨hξ.1.add (hη.1.const_smul w), ?_⟩
  have h := hξ.2.add (hη.2.const_smul w)
  rw [smul_zero, add_zero] at h
  refine h.congr fun z => funext fun i => ?_
  simp only [Pi.add_apply, Pi.smul_apply, firstScale_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **Uniqueness.**  A section in the kernel whose first coordinate vanishes at the roots is
zero. -/
theorem eq_zero_of_sphereOperator_eq_zero (ha : Function.Injective a) {ξ : ℂ → Fin d → ℂ}
    (hξ : ξ ∈ sphereSections d fun z => ∏ k, (z - a k)) (h : sphereOperator ξ = 0)
    (h0 : ∀ k, ξ (a k) 0 = 0) : ξ = 0 := by
  have hd : Differentiable ℂ ξ := fun z => (differentiableAt_iff_sphereOperator_eq_zero
    (hξ.1.differentiable (by simp) z)).2 (congrFun h z)
  have hlim := tendsto_pi_nhds.1 hξ.2
  have key : ∀ i, (fun z => ξ z i) = 0 := fun i => by
    have hi := hlim i
    simp only [firstScale_apply, Pi.zero_apply] at hi
    have hdi : Differentiable ℂ fun z => ξ z i := differentiable_pi.1 hd i
    split_ifs at hi with h1
    · obtain rfl : i = 0 := Fin.val_eq_zero_iff.1 h1
      exact eq_zero_of_tendsto_inv_mul ha hdi h0 hi
    · exact hdi.eq_const_of_tendsto_cocompact hi
  exact funext fun z => funext fun i => congrFun (key i) z

theorem isBigO_inv_prod (a : Fin n → ℂ) :
    (fun z => (∏ k, (z - a k))⁻¹) =O[cocompact ℂ] fun _ => (1 : ℝ) := by
  have h1 : ∀ k, (fun z => (z - a k)⁻¹) =O[cocompact ℂ] fun _ => (1 : ℝ) := fun k =>
    ((isBigO_inv_sub (a k)).trans_tendsto
      (tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop)).isBigO_one ℝ
  simpa only [Finset.prod_inv_distrib, Finset.prod_const_one] using
    IsBigO.finsetProd (s := Finset.univ) fun k _ => h1 k

/-- A solution with prescribed first coordinates at the roots, and its size at infinity. -/
theorem exists_solution_isBigO (ha : Function.Injective a) {f : ℂ → Fin d → ℂ}
    (hf : f ∈ sphereTargets d) (y : Fin n → ℂ) :
    ∃ ξ : ℂ → Fin d → ℂ, ContDiff ℝ ∞ ξ ∧ sphereOperator ξ = f ∧ (∀ k, ξ (a k) 0 = y k) ∧
      (fun z => firstScale d (∏ k, (z - a k))⁻¹ (ξ z)) =O[cocompact ℂ] fun z => ‖z‖⁻¹ := by
  set g : ℂ → Fin d → ℂ := fun z => (2 : ℂ)⁻¹ • f z
  have hg : ContDiff ℝ ∞ g := hf.1.const_smul (2 : ℂ)⁻¹
  have hgc : HasCompactSupport g := hf.2.smul_left (f := fun _ => (2 : ℂ)⁻¹)
  set c := cauchyTransform g
  set q := interpolation a fun k => y k - c (a k) 0
  have hq : Differentiable ℂ q := differentiable_interpolation _ _
  have hc : ContDiff ℝ ∞ c := contDiff_cauchyTransform hg hgc
  have hO := isBigO_pi.1 (isBigO_cauchyTransform hg.continuous hgc)
  set L : ℂ →L[ℂ] Fin d → ℂ := ContinuousLinearMap.single ℂ (fun _ : Fin d => ℂ) 0
  have hL : ∀ z i, L (q z) i = if (i : ℕ) = 0 then q z else 0 := fun z i => by
    simp [L, Pi.single_apply, Fin.val_eq_zero_iff]
  have hLq : Differentiable ℂ fun z => L (q z) := L.differentiable.comp hq
  refine ⟨c + fun z => L (q z), hc.add (hLq.contDiff.restrict_scalars ℝ), ?_, fun k => ?_, ?_⟩
  · rw [sphereOperator_add (hc.differentiable (by simp)) (hLq.restrictScalars ℝ)]
    funext z
    rw [Pi.add_apply, (differentiableAt_iff_sphereOperator_eq_zero (hLq.restrictScalars ℝ z)).1
      (hLq z), add_zero, sphereOperator_eq, dzbar_cauchyTransform hg hgc, smul_smul,
      mul_inv_cancel₀ two_ne_zero, one_smul]
  · rw [Pi.add_apply, Pi.add_apply, hL, if_pos (Fin.val_eq_zero_iff.2 rfl)]
    exact (congrArg (c (a k) 0 + ·) (interpolation_apply ha _ k)).trans (add_sub_cancel _ _)
  · refine isBigO_pi.2 fun i => ?_
    simp only [firstScale_apply, Pi.add_apply, hL]
    split_ifs with h
    · simp only [mul_add]
      refine IsBigO.add ?_ (isBigO_inv_mul_interpolation _ _)
      simpa only [one_mul] using (isBigO_inv_prod a).mul (hO i)
    · simpa only [add_zero] using hO i

/-- **Existence.**  The operator is onto, and the first coordinates at the roots can be
prescribed. -/
theorem exists_sphereSolution (ha : Function.Injective a) {f : ℂ → Fin d → ℂ}
    (hf : f ∈ sphereTargets d) (y : Fin n → ℂ) :
    ∃ ξ ∈ sphereSections d fun z => ∏ k, (z - a k), sphereOperator ξ = f ∧
      ∀ k, ξ (a k) 0 = y k := by
  obtain ⟨ξ, hξ, hξf, hξy, hO⟩ := exists_solution_isBigO ha hf y
  exact ⟨ξ, ⟨hξ, hO.trans_tendsto (tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop)⟩,
    hξf, hξy⟩

/-- Two sections with the same image and the same first coordinates at the roots are equal. -/
theorem eq_of_sphereOperator_eq (ha : Function.Injective a) {ξ η : ℂ → Fin d → ℂ}
    (hξ : ξ ∈ sphereSections d fun z => ∏ k, (z - a k))
    (hη : η ∈ sphereSections d fun z => ∏ k, (z - a k))
    (h : sphereOperator ξ = sphereOperator η) (h0 : ∀ k, ξ (a k) 0 = η (a k) 0) : ξ = η := by
  have hd : Differentiable ℝ η := hη.1.differentiable (by simp)
  have h1 := eq_zero_of_sphereOperator_eq_zero ha (add_smul_mem_sphereSections hξ hη (-1)) ?_ ?_
  · rwa [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h1
  · rw [sphereOperator_add (hξ.1.differentiable (by simp)) (hd.const_smul (-1 : ℂ)),
      sphereOperator_const_smul hd, h, neg_one_smul, add_neg_cancel]
  · intro k
    simp [h0]

/-- A section whose image has compact support is of order `1 / ‖z‖` at infinity, measured by the
polynomial. -/
theorem isBigO_of_mem_sphereSections (ha : Function.Injective a) {ξ : ℂ → Fin d → ℂ}
    (hξ : ξ ∈ sphereSections d fun z => ∏ k, (z - a k)) (h : HasCompactSupport (sphereOperator ξ)) :
    (fun z => firstScale d (∏ k, (z - a k))⁻¹ (ξ z)) =O[cocompact ℂ] fun z => ‖z‖⁻¹ := by
  have hf : sphereOperator ξ ∈ sphereTargets d := by
    refine ⟨?_, h⟩
    have h1 : ContDiff ℝ ∞ (fderiv ℝ ξ) := hξ.1.fderiv_right (by simp)
    exact (h1.clm_apply contDiff_const).add ((h1.clm_apply contDiff_const).const_smul I)
  obtain ⟨η, hη, hηf, hηy, hO⟩ := exists_solution_isBigO ha hf fun k => ξ (a k) 0
  obtain rfl : ξ = η := eq_of_sphereOperator_eq ha hξ
    ⟨hη, hO.trans_tendsto (tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop)⟩ hηf.symm
    fun k => (hηy k).symm
  exact hO

/-- The first derivatives of such a section are of order `1 / ‖z‖ ^ 2`. -/
theorem isBigO_fderiv_of_mem_sphereSections (ha : Function.Injective a) {ξ : ℂ → Fin d → ℂ}
    (hξ : ξ ∈ sphereSections d fun z => ∏ k, (z - a k)) (h : HasCompactSupport (sphereOperator ξ)) :
    fderiv ℝ (fun z => firstScale d (∏ k, (z - a k))⁻¹ (ξ z)) =O[cocompact ℂ]
      fun z => (‖z‖ ^ 2)⁻¹ := by
  refine isBigO_fderiv_of_isBigO_inv ?_ (isBigO_of_mem_sphereSections ha hξ h)
  filter_upwards [h.isCompact.compl_mem_cocompact, (finite_range a).isCompact.compl_mem_cocompact]
    with z hz hza
  have h1 : DifferentiableAt ℂ ξ z := (differentiableAt_iff_sphereOperator_eq_zero
    (hξ.1.differentiable (by simp) z)).2 (image_eq_zero_of_notMem_tsupport hz)
  have h2 : ∏ k, (z - a k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ =>
    sub_ne_zero.2 fun h => hza ⟨k, h.symm⟩
  have h3 : DifferentiableAt ℂ (fun z => ∏ k, (z - a k)) z := by fun_prop
  refine differentiableAt_pi.2 fun i => ?_
  simp only [firstScale_apply]
  have h4 := differentiableAt_pi.1 h1 i
  split_ifs
  · exact (h3.inv h2).mul h4
  · exact h4

/-! ### The framing -/

/-- The real and imaginary parts of complex coordinates, in the order of the real border of a
complex one. -/
def realCoordinates (n : ℕ) : (Fin n → ℂ) ≃ₗ[ℝ] (Fin (n * 2) → ℝ) where
  toFun q i := if (i.modNat : ℕ) = 0 then (q i.divNat).re else (q i.divNat).im
  invFun y k := ⟨y (finProdFinEquiv (k, 0)), y (finProdFinEquiv (k, 1))⟩
  map_add' q q' := funext fun i => by
    simp only [Pi.add_apply]
    split_ifs <;> rfl
  map_smul' c q := funext fun i => by
    simp only [Pi.smul_apply, RingHom.id_apply, real_smul, re_ofReal_mul, im_ofReal_mul]
    split_ifs <;> rfl
  left_inv q := funext fun k => by
    have h (e : Fin 2) :
        (finProdFinEquiv (k, e)).divNat = k ∧ (finProdFinEquiv (k, e)).modNat = e :=
      Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply (k, e))
    simp only [h]
    rfl
  right_inv y := funext fun i => by
    obtain ⟨⟨k, e⟩, rfl⟩ := finProdFinEquiv.surjective i
    have h : (finProdFinEquiv (k, e)).divNat = k ∧ (finProdFinEquiv (k, e)).modNat = e :=
      Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply (k, e))
    simp only [h]
    fin_cases e <;> rfl

/-- Complex linear coordinates are a complex framing if they determine a solution and can be
prescribed. -/
theorem isFraming_ofComplex_zero {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : U → T} {JT : T → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)}
    {Q : U → Fin n → ℂ} (hre : ∀ k, (fun u => (Q u k).re) ∈ Q0)
    (him : ∀ k, (fun u => (Q u k).im) ∈ Q0) (hadd : ∀ u ∈ U0, ∀ v ∈ U0, Q (u + v) = Q u + Q v)
    (hsmul : ∀ (c : ℝ), ∀ u ∈ U0, Q (c • u) = c • Q u)
    (h : ∀ f ∈ T0, ∀ y, ∃! u, u ∈ U0 ∧ D u = f ∧ Q u = y) :
    (Border.ofComplex JT 0 n Fin.elim0 Q 0).IsFraming D U0 T0 Q0 := by
  have hempty : IsEmpty (Fin (Border.ofComplex JT 0 n Fin.elim0 Q 0).m) :=
    inferInstanceAs (IsEmpty (Fin 0))
  refine ⟨hempty.elim, fun i => ?_, fun u hu v hv => ?_, fun c u hu => ?_, fun f hf y => ?_⟩
  · change (fun u => if (Fin.modNat i : ℕ) = 0 then (Q u i.divNat).re else (Q u i.divNat).im) ∈ Q0
    split_ifs
    exacts [hre _, him _]
  · exact (congrArg (realCoordinates n) (hadd u hu v hv)).trans (map_add _ _ _)
  · exact (congrArg (realCoordinates n) (hsmul c u hu)).trans (map_smul _ _ _)
  · have hext : ∀ x : U × (Fin (Border.ofComplex JT 0 n Fin.elim0 Q 0).m → ℝ),
        Border.extend D (Border.ofComplex JT 0 n Fin.elim0 Q 0).ψ
          (Border.ofComplex JT 0 n Fin.elim0 Q 0).Q (Border.ofComplex JT 0 n Fin.elim0 Q 0).M x =
            (f, y) ↔ D x.1 = f ∧ Q x.1 = (realCoordinates n).symm y := fun x => by
      have h1 : x.2 = 0 := funext hempty.elim
      rw [Border.extend, Prod.mk_inj, Fintype.sum_empty, add_zero, h1, Matrix.mulVec_zero, add_zero]
      exact and_congr_right fun _ => ((realCoordinates n).eq_symm_apply (x := y)).symm
    obtain ⟨u, hu, huniq⟩ := h f hf ((realCoordinates n).symm y)
    refine ⟨(u, hempty.elim), ⟨hu.1, (hext _).2 hu.2⟩, fun x hx => Prod.ext ?_ ?_⟩
    · exact huniq x.1 ⟨hx.1, (hext x).1 hx.2⟩
    · exact funext hempty.elim

/-- The equations of the first coordinate at the points `a k`, complex, with no unknown. -/
def valueBorder (a : Fin n → ℂ) : Border (ℂ → Fin d → ℂ) (ℂ → Fin d → ℂ) :=
  Border.ofComplex (Complex.I • ·) 0 n Fin.elim0 (fun ξ k => ξ (a k) 0) 0

/-- **The values of the first coordinate at the roots are a complex framing.** -/
theorem isComplexFraming_valueBorder (ha : Function.Injective a) :
    (valueBorder (d := d) a).IsComplexFraming sphereOperator (Complex.I • ·) (Complex.I • ·)
      (sphereSections d fun z => ∏ k, (z - a k)) (sphereTargets d) (sphereForms d) := by
  refine ⟨0, n, Fin.elim0, _, 0, rfl, fun u _ i => rfl, isFraming_ofComplex_zero (fun k => ?_)
    (fun k => ?_) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) fun f hf y => ?_⟩
  · exact ⟨a k, reCLM.comp (ContinuousLinearMap.proj 0), rfl⟩
  · exact ⟨a k, imCLM.comp (ContinuousLinearMap.proj 0), rfl⟩
  · obtain ⟨ξ, hξ, hξf, hξy⟩ := exists_sphereSolution ha hf y
    exact ⟨ξ, ⟨hξ, hξf, funext hξy⟩, fun η ⟨hη, hηf, hηy⟩ => eq_of_sphereOperator_eq ha hη hξ
      (hηf.trans hξf.symm) fun k => (congrFun hηy k).trans (hξy k).symm⟩

end HeegaardFloer.SphereSplicing

end
