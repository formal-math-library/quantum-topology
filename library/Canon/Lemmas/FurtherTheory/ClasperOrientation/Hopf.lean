/-
The standard Hopf link in a ball is not split.
-/
import Canon.Clasper.GraphRealisation
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Topology.TorusWinding

/-!
# The standard Hopf link in a ball is not split

The function `|p|² - 1 + 2 z i` on space, divided by `|p|² + 1`, vanishes on the first circle of the
standard Hopf link only and tends to one at infinity.  So for a ball in any Hausdorff space it
extends by one, and its argument winds once along the second circle.

## Main results

* `FurtherTheory.exists_hopfCircle_mem`: a simply connected set with the second circle of the link
  meets the first.
-/

open Set Function Topology Clasper Filter
open scoped unitInterval Real

noncomputable section

namespace FurtherTheory

/-- The function that vanishes on the first circle of the standard Hopf link and is one at
infinity. -/
private def hopfFun (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨(‖p‖ ^ 2 - 1) / (‖p‖ ^ 2 + 1), 2 * p 2 / (‖p‖ ^ 2 + 1)⟩

private theorem continuous_hopfFun : Continuous hopfFun := by
  have h : ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ ^ 2 + 1 ≠ 0 := fun p => by positivity
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (Continuous.prodMk (Continuous.div (by fun_prop) (by fun_prop) h)
      (Continuous.div (by fun_prop) (by fun_prop) h))

private theorem exists_of_hopfFun_eq_zero {p : EuclideanSpace ℝ (Fin 3)} (h : hopfFun p = 0) :
    ∃ t, p = hopfCircle false 1 t := by
  have h0 : ‖p‖ ^ 2 + 1 ≠ 0 := by positivity
  have h2 : ‖p‖ ^ 2 - 1 = 0 := (div_eq_zero_iff.1 (congrArg Complex.re h)).resolve_right h0
  have h3 : p 2 = 0 := by
    simpa using (div_eq_zero_iff.1 (congrArg Complex.im h)).resolve_right h0
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h3] at h2
  simp only [Real.norm_eq_abs, sq_abs] at h2
  obtain ⟨t, ht⟩ := Circle.exp_surjective ⟨⟨p 0, p 1⟩, mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_def, Complex.normSq_mk, show p 0 * p 0 + p 1 * p 1 = 1 by linarith,
      Real.sqrt_one])⟩
  have e := congrArg Subtype.val ht
  have e0 := congrArg Complex.re e
  have e1 := congrArg Complex.im e
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at e0
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at e1
  refine ⟨t, PiLp.ext fun i => ?_⟩
  fin_cases i <;> simp [hopfCircle, h3, e0, e1]

private theorem tendsto_hopfFun : Tendsto hopfFun (cocompact _) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h4 : Tendsto (fun p : EuclideanSpace ℝ (Fin 3) => 4 / (‖p‖ + 1)) (cocompact _) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) h4
  have h0 : 0 < ‖p‖ ^ 2 + 1 := by positivity
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (hopfFun p - 1).re = -(2 / (‖p‖ ^ 2 + 1)) := by
    simp only [hopfFun, Complex.sub_re, Complex.one_re]
    field_simp
    ring
  have e2 : |(hopfFun p - 1).im| ≤ 2 * ‖p‖ / (‖p‖ ^ 2 + 1) := by
    simp only [hopfFun, Complex.sub_im, Complex.one_im, sub_zero, abs_div, abs_mul, abs_two,
      abs_of_pos h0]
    gcongr
    exact PiLp.norm_apply_le p 2
  rw [e1, abs_neg, abs_of_pos (by positivity)]
  refine (add_le_add_right e2 _).trans ?_
  rw [← add_div, div_le_div_iff₀ h0 (by positivity)]
  nlinarith [sq_nonneg (‖p‖ - 1)]

private theorem hopfFun_hopfCircle (t : ℝ) : ∃ r : ℝ, 0 < r ∧ hopfFun (hopfCircle true 1 t) =
    r * (Complex.exp ((-t : ℝ) * Complex.I) * (2 + Complex.exp (t * Complex.I))) := by
  have h0 : 0 < 3 + 2 * Real.cos t := by linarith [Real.neg_one_le_cos t]
  have h1 : ‖hopfCircle true 1 t‖ ^ 2 = 2 + 2 * Real.cos t := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [hopfCircle]
    linear_combination Real.sin_sq_add_cos_sq t
  have h2 : Complex.exp ((-t : ℝ) * Complex.I) * (2 + Complex.exp (t * Complex.I)) =
      (2 : ℝ) * Complex.exp ((-t : ℝ) * Complex.I) + 1 := by
    rw [mul_add, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, neg_add_cancel]
    simp [mul_comm]
  refine ⟨(3 + 2 * Real.cos t)⁻¹, inv_pos.2 h0, ?_⟩
  rw [h2]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    simp only [hopfFun, h1, Real.cos_neg, Complex.one_re]
    ring
  · rw [Complex.im_ofReal_mul, Complex.add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    simp only [hopfFun, h1, Real.sin_neg, Complex.one_im]
    simp [hopfCircle]
    ring

private theorem continuous_extend_hopfFun {W : Type} [TopologicalSpace W] [T2Space W]
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : IsOpenEmbedding φ) :
    Continuous (extend φ hopfFun fun _ => 1) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : ∃ p, φ p = x
  · obtain ⟨p, rfl⟩ := hx
    rw [← hφ.continuousAt_iff, show extend φ hopfFun (fun _ => 1) ∘ φ = hopfFun from
      funext fun p => hφ.injective.extend_apply _ _ p]
    exact continuous_hopfFun.continuousAt
  · intro V hV
    rw [extend_apply' _ _ _ hx] at hV
    obtain ⟨K, hK, hKV⟩ := mem_cocompact.1 (tendsto_hopfFun hV)
    refine mem_map.2 (mem_of_superset ((hK.image hφ.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨p, _, hp⟩ => hx ⟨p, hp⟩) fun y hy => ?_)
    by_cases hy' : ∃ p, φ p = y
    · obtain ⟨p, rfl⟩ := hy'
      rw [mem_preimage, hφ.injective.extend_apply]
      exact hKV fun hp => hy ⟨p, hp, rfl⟩
    · rw [mem_preimage, extend_apply' _ _ _ hy']
      exact mem_of_mem_nhds hV

/-- A simply connected set which contains the second circle of the standard Hopf link in a ball
meets the first circle. -/
theorem exists_hopfCircle_mem {W : Type} [TopologicalSpace W] [T2Space W]
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : IsOpenEmbedding φ) {U : Set W} [SimplyConnectedSpace U]
    (h : ∀ t, φ (hopfCircle true 1 t) ∈ U) : ∃ t, φ (hopfCircle false 1 t) ∈ U := by
  by_contra! h0
  have hne : ∀ x : U, extend φ hopfFun (fun _ => 1) (x : W) ≠ 0 := fun x hx => by
    by_cases hp : ∃ p, φ p = x
    · obtain ⟨p, hp⟩ := hp
      rw [← hp, hφ.injective.extend_apply] at hx
      obtain ⟨t, rfl⟩ := exists_of_hopfFun_eq_zero hx
      exact h0 t (hp ▸ x.2)
    · rw [extend_apply' _ _ _ hp] at hx
      exact one_ne_zero hx
  let f : C(U, Circle) := ⟨_, TorusWinding.continuous_nrm_comp
    ((continuous_extend_hopfFun hφ).comp continuous_subtype_val) hne⟩
  have hc : Continuous fun t => hopfCircle true 1 t :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  let γ : Path (⟨_, h 0⟩ : U) ⟨_, h 0⟩ :=
    { toFun := fun t => ⟨_, h (2 * π * (t : ℝ))⟩
      continuous_toFun := (hφ.continuous.comp (hc.comp (by fun_prop))).subtype_mk _
      source' := by simp
      target' := by simp [hopfCircle] }
  have hpos : ∀ t : ℝ, 0 < (2 + Complex.exp (t * Complex.I)).re := fun t => by
    rw [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.re_ofNat]
    linarith [Real.neg_one_le_cos t]
  let Γ : C(I, ℝ) := ⟨fun t => -(2 * π * (t : ℝ)) +
    Complex.arg (2 + Complex.exp ((2 * π * (t : ℝ) : ℝ) * Complex.I)), by
      refine Continuous.add (by fun_prop) (continuous_iff_continuousAt.2 fun t => ?_)
      exact ContinuousAt.comp
        (f := fun t : I => 2 + Complex.exp ((2 * π * (t : ℝ) : ℝ) * Complex.I))
        (Complex.continuousAt_arg (Or.inl (hpos _))) (by fun_prop)⟩
  have hΓ : ∀ t, Circle.exp (Γ t) = (γ.map f.continuous) t := fun t => by
    obtain ⟨r, hr, e⟩ := hopfFun_hopfCircle (2 * π * t)
    have hw : 2 + Complex.exp ((2 * π * (t : ℝ) : ℝ) * Complex.I) ≠ 0 := fun h => by
      have h2 := hpos (2 * π * t)
      rw [h] at h2
      exact h2.false
    show Circle.exp (-(2 * π * (t : ℝ)) + Complex.arg _) =
      TorusWinding.nrm (extend φ hopfFun (fun _ => 1) (φ (hopfCircle true 1 (2 * π * t))))
    rw [hφ.injective.extend_apply, e, TorusWinding.nrm_mul (by exact_mod_cast hr.ne')
      (mul_ne_zero (Complex.exp_ne_zero _) hw), TorusWinding.nrm_mul (Complex.exp_ne_zero _) hw,
      Circle.exp_add, TorusWinding.exp_arg_eq_nrm hw]
    have e1 : TorusWinding.nrm r = 1 := by
      apply Subtype.ext
      rw [TorusWinding.coe_nrm (by exact_mod_cast hr.ne'), Complex.norm_real,
        Real.norm_of_nonneg hr.le, div_self (by exact_mod_cast hr.ne'), Circle.coe_one]
    have e2 : ∀ s : ℝ, TorusWinding.nrm (Complex.exp (s * Complex.I)) = Circle.exp s := fun s => by
      apply Subtype.ext
      rw [TorusWinding.coe_nrm (Complex.exp_ne_zero _), Complex.norm_exp_ofReal_mul_I,
        Complex.ofReal_one, div_one, Circle.coe_exp]
    rw [e1, e2, one_mul]
  have h1 := (Circle.fundamentalGroupEquiv_apply_eq_iff _ Γ hΓ 0).1 (by
    rw [Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic γ (Path.refl _)).map f)]
    exact map_one _)
  simp [Γ] at h1

end FurtherTheory

end
