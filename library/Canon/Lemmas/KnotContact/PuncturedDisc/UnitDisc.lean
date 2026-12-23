import Canon.Lemmas.KnotContact.PuncturedDisc.Convergence

/-!
# Punctured discs as maps of the unit disc

The discs of the Legendrian algebras are maps of the closed half plane, with one puncture at
infinity.  In the unit disc this puncture is at `-1`, the others follow counterclockwise, and the
map tends to a Reeb chord at each of them in the same way.

## Main definitions

* `KnotContact.toUnitDisc`: the closed half plane as the closed unit disc without `-1`.
* `KnotContact.TendsToCylinderAt`: convergence to a cylinder at a boundary point of the unit disc.

## Main results

* `KnotContact.exists_coneDisc_iff_unitDisc`, `KnotContact.exists_linkDisc_iff_unitDisc`
-/

open Set Filter Topology Metric

noncomputable section

namespace KnotContact

open Compactness

/-- The closed upper half plane as the closed unit disc without `-1`; the origin goes to `1`. -/
def toUnitDisc (y : ℂ) : ℂ :=
  (Complex.I - y) / (Complex.I + y)

/-- Near the boundary point `ζ` of the unit disc the map `U` tends to a translate in the
symplectisation of the cylinder `V`, uniformly, in the coordinate `w` of the strip with
`z = ζ (i - exp w) / (i + exp w)`. -/
def TendsToCylinderAt (U : ℂ → Phase) (ζ : ℂ) (V : ℂ → Phase) : Prop :=
  TendsToCylinder (fun y => U (ζ * toUnitDisc y)) 0 (-1) V

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} {k : ℕ} {x : Fin k → ℝ}
  {u U V : ℂ → Phase}

/-- The denominator has no zero in the half plane. -/
theorem I_add_ne_zero {y : ℂ} (hy : y ∈ upperHalf) : Complex.I + y ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
  have hy' : 0 ≤ y.im := hy
  linarith

/-- The point `-1` is not reached. -/
theorem toUnitDisc_ne_neg_one {y : ℂ} (hy : y ∈ upperHalf) : toUnitDisc y ≠ -1 := fun h => by
  rw [toUnitDisc, div_eq_iff (I_add_ne_zero hy)] at h
  have := congrArg Complex.im h
  simp at this
  linarith

/-- The half plane goes to the disc. -/
theorem norm_toUnitDisc_le {y : ℂ} (hy : y ∈ upperHalf) : ‖toUnitDisc y‖ ≤ 1 := by
  rw [toUnitDisc, norm_div, div_le_one (norm_pos_iff.2 (I_add_ne_zero hy))]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  have hy' : 0 ≤ y.im := hy
  simp
  nlinarith

/-- The real line goes to the circle. -/
theorem norm_toUnitDisc_ofReal (t : ℝ) : ‖toUnitDisc t‖ = 1 := by
  have h : (t : ℂ) ∈ upperHalf := by simp [upperHalf]
  rw [toUnitDisc, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (I_add_ne_zero h))]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp

/-- The inverse map, from the unit disc to the half plane. -/
def halfPoint (z : ℂ) : ℂ :=
  Complex.I * (1 - z) / (1 + z)

/-- The denominator of the inverse has one zero. -/
theorem one_add_ne_zero {z : ℂ} (hz : z ≠ -1) : 1 + z ≠ 0 := fun h =>
  hz (eq_neg_of_add_eq_zero_right h)

/-- It is a right inverse. -/
theorem toUnitDisc_halfPoint {z : ℂ} (hz : z ≠ -1) : toUnitDisc (halfPoint z) = z := by
  have h := one_add_ne_zero hz
  rw [toUnitDisc, halfPoint, eq_comm, eq_div_iff]
  · field_simp
    ring
  · have : Complex.I + Complex.I * (1 - z) / (1 + z) = 2 * Complex.I / (1 + z) := by
      field_simp
      ring
    rw [this]
    exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) h

/-- It is a left inverse. -/
theorem halfPoint_toUnitDisc {y : ℂ} (hy : y ∈ upperHalf) : halfPoint (toUnitDisc y) = y := by
  have h := I_add_ne_zero hy
  have h1 : 1 + toUnitDisc y = 2 * Complex.I / (Complex.I + y) := by
    rw [toUnitDisc]
    field_simp
    ring
  rw [halfPoint, h1, toUnitDisc, div_eq_iff (div_ne_zero (mul_ne_zero two_ne_zero
    Complex.I_ne_zero) h)]
  field_simp
  ring

/-- The disc goes to the half plane, and the circle to the real line. -/
theorem halfPoint_im {z : ℂ} (hz : z ≠ -1) :
    (halfPoint z).im = (1 - ‖z‖ ^ 2) / ‖1 + z‖ ^ 2 := by
  have h := one_add_ne_zero hz
  rw [halfPoint, Complex.div_im, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← sub_div, Complex.normSq_apply z]
  congr 1
  simp
  ring

/-! ### Asymptotics -/

/-- The end of the strip after the point reflection. -/
theorem tendsto_reflect (σ : ℝ) :
    Tendsto (fun w => Real.pi * Complex.I - w) (stripEnd σ) (stripEnd (-σ)) := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
  · refine (tendsto_comap.mono_left inf_le_left).congr fun w => ?_
    simp
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    simpa [endStrip, and_comm] using hw

/-- The point reflection of the strip turns the disc about. -/
theorem neg_toUnitDisc_exp (w : ℂ) :
    -1 * toUnitDisc (Complex.exp w) = toUnitDisc (Complex.exp (Real.pi * Complex.I - w)) := by
  have h := Complex.exp_ne_zero w
  rw [Complex.exp_sub, Complex.exp_pi_mul_I, toUnitDisc, toUnitDisc]
  have h1 : Complex.I - -1 / Complex.exp w =
      (Complex.I / Complex.exp w) * (Complex.exp w - Complex.I) := by
    field_simp
    rw [mul_sub, Complex.I_mul_I]
  have h2 : Complex.I + -1 / Complex.exp w =
      (Complex.I / Complex.exp w) * (Complex.exp w + Complex.I) := by
    field_simp
    rw [mul_add, Complex.I_mul_I]
  rw [h1, h2, mul_div_mul_left _ _ (div_ne_zero Complex.I_ne_zero h), neg_one_mul, ← neg_div,
    neg_sub, add_comm]

/-- At the puncture at infinity of the half plane, which is `-1` in the disc. -/
theorem tendsToCylinder_top_iff :
    TendsToCylinder (fun y => U (toUnitDisc y)) 0 1 V ↔
      TendsToCylinderAt U (-1) fun w => V (Real.pi * Complex.I - w) := by
  refine exists_congr fun a => and_congr_right fun _ => ?_
  set F : ℂ → Phase := fun w => ((U (toUnitDisc (Complex.exp w))).1 - (V w).1,
    ‖(V w).2‖⁻¹ • ((U (toUnitDisc (Complex.exp w))).2 - a • (V w).2)) with hF
  have h1 : (fun w : ℂ => ((U (toUnitDisc ((0 : ℝ) + Complex.exp w))).1 - (V w).1,
      ‖(V w).2‖⁻¹ • ((U (toUnitDisc ((0 : ℝ) + Complex.exp w))).2 - a • (V w).2))) = F := by
    simp [hF]
  have h2 : (fun w : ℂ => ((U (-1 * toUnitDisc ((0 : ℝ) + Complex.exp w))).1 -
      (V (Real.pi * Complex.I - w)).1, ‖(V (Real.pi * Complex.I - w)).2‖⁻¹ •
        ((U (-1 * toUnitDisc ((0 : ℝ) + Complex.exp w))).2 -
          a • (V (Real.pi * Complex.I - w)).2))) = F ∘ fun w => Real.pi * Complex.I - w := by
    funext w
    simp only [Complex.ofReal_zero, zero_add, neg_toUnitDisc_exp, hF, Function.comp_apply]
  rw [h1, h2]
  constructor
  · intro h
    have h3 := tendsto_reflect (-1)
    rw [neg_neg] at h3
    exact h.comp h3
  · intro h
    refine (h.comp (tendsto_reflect 1)).congr fun w => ?_
    simp

/-- Convergence to a cylinder does not change under a change of the coordinate that is a translation
in the limit. -/
theorem tendsto_comp_flowCylinder {F : ℂ → Phase} {x₀ : Phase} (hx₀ : x₀.2 ≠ 0) {A a μ : ℝ}
    {T : ℂ → ℂ} {l : Filter ℂ} (hT : Tendsto T l l) (hμ : Tendsto (fun w => T w - w) l (𝓝 μ))
    (h : Tendsto (fun w => ((F w).1 - (flowCylinder x₀ A w).1, ‖(flowCylinder x₀ A w).2‖⁻¹ •
      ((F w).2 - a • (flowCylinder x₀ A w).2))) l (𝓝 0)) :
    Tendsto (fun w => ((F (T w)).1 - (flowCylinder x₀ A w).1, ‖(flowCylinder x₀ A w).2‖⁻¹ •
      ((F (T w)).2 - (a * Real.exp (A / Real.pi * μ)) • (flowCylinder x₀ A w).2))) l (𝓝 0) := by
  have h1 := h.comp hT
  have hre : Tendsto (fun w => Real.exp (A / Real.pi * (T w - w).re)) l
      (𝓝 (Real.exp (A / Real.pi * μ))) :=
    (Real.continuous_exp.tendsto _).comp (((Complex.continuous_re.tendsto _).comp hμ).const_mul _)
  have him : Tendsto (fun w => ((T w - w).im / Real.pi * A) • x₀.2) l (𝓝 0) := by
    simpa using ((((Complex.continuous_im.tendsto _).comp hμ).div_const Real.pi).mul_const
      A).smul_const x₀.2
  have h2 := h1.fst_nhds.add him
  have h3 := (hre.smul h1.snd_nhds).add (((hre.const_mul a).sub_const
    (a * Real.exp (A / Real.pi * μ))).smul_const (‖x₀.2‖⁻¹ • x₀.2))
  simp only [Prod.fst_zero, Prod.snd_zero, add_zero, smul_zero, sub_self, zero_smul] at h2 h3
  refine (h2.prodMk_nhds h3).congr fun w => Prod.ext ?_ ?_
  · simp only [Function.comp_apply, flowCylinder, Complex.sub_im]
    module
  · simp only [Function.comp_apply, flowCylinder, Complex.sub_re, norm_smul, Real.norm_eq_abs,
      Real.abs_exp, mul_inv, mul_sub (A / Real.pi), Real.exp_sub]
    have h0 := (Real.exp_pos (A / Real.pi * w.re)).ne'
    have h1 := (Real.exp_pos (A / Real.pi * (T w).re)).ne'
    generalize Real.exp (A / Real.pi * w.re) = e₀ at *
    generalize Real.exp (A / Real.pi * (T w).re) = e₁ at *
    generalize Real.exp (A / Real.pi * μ) = e at *
    have h2 := norm_ne_zero_iff.2 hx₀
    match_scalars <;> field_simp
    ring

variable {α β : ℝ}

/-- The change of the coordinate of the strip for a fractional linear map that fixes the origin. -/
def stripChange (α β : ℝ) (w : ℂ) : ℂ :=
  w - Complex.log (α + β * Complex.exp w)

/-- At the end of the strip it is a translation in the limit. -/
theorem tendsto_stripChange_sub (hα : 0 < α) :
    Tendsto (fun w => stripChange α β w - w) (stripEnd (-1)) (𝓝 (-Real.log α : ℝ)) := by
  have h : Tendsto (fun w => α + β * Complex.exp w) (stripEnd (-1)) (𝓝 (α : ℂ)) := by
    simpa using (tendsto_exp_zero.const_mul (β : ℂ)).const_add (α : ℂ)
  have h1 := (continuousAt_clog (Complex.ofReal_mem_slitPlane.2 hα)).tendsto.comp h
  rw [← Complex.ofReal_log hα.le] at h1
  have h2 := h1.neg
  rw [← Complex.ofReal_neg] at h2
  exact h2.congr fun w => by simp [stripChange]

/-- The fractional linear map. -/
theorem eventually_exp_stripChange (hα : 0 < α) : ∀ᶠ w in stripEnd (-1),
    α + β * Complex.exp w ≠ 0 ∧
      Complex.exp (stripChange α β w) = Complex.exp w / (α + β * Complex.exp w) := by
  have h : Tendsto (fun w => α + β * Complex.exp w) (stripEnd (-1)) (𝓝 (α : ℂ)) := by
    simpa using (tendsto_exp_zero.const_mul (β : ℂ)).const_add (α : ℂ)
  filter_upwards [h.eventually_ne (Complex.ofReal_ne_zero.2 hα.ne')] with w hw
  exact ⟨hw, by rw [stripChange, Complex.exp_sub, Complex.exp_log hw]⟩

/-- The end of the strip goes to itself. -/
theorem tendsto_stripChange (hα : 0 < α) :
    Tendsto (stripChange α β) (stripEnd (-1)) (stripEnd (-1)) := by
  have h := tendsto_stripChange_sub (β := β) hα
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
  · have h1 : Tendsto (fun w : ℂ => -1 * w.re) (stripEnd (-1)) atTop :=
      tendsto_comap.mono_left inf_le_left
    refine (h1.atTop_add (((Complex.continuous_re.tendsto _).comp h).neg)).congr fun w => ?_
    simp only [Function.comp_apply, Complex.sub_re]
    ring
  · have h1 := (Complex.continuous_im.tendsto _).comp h
    simp only [Complex.ofReal_im] at h1
    filter_upwards [mem_inf_of_right (mem_principal_self _), eventually_exp_stripChange (β := β) hα,
      h1.eventually_lt_const Real.pi_div_two_pos,
      h1.eventually_const_lt (neg_lt_zero.2 Real.pi_div_two_pos)] with w hw ⟨h2, h3⟩ h4 h5
    have h6 : 0 ≤ (Complex.exp w).im := by
      simpa [upperHalf] using exp_mem_upperHalf hw 0
    have h7 : 0 ≤ (Complex.exp (stripChange α β w)).im := by
      rw [h3, Complex.div_im, ← sub_div]
      refine div_nonneg ?_ (Complex.normSq_nonneg _)
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      nlinarith
    rw [Complex.exp_im] at h7
    have h8 := nonneg_of_mul_nonneg_right h7 (Real.exp_pos _)
    simp only [Function.comp_apply, Complex.sub_im] at h4 h5
    obtain ⟨h9, h10⟩ := hw
    refine ⟨?_, ?_⟩
    · by_contra hlt
      exact h8.not_gt (Real.sin_neg_of_neg_of_neg_pi_lt (not_le.1 hlt) (by linarith))
    · by_contra hlt
      have := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 (not_le.1 hlt)) (by linarith)
      rw [Real.sin_sub_pi] at this
      linarith

/-- Moving a boundary point of the disc to `1` is a fractional linear map of the half plane. -/
theorem toUnitDisc_add {t : ℝ} {y : ℂ} (h : (1 + t ^ 2 : ℝ) + t * y ≠ 0) :
    toUnitDisc (t + y) = toUnitDisc t * toUnitDisc (y / ((1 + t ^ 2 : ℝ) + t * y)) := by
  have ht : Complex.I + t ≠ 0 := I_add_ne_zero (by simp [upperHalf])
  have hI := Complex.I_sq
  have h1 : (Complex.I + t) * (1 + Complex.I * t) = Complex.I * (1 + t ^ 2) := by
    linear_combination t * hI
  have h2 : (Complex.I - t) * (1 - Complex.I * t) = Complex.I * (1 + t ^ 2) := by
    linear_combination -t * hI
  have h3 : (1 : ℂ) + t ^ 2 ≠ 0 := by exact_mod_cast (by positivity : (1 : ℝ) + t ^ 2 ≠ 0)
  have h4 : (1 + Complex.I * t) ≠ 0 :=
    right_ne_zero_of_mul (h1 ▸ mul_ne_zero Complex.I_ne_zero h3)
  push_cast at h ⊢
  have h5 : Complex.I - y / (1 + t ^ 2 + t * y) =
      (1 - Complex.I * t) * (Complex.I - (t + y)) / (1 + t ^ 2 + t * y) := by
    rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]
    linear_combination t * hI
  have h6 : Complex.I + y / (1 + t ^ 2 + t * y) =
      (1 + Complex.I * t) * (Complex.I + (t + y)) / (1 + t ^ 2 + t * y) := by
    rw [eq_div_iff h, add_mul, div_mul_cancel₀ _ h]
    linear_combination -t * hI
  rw [toUnitDisc, toUnitDisc, toUnitDisc, h5, h6, div_div_div_cancel_right₀ h, div_mul_div_comm,
    ← mul_assoc, ← mul_assoc, h1, h2, mul_div_mul_left _ _ (mul_ne_zero Complex.I_ne_zero h3)]

/-- At a finite puncture of the half plane. -/
theorem tendsToCylinder_toUnitDisc_iff {x₀ : Phase} (hx₀ : x₀.2 ≠ 0) {A : ℝ} (t : ℝ) :
    TendsToCylinder (fun y => U (toUnitDisc y)) t (-1) (flowCylinder x₀ A) ↔
      TendsToCylinderAt U (toUnitDisc t) (flowCylinder x₀ A) := by
  have hc : 0 < 1 + t ^ 2 := by positivity
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨a * Real.exp (A / Real.pi * -Real.log (1 + t ^ 2)⁻¹), by positivity,
      (tendsto_comp_flowCylinder hx₀ (tendsto_stripChange (β := -t / (1 + t ^ 2)) (inv_pos.2 hc))
        (tendsto_stripChange_sub (inv_pos.2 hc)) h).congr' ?_⟩
    filter_upwards [eventually_exp_stripChange (β := -t / (1 + t ^ 2)) (inv_pos.2 hc)]
      with w ⟨h₁, h₂⟩
    set d : ℂ := ((1 + t ^ 2)⁻¹ : ℝ) + ((-t / (1 + t ^ 2) : ℝ) : ℂ) * Complex.exp w with hd
    have h₃ : ((1 + t ^ 2 : ℝ) : ℂ) + t * (Complex.exp w / d) = d⁻¹ := by
      have h₄ : (1 : ℂ) + t ^ 2 ≠ 0 := by exact_mod_cast hc.ne'
      rw [← mul_div_assoc, inv_eq_one_div, eq_div_iff h₁, add_mul, div_mul_cancel₀ _ h₁, hd]
      push_cast
      field_simp
      ring
    rw [h₂, toUnitDisc_add (by rw [h₃]; exact inv_ne_zero h₁), h₃, div_inv_eq_mul,
      div_mul_cancel₀ _ h₁, Complex.ofReal_zero, zero_add]
  · rintro ⟨a, ha, h⟩
    refine ⟨a * Real.exp (A / Real.pi * -Real.log (1 + t ^ 2)), by positivity,
      (tendsto_comp_flowCylinder hx₀ (tendsto_stripChange (β := t) hc)
        (tendsto_stripChange_sub hc) h).congr' ?_⟩
    filter_upwards [eventually_exp_stripChange (β := t) hc] with w ⟨h₁, h₂⟩
    rw [toUnitDisc_add h₁, h₂, Complex.ofReal_zero, zero_add]

/-! ### The domain -/

/-- A map that agrees with a curve on an open set is a curve there. -/
theorem Compactness.IsCurve.congr_map {S D : Set ℂ} (hu : IsCurve J L S D u) (h : EqOn U u D) :
    IsCurve J L S D U where
  isOpen := hu.isOpen
  contDiffOn := hu.contDiffOn.congr fun z hz => h hz.1
  mapsTo z hz := by
    rw [h hz.1]
    exact hu.mapsTo hz
  holomorphic z hz := by
    rw [h hz.1, ((h.eventuallyEq_of_mem (hu.isOpen.mem_nhds hz.1)).filter_mono
      nhdsWithin_le_nhds).fderivWithin_eq (h hz.1)]
    exact hu.holomorphic z hz
  boundary z hz := by
    rw [h hz.1]
    exact hu.boundary hz

/-- Holomorphic maps of the punctured half plane are those of the punctured unit disc. -/
theorem isPuncturedCurve_comp_toUnitDisc_iff (hJ : IsCylindrical J) :
    IsPuncturedCurve J L x (fun y => U (toUnitDisc y)) ↔
      StrictMono x ∧
        IsCurve J L (closedBall 0 1) {z | z ≠ -1 ∧ ∀ i, z ≠ toUnitDisc (x i)} U := by
  have hx (i : Fin k) : ((x i : ℝ) : ℂ) ∈ upperHalf := by simp [upperHalf]
  have hD : IsOpen {z : ℂ | z ≠ -1 ∧ ∀ i, z ≠ toUnitDisc (x i)} := by
    simpa only [ofPred_and, ofPred_forall] using
      isOpen_ne.inter (isOpen_iInter_of_finite fun i => isOpen_ne)
  constructor
  · intro h
    refine ⟨h.strictMono, ?_⟩
    have h₁ := (h.isCurve (D := {y | ∀ i, y ≠ (x i : ℂ)})
      (by simpa only [ofPred_forall] using isOpen_iInter_of_finite fun i => isOpen_ne)
      fun z hz => hz).comp (S' := closedBall 0 1) (h := halfPoint)
      (fun z hz v => hJ.apply_apply z hz v) (uniqueDiffOn_convex (convex_closedBall 0 1) (by
        rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)) hD
      (fun z hz => by
        have := one_add_ne_zero hz.1
        unfold halfPoint
        fun_prop (disch := assumption)) (fun z hz => ⟨fun i hi => hz.1.2 i ?_, ?_⟩)
      (fun z hz => ⟨fun i hi => hz.1.2 i ?_, ?_⟩)
    · exact h₁.congr_map fun z hz => congrArg U (toUnitDisc_halfPoint hz.1).symm
    · rw [← hi, toUnitDisc_halfPoint hz.1.1]
    · show 0 ≤ (halfPoint z).im
      rw [halfPoint_im hz.1.1]
      have := mem_closedBall_zero_iff.1 hz.2
      refine div_nonneg (sub_nonneg.2 ?_) (by positivity)
      exact pow_le_one₀ (norm_nonneg _) this
    · rw [← hi, toUnitDisc_halfPoint hz.1.1]
    · rw [frontier_upperHalf]
      have := hz.2
      rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm] at this
      show (halfPoint z).im = 0
      rw [halfPoint_im hz.1.1, this]
      simp
  · rintro ⟨h, h₁⟩
    have h₂ := h₁.comp (S' := upperHalf) (h := toUnitDisc)
      (D' := {y | Complex.I + y ≠ 0 ∧ ∀ i, y ≠ (x i : ℂ)}) (fun z hz v => hJ.apply_apply z hz v)
      uniqueDiffOn_upperHalf (by
        simpa only [ofPred_and, ofPred_forall] using
          (isOpen_ne_fun (by fun_prop) continuous_const).inter
            (isOpen_iInter_of_finite fun i => isOpen_ne))
      (fun y hy => by
        have := hy.1
        unfold toUnitDisc
        fun_prop (disch := assumption))
      (fun y hy => ⟨⟨toUnitDisc_ne_neg_one hy.2, fun i hi => hy.1.2 i ?_⟩,
        mem_closedBall_zero_iff.2 (norm_toUnitDisc_le hy.2)⟩)
      (fun y hy => ?_)
    · exact ⟨h, h₂.contDiffOn.mono fun y hy => ⟨⟨I_add_ne_zero hy.1, hy.2⟩, hy.1⟩,
        fun y hy => h₂.mapsTo ⟨⟨I_add_ne_zero hy.1, hy.2⟩, hy.1⟩,
        fun y hy => h₂.holomorphic y ⟨⟨I_add_ne_zero hy.1, hy.2⟩, hy.1⟩, fun s hs =>
          h₂.boundary ⟨⟨I_add_ne_zero (by simp [upperHalf]), fun i hi => hs i
            (Complex.ofReal_injective hi)⟩, by simp [frontier_upperHalf]⟩⟩
    · rw [← halfPoint_toUnitDisc hy.2, hi, halfPoint_toUnitDisc (hx i)]
    · have hy' : y ∈ upperHalf := (frontier_upperHalf.subset hy.2).ge
      refine ⟨⟨toUnitDisc_ne_neg_one hy', fun i hi => hy.1.2 i ?_⟩, ?_⟩
      · rw [← halfPoint_toUnitDisc hy', hi, halfPoint_toUnitDisc (hx i)]
      · have h₃ : y = (y.re : ℂ) := Complex.ext rfl (frontier_upperHalf.subset hy.2)
        rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm, h₃]
        exact norm_toUnitDisc_ofReal _

/-- The real coordinate of a boundary point. -/
theorem toUnitDisc_tan {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    toUnitDisc (Real.tan (θ / 2)) = Complex.exp (θ * Complex.I) := by
  have hc : Complex.cos (θ / 2 : ℝ) ≠ 0 := by
    rw [← Complex.ofReal_cos, Complex.ofReal_ne_zero]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).ne'
  have h : (θ : ℂ) * Complex.I = (θ / 2 : ℝ) * Complex.I - -(θ / 2 : ℝ) * Complex.I := by
    push_cast
    ring
  have h₁ : Complex.I - Complex.tan (θ / 2 : ℝ) =
      Complex.I / Complex.cos (θ / 2 : ℝ) * Complex.exp ((θ / 2 : ℝ) * Complex.I) := by
    rw [Complex.tan, Complex.exp_mul_I]
    field_simp
    linear_combination -Complex.sin (θ / 2 : ℝ) * Complex.I_sq
  have h₂ : Complex.I + Complex.tan (θ / 2 : ℝ) =
      Complex.I / Complex.cos (θ / 2 : ℝ) * Complex.exp (-(θ / 2 : ℝ) * Complex.I) := by
    rw [Complex.tan, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    field_simp
    linear_combination Complex.sin (θ / 2 : ℝ) * Complex.I_sq
  rw [toUnitDisc, Complex.ofReal_tan, h₁, h₂, h, Complex.exp_sub,
    mul_div_mul_left _ _ (div_ne_zero Complex.I_ne_zero hc)]

/-- Holomorphic maps of the half plane depend on their values there. -/
theorem IsPuncturedCurve.congr {u' : ℂ → Phase} (hu : IsPuncturedCurve J L x u)
    (h : EqOn u' u upperHalf) : IsPuncturedCurve J L x u' where
  strictMono := hu.strictMono
  contDiffOn := hu.contDiffOn.congr fun z hz => h hz.1
  fibre_ne_zero z hz := by
    rw [h hz.1]
    exact hu.fibre_ne_zero z hz
  holomorphic z hz := by
    rw [h hz.1, fderivWithin_congr h (h hz.1)]
    exact hu.holomorphic z hz
  boundary s hs := by
    rw [h (by simp [upperHalf])]
    exact hu.boundary s hs

/-- So does the convergence to a cylinder. -/
theorem TendsToCylinder.congr {u' : ℂ → Phase} {t σ : ℝ} (hu : TendsToCylinder u t σ V)
    (h : EqOn u' u upperHalf) : TendsToCylinder u' t σ V := by
  obtain ⟨a, ha, hu⟩ := hu
  refine ⟨a, ha, hu.congr' ?_⟩
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
  rw [h (exp_mem_upperHalf hw t)]

/-- The real coordinate of a boundary point is determined by it. -/
theorem toUnitDisc_eq_exp_iff {θ t : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    toUnitDisc t = Complex.exp (θ * Complex.I) ↔ t = Real.tan (θ / 2) := by
  have h (t : ℝ) : (t : ℂ) ∈ upperHalf := by simp [upperHalf]
  rw [← toUnitDisc_tan hθ]
  refine ⟨fun e => Complex.ofReal_injective ?_, fun e => by rw [e]⟩
  rw [← halfPoint_toUnitDisc (h t), e, halfPoint_toUnitDisc (h _)]

/-- Holomorphic maps of the half plane that tend to cylinders, as maps of the unit disc. -/
theorem isPuncturedCurve_and_tendsToCylinder_iff (hJ : IsCylindrical J) {θ : Fin k → ℝ}
    (hθ : ∀ i, θ i ∈ Ioo (-Real.pi) Real.pi) (hu : EqOn u (fun y => U (toUnitDisc y)) upperHalf)
    {E : Fin k → ℂ → Phase}
    (hE : ∀ i, ∃ x₀ : Phase, x₀.2 ≠ 0 ∧ ∃ A : ℝ, E i = flowCylinder x₀ A) :
    (IsPuncturedCurve J L (fun i => Real.tan (θ i / 2)) u ∧ TendsToCylinder u 0 1 V ∧
      ∀ i, TendsToCylinder u (Real.tan (θ i / 2)) (-1) (E i)) ↔
    StrictMono θ ∧ IsCurve J L (closedBall 0 1)
        {z | z ≠ -1 ∧ ∀ i, z ≠ Complex.exp (θ i * Complex.I)} U ∧
      TendsToCylinderAt U (-1) (fun w => V (Real.pi * Complex.I - w)) ∧
        ∀ i, TendsToCylinderAt U (Complex.exp (θ i * Complex.I)) (E i) := by
  have h₁ : StrictMono (fun i => Real.tan (θ i / 2)) ↔ StrictMono θ := by
    have hm (i : Fin k) : θ i / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [(hθ i).1], by linarith [(hθ i).2]⟩
    refine forall₂_congr fun i j => imp_congr_right fun _ => ?_
    exact (Real.strictMonoOn_tan.lt_iff_lt (hm i) (hm j)).trans
      (div_lt_div_iff_of_pos_right two_pos)
  have h₂ := isPuncturedCurve_comp_toUnitDisc_iff (L := L) (U := U)
    (x := fun i => Real.tan (θ i / 2)) hJ
  simp only [toUnitDisc_tan (hθ _), h₁] at h₂
  refine Iff.trans ?_ and_assoc
  rw [← h₂, ← tendsToCylinder_top_iff]
  refine and_congr ⟨fun h => h.congr hu.symm, fun h => h.congr hu⟩
    (and_congr ⟨fun h => h.congr hu.symm, fun h => h.congr hu⟩ (forall_congr' fun i => ?_))
  obtain ⟨x₀, hx₀, A, hA⟩ := hE i
  rw [hA, ← toUnitDisc_tan (hθ i), ← tendsToCylinder_toUnitDisc_iff hx₀]
  exact ⟨fun h => h.congr hu.symm, fun h => h.congr hu⟩

/-- **The discs of the Legendrian algebra of a knot as maps of the unit disc**: they are the
holomorphic maps of the closed disc without boundary points, one of them `-1` and the others listed
counterclockwise, that send the boundary into the cone and tend to Reeb chords at these points.
Near the positive one, `-1`, the cylinder is turned about. -/
theorem exists_coneDisc_iff_unitDisc (hJ : IsCylindrical J) (hK : HasNondegenerateChords K)
    {c : ReebChord K} {q : Fin k → ReebChord K} {θ : Fin k → ℝ}
    (hθ : ∀ i, θ i ∈ Ioo (-Real.pi) Real.pi) :
    (∃ D : ConeDisc K J, (∀ y ∈ upperHalf, D.toFun y = U (toUnitDisc y)) ∧ D.positive = c ∧
      ∃ h : D.arity = k, ∀ i,
        toUnitDisc (D.puncture i) = Complex.exp (θ (Fin.cast h i) * Complex.I) ∧
          D.negative i = q (Fin.cast h i)) ↔
    StrictMono θ ∧ IsCurve J (conormalCone K) (closedBall 0 1)
        {z | z ≠ -1 ∧ ∀ i, z ≠ Complex.exp (θ i * Complex.I)} U ∧
      TendsToCylinderAt U (-1) (fun w => chordCylinder c (Real.pi * Complex.I - w)) ∧
        ∀ i, TendsToCylinderAt U (Complex.exp (θ i * Complex.I)) (chordCylinder (q i)) := by
  have hE (i : Fin k) : ∃ x₀ : Phase, x₀.2 ≠ 0 ∧ ∃ A : ℝ, chordCylinder (q i) =
      flowCylinder x₀ A :=
    ⟨(q i).start, norm_ne_zero_iff.1
      ((Chord.ofReebChord (q i)).norm_start.trans_ne one_ne_zero), (q i).length, rfl⟩
  constructor
  · rintro ⟨D, hD, rfl, h, hi⟩
    exact (isPuncturedCurve_and_tendsToCylinder_iff hJ hθ hD hE).1 ((exists_coneDisc_iff hJ hK).1
      ⟨D, rfl, rfl, h, fun i => ⟨(toUnitDisc_eq_exp_iff (hθ _)).1 (hi i).1, (hi i).2⟩⟩)
  · intro h
    obtain ⟨D, hD, ha, h, hi⟩ := (exists_coneDisc_iff hJ hK).2
      ((isPuncturedCurve_and_tendsToCylinder_iff hJ hθ (fun _ _ => rfl) hE).2 h)
    exact ⟨D, fun y _ => congrFun hD y, ha, h, fun i =>
      ⟨(toUnitDisc_eq_exp_iff (hθ _)).2 (hi i).1, (hi i).2⟩⟩

/-- **The discs of the link as maps of the unit disc**: the discs `LinkDisc` are the holomorphic
maps of the closed disc without boundary points, one of them `-1` and the others listed
counterclockwise, that send the boundary into the cone over the link and tend to Reeb chords at
these points, near a positive one to the cylinder turned about. -/
theorem exists_linkDisc_iff_unitDisc {p : Space} (hJ : IsCylindrical J)
    (hK : HasNondegenerateLinkChords K p) {a : LinkChord K p} {q : Fin k → LinkChord K p}
    {s : Fin k → Bool}
    (hs : (∀ i, s i = false) ∨ a.IsToKnot ∧ ∃ i : Fin k, (i : ℕ) + 1 = k ∧ s i = true ∧
      (q i).IsFromKnot ∧ ∀ j ≠ i, s j = false ∧ (q j).IsPure)
    {θ : Fin k → ℝ} (hθ : ∀ i, θ i ∈ Ioo (-Real.pi) Real.pi) :
    (∃ D : LinkDisc K p J, (∀ y ∈ upperHalf, D.toFun y = U (toUnitDisc y)) ∧ D.top = a ∧
      ∃ h : D.arity = k, ∀ i,
        toUnitDisc (D.puncture i) = Complex.exp (θ (Fin.cast h i) * Complex.I) ∧
          D.chord i = q (Fin.cast h i) ∧ D.isPositive i = s (Fin.cast h i)) ↔
    StrictMono θ ∧ IsCurve J (conormalCone K ∪ fibreCone p) (closedBall 0 1)
        {z | z ≠ -1 ∧ ∀ i, z ≠ Complex.exp (θ i * Complex.I)} U ∧
      TendsToCylinderAt U (-1) (a.cylinder true) ∧
        ∀ i, TendsToCylinderAt U (Complex.exp (θ i * Complex.I)) ((q i).cylinder (s i)) := by
  have hE (i : Fin k) : ∃ x₀ : Phase, x₀.2 ≠ 0 ∧ ∃ A : ℝ, (q i).cylinder (s i) =
      flowCylinder x₀ A := by
    have h := stripCylinder_eq (L := conormalCone K ∪ fibreCone p) (.ofLinkChord (q i), s i)
    refine ⟨_, ?_, _, h⟩
    have h₁ : (q i).start.2 ≠ 0 :=
      norm_ne_zero_iff.1 ((Chord.ofLinkChord (q i)).norm_start.trans_ne one_ne_zero)
    cases s i
    exacts [h₁, h₁]
  constructor
  · rintro ⟨D, hD, rfl, h, hi⟩
    exact (isPuncturedCurve_and_tendsToCylinder_iff hJ hθ hD hE).1 ((exists_linkDisc_iff hJ hK hs).1
      ⟨D, rfl, rfl, h, fun i => ⟨(toUnitDisc_eq_exp_iff (hθ _)).1 (hi i).1, (hi i).2⟩⟩)
  · intro h
    obtain ⟨D, hD, ha, h, hi⟩ := (exists_linkDisc_iff hJ hK hs).2
      ((isPuncturedCurve_and_tendsToCylinder_iff hJ hθ (fun _ _ => rfl) hE).2 h)
    exact ⟨D, fun y _ => congrFun hD y, ha, h, fun i =>
      ⟨(toUnitDisc_eq_exp_iff (hθ _)).2 (hi i).1, (hi i).2⟩⟩

end KnotContact
