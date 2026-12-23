/-
The velocities of the symmetries of a disc are independent, but for cylinders over chords.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Ends
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SymmetrySolutions

/-!
# Symmetries of discs are independent

If a combination of the velocities of the symmetries of a disc vanishes, then the disc moves by the
scaling of covectors along the rays from a point of the boundary, or along the horizontal lines.  At
the ends the unit covectors are those of the cylinders there.  So there are no horizontal lines of
this kind, and the disc is the cylinder over its chord if there are such rays.

## Main results

* `KnotContact.LinkDisc.isCylinder_of_scaling`: discs that scale along rays.
* `KnotContact.LinkDisc.linearIndependent_symmetryFields`
* `KnotContact.Cobordism.Disc.isSolution_symmetryFields`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- A curve whose velocity is a constant multiple of the radial one moves by scaling. -/
theorem eq_scaleFibre_of_hasDerivAt {h : ℝ → Phase} {c : ℝ}
    (hh : ∀ t, HasDerivAt h (c • ((0 : Space), (h t).2)) t) (t : ℝ) :
    h t = scaleFibre (Real.exp (c * t)) (h 0) := by
  have h1 : ∀ t, HasDerivAt (fun t => scaleFibre (Real.exp (-(c * t))) (h t)) 0 t := fun t => by
    have h2 : HasDerivAt (fun t => Real.exp (-(c * t))) (Real.exp (-(c * t)) * -c) t := by
      simpa using (((hasDerivAt_id t).const_mul c).neg).exp
    have h3 : HasDerivAt (fun t => (h t).1) 0 t :=
      ((ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt.comp_hasDerivAt t (hh t)).congr_deriv
        (smul_zero c)
    have h4 : HasDerivAt (fun t => (h t).2) (c • (h t).2) t :=
      (ContinuousLinearMap.snd ℝ Space Space).hasFDerivAt.comp_hasDerivAt t (hh t)
    refine (h3.prodMk (h2.smul h4)).congr_deriv (Prod.ext rfl ?_)
    simp only [Prod.snd_zero]
    module
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv) t 0
  refine Prod.ext ?_ ?_
  · simpa [scaleFibre] using congrArg Prod.fst h2
  · have h3 : Real.exp (-(c * t)) • (h t).2 = (h 0).2 := by
      simpa [scaleFibre] using congrArg Prod.snd h2
    rw [scaleFibre, ← h3, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

theorem contDiffOn_unitCovector : ContDiffOn ℝ ∞ unitCovector {x : Phase | x.2 ≠ 0} :=
  contDiffOn_fst.prodMk (((contDiffOn_snd.norm ℝ fun _ hx => hx).inv
    fun x (hx : x.2 ≠ 0) => norm_ne_zero_iff.2 hx).smul contDiffOn_snd)

/-- At an end the unit covectors of a map tend to those of the cylinder. -/
theorem IsAsymptoticToCylinder.tendsto_unitCovector {u U : ℂ → Phase} {x σ κ R : ℝ}
    (h : IsAsymptoticToCylinder u x σ U) (hU : IsCylinderMap U κ) (hσ : σ = 1 ∨ σ = -1)
    (hu : ContDiffOn ℝ ∞ (fun w => u (x + Complex.exp w)) {w ∈ endStrip | R ≤ σ * w.re})
    {ι : Type*} {l : Filter ι} {w : ι → ℂ} (hw : ∀ᶠ i in l, w i ∈ endStrip)
    (hre : Tendsto (fun i => σ * (w i).re) l atTop) {θ : ℝ}
    (him : Tendsto (fun i => (w i).im) l (𝓝 θ)) :
    Tendsto (fun i => unitCovector (u (x + Complex.exp (w i)))) l
      (𝓝 (unitCovector (U (θ * Complex.I)))) := by
  have h1 := isExpDecaying_comp contDiffOn_unitCovector
    (fun c y hc _ => unitCovector_scaleFibre hc y) hU hσ hu h
  obtain ⟨δ, hδ, C, N, hC⟩ := h1 0
  have h2 : Tendsto (fun i => unitCovector (u (x + Complex.exp (w i))) -
      unitCovector (U ((w i).im * Complex.I))) l (𝓝 0) := by
    have h3 : Tendsto (fun i => C * Real.exp (-δ * (σ * (w i).re))) l (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (hre.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [hw, hre.eventually_ge_atTop N] with i hi hi'
    simpa only [norm_iteratedFDerivWithin_zero] using hC (w i) hi hi'
  have h3 : Tendsto (fun i => unitCovector (U ((w i).im * Complex.I))) l
      (𝓝 (unitCovector (U (θ * Complex.I)))) :=
    (continuousAt_unitCovector (hU.2.1 _)).tendsto.comp ((hU.1.continuous.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto θ).comp him).mul_const Complex.I))
  simpa using h2.add h3

/-- A disc moves by scaling along a curve of the domain if its velocity there is radial. -/
theorem IsDisc.eq_scaleFibre_of_curve {L : Set Phase} {J : Phase → Phase →L[ℝ] Phase} {k : ℕ}
    {x : Fin k → ℝ} {u top : ℂ → Phase} {ends : Fin k → ℂ → Phase} (hu : IsDisc L J x u top ends)
    {γ γ' : ℝ → ℂ} (h0 : ∀ t, 0 < (γ t).im) (hγ : ∀ t, HasDerivAt γ (γ' t) t) {c : ℝ}
    (h : ∀ t, fderivWithin ℝ u upperHalf (γ t) (γ' t) = c • ((0 : Space), (u (γ t)).2)) (t : ℝ) :
    u (γ t) = scaleFibre (Real.exp (c * t)) (u (γ 0)) := by
  refine eq_scaleFibre_of_hasDerivAt (h := fun t => u (γ t)) (fun t => ?_) t
  have hm : γ t ∈ puncturedHalf x := ⟨(h0 t).le, fun i hi => (h0 t).ne' (by simp [hi])⟩
  have h1 : HasFDerivWithinAt u (fderivWithin ℝ u upperHalf (γ t)) upperHalf (γ t) :=
    (((hu.contDiffOn _ hm).mono_of_mem_nhdsWithin
      (puncturedHalf_mem_nhdsWithin hm)).differentiableWithinAt (by simp)).hasFDerivWithinAt
  exact (hasDerivWithinAt_univ.1 (h1.comp_hasDerivWithinAt t (hγ t).hasDerivWithinAt
    fun s _ => (h0 s).le)).congr_deriv (h t)

namespace LinkChord

variable {K : SpaceKnot} {p : Space}

/-- The unit covectors of the cylinder over a chord. -/
theorem unitCovector_cylinder (c : LinkChord K p) (b : Bool) (θ : ℝ) :
    unitCovector (c.cylinder b (θ * Complex.I)) =
      (c.start.1 + ((bif b then Real.pi - θ else θ) / Real.pi * c.length) • c.start.2,
        c.start.2) := by
  cases b <;> simp [unitCovector, cylinder, flowCylinder, c.norm_start]

/-- Points of a cylinder at different heights are different. -/
theorem eq_of_unitCovector_cylinder {c : LinkChord K p} {b : Bool} {θ θ' : ℝ}
    (h : unitCovector (c.cylinder b (θ * Complex.I)) =
      unitCovector (c.cylinder b (θ' * Complex.I))) : θ = θ' := by
  rw [unitCovector_cylinder, unitCovector_cylinder] at h
  have h1 := smul_left_injective ℝ (norm_ne_zero_iff.1 (by simp [c.norm_start]) : c.start.2 ≠ 0)
    (add_left_cancel (congrArg Prod.fst h))
  rw [mul_left_inj' c.length_pos.ne', div_left_inj' Real.pi_ne_zero] at h1
  cases b <;> simpa using h1

/-- The unit covectors of a cylinder determine the chord and its direction. -/
theorem eq_of_unitCovector_cylinder_eq {c d : LinkChord K p} {b : Bool}
    (h : ∀ θ ∈ Ioo 0 Real.pi, unitCovector (c.cylinder b (θ * Complex.I)) =
      unitCovector (d.cylinder false (θ * Complex.I))) : c = d ∧ b = false := by
  have h1 := h (Real.pi / 3) ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h2 := h (Real.pi / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [unitCovector_cylinder, unitCovector_cylinder, Prod.mk.injEq] at h1 h2
  obtain ⟨h1, h3⟩ := h1
  have h2 := h2.1
  have hv : d.start.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [d.norm_start])
  rw [h3] at h1 h2
  have h4 : ((bif b then Real.pi - Real.pi / 3 else Real.pi / 3) / Real.pi * c.length -
      (bif b then Real.pi - Real.pi / 2 else Real.pi / 2) / Real.pi * c.length) • d.start.2 =
        (Real.pi / 3 / Real.pi * d.length - Real.pi / 2 / Real.pi * d.length) • d.start.2 := by
    rw [sub_smul, sub_smul]
    simpa using congrArg₂ (· - ·) h1 h2
  have h5 := smul_left_injective ℝ hv h4
  have h6 := Real.pi_ne_zero
  have hc := c.length_pos
  have hd := d.length_pos
  cases b
  · have h7 : c.length = d.length := by
      simp only [cond_false] at h5
      field_simp at h5
      linarith
    refine ⟨LinkChord.ext (Prod.ext ?_ h3) h7, rfl⟩
    rw [h7] at h1
    exact add_right_cancel h1
  · simp only [cond_true] at h5
    field_simp at h5
    linarith

end LinkChord

/-- The argument is continuous in the closed upper half plane without the origin. -/
theorem continuousWithinAt_arg_upperHalf {ζ : ℂ} (h0 : ζ ≠ 0) :
    ContinuousWithinAt Complex.arg upperHalf ζ := by
  by_cases hs : ζ ∈ Complex.slitPlane
  · exact (Complex.continuousAt_arg hs).continuousWithinAt
  · obtain ⟨h1, h2⟩ := not_or.1 hs
    rw [not_not] at h2
    exact Complex.continuousWithinAt_arg_of_re_neg_of_im_zero
      ((not_lt.1 h1).lt_of_ne fun h3 => h0 (Complex.ext h3 h2)) h2

namespace LinkDisc

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} (D : LinkDisc K p J)

/-- The unit covectors of a disc at infinity. -/
theorem tendsto_unitCovector_top {a ζ : ℂ} (h0 : ζ ≠ 0) (hζ : ζ ∈ upperHalf)
    (ha : a ∈ upperHalf) : Tendsto (fun t : ℝ => unitCovector (D.toFun (a + t * ζ))) atTop
      (𝓝 (unitCovector (D.top.cylinder false (ζ.arg * Complex.I)))) := by
  have hn : Tendsto (fun t : ℝ => ‖a + t * ζ‖) atTop atTop := by
    refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-‖a‖)
      (tendsto_id.atTop_mul_const (norm_pos_iff.2 h0)))
    have h1 := norm_sub_le (a + t * ζ) a
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg ζ)
    simp only [id]
    linarith
  have him : ∀ t : ℝ, 0 ≤ t → 0 ≤ (a + t * ζ).im := fun t ht => by
    simpa using add_nonneg ha (mul_nonneg ht hζ)
  obtain ⟨R, -, hR⟩ := D.isDisc.exists_contDiffOn_exp 0 (σ := 1) (by simp)
  refine (D.asymptotic_top.tendsto_unitCovector (D.top.isCylinderMap false) (.inl rfl) hR
    (w := fun t : ℝ => Complex.log (a + t * ζ)) ?_ ?_ ?_).congr' ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact ⟨by rw [Complex.log_im, Complex.arg_nonneg_iff]; exact him t ht, Complex.log_im_le_pi _⟩
  · exact (Real.tendsto_log_atTop.comp hn).congr fun t => by simp [Complex.log_re]
  · simp only [Complex.log_im]
    have h1 : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) * a + ζ) atTop (𝓝[upperHalf] ζ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (((Complex.continuous_ofReal.tendsto 0).comp
          tendsto_inv_atTop_zero).mul_const a).add_const ζ
      · filter_upwards [eventually_ge_atTop 0] with t ht
        change 0 ≤ (_ : ℂ).im
        simpa using add_nonneg (mul_nonneg (inv_nonneg.2 ht) ha) hζ
    refine ((continuousWithinAt_arg_upperHalf h0).tendsto.comp h1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Function.comp_apply, ← Complex.arg_real_mul _ ht, mul_add, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne', Complex.ofReal_one, one_mul]
  · filter_upwards [hn.eventually_gt_atTop 0] with t ht
    rw [Complex.exp_log (norm_pos_iff.1 ht), Complex.ofReal_zero, zero_add]

/-- A disc that scales along the rays from a point has the unit covectors of a cylinder. -/
theorem unitCovector_eq_of_scaling {x₀ c : ℝ} (h : ∀ z : ℂ, 0 < z.im →
      fderivWithin ℝ D.toFun upperHalf z (z - x₀) = c • ((0 : Space), (D.toFun z).2)) {z : ℂ}
    (hz : 0 < z.im) : unitCovector (D.toFun z) =
      unitCovector (D.top.cylinder false ((z - x₀).arg * Complex.I)) := by
  set γ : ℝ → ℂ := fun s => x₀ + Real.exp s * (z - x₀) with hγ
  have him : ∀ s, 0 < (γ s).im := fun s => by
    have h1 : (γ s).im = Real.exp s * z.im := by simp [hγ, Complex.exp_ofReal_re]
    rw [h1]
    positivity
  have h1 : ∀ s, unitCovector (D.toFun (γ s)) = unitCovector (D.toFun z) := fun s => by
    rw [D.isDisc.eq_scaleFibre_of_curve him (γ' := fun s => γ s - x₀) (fun s => ?_)
      (fun s => h _ (him s)) s, unitCovector_scaleFibre (Real.exp_pos _)]
    · simp [hγ]
    · exact (((Real.hasDerivAt_exp s).ofReal_comp.mul_const _).const_add _).congr_deriv
        (by simp [hγ])
  have h2 : 0 < (z - x₀).im := by simpa
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun s => (h1 s).symm)
    ((D.tendsto_unitCovector_top (fun h => by simp [h] at h2) h2.le
      (by simp : 0 ≤ (x₀ : ℂ).im)).comp Real.tendsto_exp_atTop)

/-- **A disc that scales along the rays from a point is a cylinder.** -/
theorem isCylinder_of_scaling {x₀ c : ℝ} (h : ∀ z : ℂ, 0 < z.im →
      fderivWithin ℝ D.toFun upperHalf z (z - x₀) = c • ((0 : Space), (D.toFun z).2)) :
    D.IsCylinder := by
  let w : ℝ → ℝ → ℂ := fun θ s => -s + θ * Complex.I
  have hre : ∀ θ s, (w θ s).re = -s := fun θ s => by simp [w]
  have him : ∀ θ s, (w θ s).im = θ := fun θ s => by simp [w]
  have hexp : ∀ θ, Tendsto (fun s => Complex.exp (w θ s)) atTop (𝓝 0) := fun θ => by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simpa only [Complex.norm_exp, hre] using Real.tendsto_exp_neg_atTop_nhds_zero
  have hpos : ∀ θ ∈ Ioo 0 Real.pi, ∀ s, 0 < (Complex.exp (w θ s)).im := fun θ hθ s => by
    rw [Complex.exp_im, him]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have key : ∀ θ ∈ Ioo 0 Real.pi, ∀ a s : ℝ, unitCovector (D.toFun (a + Complex.exp (w θ s))) =
      unitCovector (D.top.cylinder false
        ((((a - x₀ : ℝ) : ℂ) + Complex.exp (w θ s)).arg * Complex.I)) := fun θ hθ a s => by
    rw [D.unitCovector_eq_of_scaling h]
    · rw [add_sub_right_comm, Complex.ofReal_sub]
    · simpa using hpos θ hθ s
  have key' : ∀ θ ∈ Ioo 0 Real.pi, ∀ s : ℝ, unitCovector (D.toFun (x₀ + Complex.exp (w θ s))) =
      unitCovector (D.top.cylinder false (θ * Complex.I)) := fun θ hθ s => by
    rw [key θ hθ, sub_self, Complex.ofReal_zero, zero_add, ← Complex.log_im, Complex.log_exp, him]
    · linarith [him θ s, hθ.1, Real.pi_pos]
    · linarith [him θ s, hθ.2]
  have hend : ∀ i, ∀ θ ∈ Ioo 0 Real.pi, Tendsto (fun s =>
      unitCovector (D.toFun (D.puncture i + Complex.exp (w θ s)))) atTop
        (𝓝 (unitCovector ((D.chord i).cylinder (D.isPositive i) (θ * Complex.I)))) :=
    fun i θ hθ => by
      obtain ⟨R, -, hR⟩ := D.isDisc.exists_contDiffOn_exp (D.puncture i) (σ := -1) (by simp)
      refine (D.asymptotic i).tendsto_unitCovector ((D.chord i).isCylinderMap _) (.inr rfl) hR
        (.of_forall fun s => ?_) ?_ ?_
      · exact ⟨by rw [him]; exact hθ.1.le, by rw [him]; exact hθ.2.le⟩
      · exact tendsto_id.congr fun s => by simp [hre]
      · simpa only [him] using tendsto_const_nhds
  have h1 : Real.pi / 3 ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h2 : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h12 : Real.pi / 3 ≠ Real.pi / 2 := fun h => by linarith [Real.pi_pos]
  have h3 : ∀ i, D.puncture i = x₀ := by
    intro i
    by_contra hi
    have h4 : ∀ θ ∈ Ioo 0 Real.pi, unitCovector ((D.chord i).cylinder (D.isPositive i)
        (θ * Complex.I)) = unitCovector (D.top.cylinder false
          (((D.puncture i - x₀ : ℝ) : ℂ).arg * Complex.I)) := fun θ hθ => by
      refine tendsto_nhds_unique (hend i θ hθ) ?_
      simp only [key θ hθ]
      refine (continuousAt_unitCovector ((D.top.isCylinderMap false).2.1 _)).tendsto.comp
        (((D.top.isCylinderMap false).1.continuous.tendsto _).comp
          (((Complex.continuous_ofReal.tendsto _).comp ?_).mul_const Complex.I))
      refine (continuousWithinAt_arg_upperHalf
        (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hi))).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun s => ?_⟩)
      · simpa using (hexp θ).const_add ((D.puncture i - x₀ : ℝ) : ℂ)
      · change 0 ≤ (_ : ℂ).im
        simpa using (hpos θ hθ s).le
    exact h12 (LinkChord.eq_of_unitCovector_cylinder ((h4 _ h1).trans (h4 _ h2).symm))
  have h4 : ∃ i, D.puncture i = x₀ := by
    by_contra! hx
    have hm : (x₀ : ℂ) ∈ puncturedHalf D.puncture :=
      ⟨by simp, fun i hi => hx i (by exact_mod_cast hi.symm)⟩
    have h5 : ∀ θ ∈ Ioo 0 Real.pi, unitCovector (D.top.cylinder false (θ * Complex.I)) =
        unitCovector (D.toFun x₀) := fun θ hθ => by
      have h6 : Tendsto (fun s => unitCovector (D.toFun (x₀ + Complex.exp (w θ s)))) atTop
          (𝓝 (unitCovector (D.toFun x₀))) := by
        refine (continuousAt_unitCovector (D.fibre_ne_zero _ hm)).tendsto.comp
          ((D.contDiffOn.continuousOn _ hm).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
        · simpa using (hexp θ).const_add (x₀ : ℂ)
        · refine .of_forall fun s => ?_
          have h7 : 0 < ((x₀ : ℂ) + Complex.exp (w θ s)).im := by simpa using hpos θ hθ s
          exact ⟨h7.le, fun i hi => by simp [hi] at h7⟩
      exact tendsto_nhds_unique (tendsto_const_nhds.congr fun s => (key' θ hθ s).symm) h6
    exact h12 (LinkChord.eq_of_unitCovector_cylinder ((h5 _ h1).trans (h5 _ h2).symm))
  refine ⟨?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := h4
    have h5 : Fintype.card (Fin D.arity) = 1 := Fintype.card_eq_one_iff.2
      ⟨i, fun j => D.puncture_strictMono.injective ((h3 j).trans hi.symm)⟩
    simpa using h5
  · refine LinkChord.eq_of_unitCovector_cylinder_eq fun θ hθ => ?_
    refine tendsto_nhds_unique (hend i θ hθ) (tendsto_const_nhds.congr fun s => ?_)
    rw [h3 i, key' θ hθ s]

/-- **The velocities of the symmetries are independent**, but for cylinders. -/
theorem linearIndependent_symmetryFields (hD : ¬D.IsCylinder) :
    LinearIndependent ℝ ((linkTarget K p J).symmetryFields D.puncture D.toFun) := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have key : ∀ z : ℂ, 0 < z.im →
      fderivWithin ℝ D.toFun upperHalf z (g 0 + g 1 * z) =
        -g 2 • ((0 : Space), (D.toFun z).2) := fun z hz => by
    have hm : z ∈ puncturedHalf D.puncture := ⟨hz.le, fun i hi => by simp [hi] at hz⟩
    have hF := isComplex_linkTarget (K := K) (p := p) D.cylindrical |>.isInvertible
      (D.fibre_ne_zero z hm)
    have h0 : ∀ V : ℂ → Phase, (linkTarget K p J).field D.puncture D.toFun V z =
        ((linkTarget K p J).frame (D.toFun z)).inverse (V z) := fun V => if_pos hm
    have h1 := congrFun hg z
    rw [Fin.sum_univ_three] at h1
    have h2 : g 0 • (linkTarget K p J).field D.puncture D.toFun
          (fun z => fderivWithin ℝ D.toFun upperHalf z 1) z +
        g 1 • (linkTarget K p J).field D.puncture D.toFun
          (fun z => fderivWithin ℝ D.toFun upperHalf z z) z +
        g 2 • (linkTarget K p J).field D.puncture D.toFun (fun z => (0, (D.toFun z).2)) z = 0 := h1
    simp only [h0, ← map_smul, ← map_add] at h2
    rw [hF.inverse_apply_eq, map_zero] at h2
    rw [neg_smul, ← eq_neg_of_add_eq_zero_left h2]
    simp
  have h1 : g 1 = 0 := by
    by_contra h1
    refine hD (D.isCylinder_of_scaling (x₀ := -(g 0 / g 1)) (c := -(g 2 / g 1)) fun z hz => ?_)
    have h2 : z - (-(g 0 / g 1) : ℝ) = (g 1)⁻¹ • (g 0 + g 1 * z) := by
      have h3 : (g 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1
      rw [Complex.real_smul]
      push_cast
      field_simp
      ring
    rw [h2, map_smul, key z hz, smul_smul]
    congr 1
    ring
  have h0 : g 0 = 0 := by
    by_contra h0
    simp only [h1, Complex.ofReal_zero, zero_mul, add_zero] at key
    have h2 : ∀ ε : ℝ, ∀ t : ℝ, unitCovector (D.toFun (Complex.I + t * ε)) =
        unitCovector (D.toFun Complex.I) := fun ε t => by
      have h3 : ∀ t : ℝ, 0 < (Complex.I + t * ε).im := fun t => by simp
      rw [D.isDisc.eq_scaleFibre_of_curve (γ := fun t => Complex.I + t * ε) h3 (γ' := fun _ => ε)
        (c := -(ε * g 2 / g 0)) (fun t => ?_) (fun t => ?_) t,
        unitCovector_scaleFibre (Real.exp_pos _)]
      · simp
      · exact (((hasDerivAt_id t).ofReal_comp.mul_const (ε : ℂ)).const_add _).congr_deriv (by simp)
      · have h4 : (ε : ℂ) = (ε / g 0) • (g 0 : ℂ) := by
          rw [Complex.real_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ h0]
        refine (congrArg (fderivWithin ℝ D.toFun upperHalf (Complex.I + t * ε)) h4).trans ?_
        rw [map_smul, key _ (h3 t), smul_smul]
        congr 1
        ring
    have h3 : ∀ ε : ℝ, ε ≠ 0 → unitCovector (D.toFun Complex.I) =
        unitCovector (D.top.cylinder false ((ε : ℂ).arg * Complex.I)) := fun ε hε =>
      tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (h2 ε t).symm)
        (D.tendsto_unitCovector_top (Complex.ofReal_ne_zero.2 hε) (by simp : 0 ≤ (ε : ℂ).im)
          (by simp : 0 ≤ Complex.I.im))
    have h4 := LinkChord.eq_of_unitCovector_cylinder
      ((h3 1 one_ne_zero).symm.trans (h3 (-1) (neg_ne_zero.2 one_ne_zero)))
    simp at h4
    exact Real.pi_ne_zero h4.symm
  have h2 : g 2 = 0 := by
    have h3 := key Complex.I (by simp)
    have h4 : (D.toFun Complex.I).2 ≠ 0 := D.fibre_ne_zero _
      ⟨by simp, fun i hi => by simpa using congrArg Complex.im hi⟩
    simpa [h0, h1, h4] using congrArg Prod.snd h3
  intro i
  fin_cases i
  exacts [h0, h1, h2]

end LinkDisc

namespace Cobordism.Disc

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} (D : C.Disc)

/-- **The velocities of the symmetries of the domain are independent.** -/
theorem linearIndependent_symmetryFields (hC : C.IsShort) :
    LinearIndependent ℝ ![C.target.scalingField D.puncture D.toFun,
      C.target.translationField D.puncture D.toFun] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have key : ∀ z : ℂ, 0 < z.im → fderivWithin ℝ D.toFun upperHalf z (a * z + b) = 0 :=
    fun z hz => by
      have hm : z ∈ puncturedHalf D.puncture := ⟨hz.le, fun i hi => by simp [hi] at hz⟩
      have hF := (C.isComplex_target hC).isInvertible (D.isDisc.fibre_ne_zero z hm)
      have h0 : ∀ V : ℂ → Phase, C.target.field D.puncture D.toFun V z =
          (C.target.frame (D.toFun z)).inverse (V z) := fun V => if_pos hm
      have h1 := congrFun hab z
      simp only [FramedTarget.scalingField, FramedTarget.translationField, Pi.add_apply,
        Pi.smul_apply, h0, ← map_smul, ← map_add, Pi.zero_apply] at h1
      rw [hF.inverse_apply_eq, map_zero] at h1
      simpa using h1
  have hc : ∀ γ γ' : ℝ → ℂ, (∀ t, 0 < (γ t).im) → (∀ t, HasDerivAt γ (γ' t) t) →
      (∀ t, ∃ c : ℝ, γ' t = c • (a * γ t + b)) → ¬Tendsto (fun t => ‖γ t‖) atTop atTop :=
    fun γ γ' h0 hγ hc hn => by
      have h1 : ∀ t, D.toFun (γ t) = D.toFun (γ 0) := fun t => by
        rw [D.isDisc.eq_scaleFibre_of_curve h0 hγ (c := 0) (fun s => ?_) t]
        · simp [scaleFibre]
        · obtain ⟨c, hc⟩ := hc s
          rw [hc, map_smul, key _ (h0 s), smul_zero, zero_smul]
      obtain ⟨R, hR⟩ := D.exists_lt_norm (σ := 1) (b := false) rfl D.isDisc.asymptotic_top
        ‖(cotangentLift C.map (D.toFun (γ 0))).2‖
      obtain ⟨t, ht⟩ := (hn.eventually_ge_atTop (Real.exp R)).exists
      have h2 := hR (Complex.log (γ t)) ⟨by
        rw [Complex.log_im, Complex.arg_nonneg_iff]
        exact (h0 t).le, Complex.log_im_le_pi _⟩ (by
          rwa [one_mul, Complex.log_re, Real.le_log_iff_exp_le ((Real.exp_pos R).trans_le ht)])
      rw [Complex.exp_log fun h => by simpa [h] using h0 t, Complex.ofReal_zero, zero_add,
        h1 t] at h2
      exact h2.false
  have ha : a = 0 := by
    by_contra ha
    refine hc (fun t => -(b / a : ℝ) + Real.exp t * Complex.I) (fun t => Real.exp t * Complex.I)
      (fun t => ?_) (fun t => ?_) (fun t => ⟨a⁻¹, ?_⟩) (tendsto_atTop_mono (fun t => ?_)
        Real.tendsto_exp_atTop)
    · simpa [Complex.exp_ofReal_re] using Real.exp_pos t
    · exact ((Real.hasDerivAt_exp t).ofReal_comp.mul_const _).const_add _
    · have h1 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
      rw [Complex.real_smul]
      push_cast
      field_simp
      ring
    · refine (le_of_eq ?_).trans (Complex.im_le_norm _)
      simp [Complex.exp_ofReal_re]
  refine ⟨ha, by_contra fun hb => ?_⟩
  refine hc (fun t => Complex.I + t) (fun t => 1) (fun t => ?_) (fun t => ?_)
    (fun t => ⟨b⁻¹, ?_⟩) (tendsto_atTop_mono (fun t => ?_) tendsto_id)
  · simp
  · exact (hasDerivAt_id t).ofReal_comp.const_add _
  · rw [ha, Complex.ofReal_zero, zero_mul, zero_add, Complex.real_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hb, Complex.ofReal_one]
  · refine (le_of_eq ?_).trans (Complex.re_le_norm _)
    simp

/-- **Symmetries of the discs of cobordisms.**  The velocities of scaling and of translation are
independent solutions of the linearised equation. -/
theorem isSolution_symmetryFields (hC : C.IsShort) (hJ₀ : IsCylindrical J₀)
    (hJ₁ : IsCylindrical J₁) (hp : ∀ s, K₀ 0 s ≠ p₀) :
    (∀ i, C.target.IsSolution D.puncture D.toFun (D.top.radial J₁)
      (![C.target.scalingField D.puncture D.toFun, C.target.translationField D.puncture D.toFun]
        i)) ∧
      LinearIndependent ℝ ![C.target.scalingField D.puncture D.toFun,
        C.target.translationField D.puncture D.toFun] := by
  refine ⟨fun i => ?_, D.linearIndependent_symmetryFields hC⟩
  fin_cases i
  · simpa [FramedTarget.scalingField] using D.isSolution_fderivWithin hC hJ₀ hJ₁ hp 0 1
  · simpa [FramedTarget.translationField] using D.isSolution_fderivWithin hC hJ₀ hJ₁ hp 1 0

end Cobordism.Disc

end KnotContact

end
