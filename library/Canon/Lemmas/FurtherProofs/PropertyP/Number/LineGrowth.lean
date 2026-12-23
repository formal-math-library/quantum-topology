/-
The growth of holomorphic sections of eigenlines on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.LineField
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The growth of sections of eigenlines

Let `s` be a function without zeros on the cylinder, with values in the quaternions, which is
holomorphic for a connection that decays exponentially at both ends.  The mean of `log ‖s‖ ^ 2` over
the circles is a convex function but for the connection.  So its value on the middle circle is not
much smaller than its limits at the ends.  Only the values of the connection are used, and not its
derivatives.

Let now `s` and `t` be holomorphic sections of the two eigenlines of an endomorphism.  Their
determinant is constant, so `‖s‖ * ‖t‖` is bounded by the endomorphism.  It follows that the right
limit of `s` is bounded by the left one and by the endomorphism on the middle circle.

## Main definitions

* `FurtherProofs.PropertyP.lineTurn`: the rotation of a section within its complex line.
* `FurtherProofs.PropertyP.lineDet`: the determinant of two quaternions.

## Main results

* `FurtherProofs.PropertyP.neg_sq_le_fderiv_lineTurn`: the curvature of a holomorphic line.
* `FurtherProofs.PropertyP.mul_log_le`: the mean of the logarithm over the middle circle.
* `FurtherProofs.PropertyP.IsLineSection.norm_le`: the right limit of a section.
-/

open Set Filter Topology MeasureTheory
open scoped Quaternion ContDiff RealInnerProductSpace
open Complex (I)

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### Quaternions as vectors of a complex plane -/

theorem coeComplex_I_mul_self : ((I : ℂ) : ℍ[ℝ]) * (I : ℂ) = -1 := by
  rw [← Quaternion.coeComplex_mul, Complex.I_mul_I]
  ext <;> simp

private theorem inner_mul_self_of_re_eq_zero {a : ℍ[ℝ]} (ha : a.re = 0) (p : ℍ[ℝ]) :
    ⟪a * p, p⟫ = 0 := by
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, ha]
  ring

theorem inner_mul_coeComplex_I (p q : ℍ[ℝ]) : ⟪p * (I : ℂ), q⟫ = -⟪p, q * (I : ℂ)⟫ := by
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
    Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex, Complex.I_re, Complex.I_im]
  ring

theorem norm_mul_coeComplex_I (p : ℍ[ℝ]) : ‖p * (I : ℂ)‖ = ‖p‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, inner_mul_coeComplex_I, mul_assoc, coeComplex_I_mul_self,
    mul_neg_one, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]

/-- An inequality of Bessel. -/
theorem inner_sq_add_inner_sq_le (p q : ℍ[ℝ]) :
    ⟪p, q⟫ ^ 2 + ⟪p, q * (I : ℂ)⟫ ^ 2 ≤ ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
  set w := ⟪p, q⟫ • q + ⟪p, q * (I : ℂ)⟫ • (q * (I : ℂ)) with hw
  have h0 : ⟪q, q * (I : ℂ)⟫ = 0 := by
    have h1 := inner_mul_coeComplex_I q q
    rw [real_inner_comm] at h1
    linarith
  have h1 : ⟪p, w⟫ = ⟪p, q⟫ ^ 2 + ⟪p, q * (I : ℂ)⟫ ^ 2 := by
    rw [hw, inner_add_right, inner_smul_right, inner_smul_right]
    ring
  have h2 : ‖w‖ ^ 2 = (⟪p, q⟫ ^ 2 + ⟪p, q * (I : ℂ)⟫ ^ 2) * ‖q‖ ^ 2 := by
    rw [hw, norm_add_sq_real, inner_smul_left, inner_smul_right, h0, norm_smul, norm_smul,
      norm_mul_coeComplex_I, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have h3 := real_inner_mul_inner_self_le p w
  rw [h1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h2] at h3
  rcases (add_nonneg (sq_nonneg ⟪p, q⟫) (sq_nonneg ⟪p, q * (I : ℂ)⟫)).eq_or_lt with h4 | h4
  · rw [← h4]
    positivity
  · exact le_of_mul_le_mul_left (by linarith) h4

/-! ### Sections without zeros -/

/-- The rotation of the section `s` within its complex line, along `e`. -/
def lineTurn (s : ℂ → ℍ[ℝ]) (e z : ℂ) : ℝ := ⟪fderiv ℝ s z e, s z * (I : ℂ)⟫ / ‖s z‖ ^ 2

variable {a b s : ℂ → ℍ[ℝ]} {z : ℂ}

private theorem fderiv_div_apply {f g : ℂ → ℝ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (h0 : g z ≠ 0) (v : ℂ) : fderiv ℝ (fun z => f z / g z) z v =
      fderiv ℝ f z v / g z - fderiv ℝ g z v * f z / g z ^ 2 := by
  have h1 := hf.hasFDerivAt.mul ((hasDerivAt_inv h0).comp_hasFDerivAt z hg.hasFDerivAt)
  simp only [div_eq_mul_inv]
  refine (congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h1.fderiv).trans ?_
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  ring

private theorem fderiv_norm_sq (hs : DifferentiableAt ℝ s z) (v : ℂ) :
    fderiv ℝ (fun z => ‖s z‖ ^ 2) z v = 2 * ⟪fderiv ℝ s z v, s z⟫ := by
  have h3 := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (hs.hasFDerivAt.inner ℝ hs.hasFDerivAt).fderiv
  simp only [real_inner_self_eq_norm_sq] at h3
  rw [h3]
  simp [real_inner_comm]
  ring

theorem contDiff_lineTurn (hs : ContDiff ℝ 2 s) (h0 : ∀ z, s z ≠ 0) (e : ℂ) :
    ContDiff ℝ 1 (lineTurn s e) :=
  (((hs.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).inner ℝ
    ((hs.of_le (by norm_num)).mul contDiff_const)).div ((hs.of_le (by norm_num)).norm_sq ℝ)
      fun z => pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 z))

/-- The derivative of the logarithm of the norm is the rotation in the other direction, but for the
connection. -/
theorem fderiv_log_norm_sq (ha : (a z).re = 0) (hs : DifferentiableAt ℝ s z) (h0 : s z ≠ 0)
    (hd : lineDbar a b s z = 0) : fderiv ℝ (fun z => Real.log (‖s z‖ ^ 2)) z 1 =
      2 * lineTurn s I z + 2 * (⟪b z * s z, s z * (I : ℂ)⟫ / ‖s z‖ ^ 2) := by
  have h1 : DifferentiableAt ℝ (fun z => ‖s z‖ ^ 2) z := hs.norm_sq ℝ
  have h3 : ⟪fderiv ℝ s z 1, s z⟫ =
      ⟪fderiv ℝ s z I, s z * (I : ℂ)⟫ + ⟪b z * s z, s z * (I : ℂ)⟫ := by
    have h4 := congrArg (fun q => ⟪q, s z⟫) hd
    simp only [lineDbar, add_mul, inner_add_left, inner_mul_self_of_re_eq_zero ha,
      inner_mul_coeComplex_I, inner_zero_left] at h4
    linarith
  rw [(h1.hasFDerivAt.log (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))).fderiv]
  simp only [smul_apply, smul_eq_mul, fderiv_norm_sq hs, h3, lineTurn]
  ring

/-- **The curvature of a holomorphic line** is bounded by the connection. -/
theorem neg_sq_le_fderiv_lineTurn (hs : ContDiff ℝ 2 s) (h0 : ∀ z, s z ≠ 0)
    (hd : lineDbar a b s z = 0) : -((‖a z‖ + ‖b z‖) ^ 2 / 2) ≤
      fderiv ℝ (lineTurn s I) z 1 - fderiv ℝ (lineTurn s 1) z I := by
  have d0 := hs.differentiable (by norm_num) z
  have d1 := (hs.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z
  have hn : ‖s z‖ ≠ 0 := norm_ne_zero_iff.2 (h0 z)
  have hN : ‖s z‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn
  have h1 : ∀ e v : ℂ, fderiv ℝ (lineTurn s e) z v =
      (⟪fderiv ℝ (fderiv ℝ s) z v e, s z * (I : ℂ)⟫ +
          ⟪fderiv ℝ s z e, fderiv ℝ s z v * (I : ℂ)⟫) / ‖s z‖ ^ 2 -
        2 * ⟪fderiv ℝ s z v, s z⟫ * ⟪fderiv ℝ s z e, s z * (I : ℂ)⟫ / (‖s z‖ ^ 2) ^ 2 := by
    intro e v
    have h2 := (d1.hasFDerivAt.clm_apply (hasFDerivAt_const e z)).inner ℝ
      (d0.hasFDerivAt.mul_const' ((I : ℂ) : ℍ[ℝ]))
    refine (fderiv_div_apply h2.differentiableAt (d0.norm_sq ℝ) hN v).trans ?_
    rw [fderiv_norm_sq d0, h2.fderiv]
    simp [add_comm]
  have h2 : fderiv ℝ (fderiv ℝ s) z 1 I = fderiv ℝ (fderiv ℝ s) z I 1 :=
    (hs.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  rw [h1, h1, h2]
  set X := fderiv ℝ s z 1
  set Y := fderiv ℝ s z I
  set f := a z * s z + b z * s z * (I : ℂ)
  have h3 : Y = (X + f) * (I : ℂ) := by
    have h4 : (X + f + Y * (I : ℂ)) * (I : ℂ) = 0 := by
      rw [← zero_mul ((I : ℂ) : ℍ[ℝ]), ← hd, lineDbar]
      congr 1
      simp only [f, X, Y, add_mul]
      abel
    rw [add_mul, mul_assoc Y, coeComplex_I_mul_self, mul_neg_one] at h4
    exact (add_neg_eq_zero.1 h4).symm
  have h4 : ‖f‖ ≤ (‖a z‖ + ‖b z‖) * ‖s z‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul_coeComplex_I, norm_mul, norm_mul]
    ring
  have h5 := inner_sq_add_inner_sq_le (X + (1 / 2 : ℝ) • f) (s z)
  rw [norm_add_sq_real, norm_smul, inner_smul_right, inner_add_left, inner_add_left,
    inner_smul_left, inner_smul_left] at h5
  have h6 : ⟪Y, X * (I : ℂ)⟫ = ‖X‖ ^ 2 + ⟪X, f⟫ := by
    rw [h3, inner_mul_coeComplex_I, mul_assoc, coeComplex_I_mul_self, mul_neg_one, inner_neg_right,
      neg_neg, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm]
  have h7 : ⟪X, Y * (I : ℂ)⟫ = -(‖X‖ ^ 2 + ⟪X, f⟫) := by
    rw [← h6, real_inner_comm, inner_mul_coeComplex_I]
  have h8 : ⟪Y, s z * (I : ℂ)⟫ = ⟪X, s z⟫ + ⟪f, s z⟫ := by
    rw [h3, inner_mul_coeComplex_I, mul_assoc, coeComplex_I_mul_self, mul_neg_one, inner_neg_right,
      neg_neg, inner_add_left]
  have h9 : ⟪Y, s z⟫ = -(⟪X, s z * (I : ℂ)⟫ + ⟪f, s z * (I : ℂ)⟫) := by
    rw [h3, inner_mul_coeComplex_I, inner_add_left]
  have h10 : ‖f‖ ^ 2 ≤ (‖a z‖ + ‖b z‖) ^ 2 * ‖s z‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h4 2
  rw [h6, h7, h8, h9]
  simp only [conj_trivial, Real.norm_eq_abs] at h5
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h5
  have hN0 : 0 < ‖s z‖ ^ 2 := by positivity
  generalize ⟪fderiv ℝ (fderiv ℝ s) z I 1, s z * (I : ℂ)⟫ = S
  generalize ‖s z‖ ^ 2 = N at *
  generalize ⟪X, s z⟫ = α at *
  generalize ⟪X, s z * (I : ℂ)⟫ = β at *
  generalize ⟪f, s z⟫ = φ at *
  generalize ⟪f, s z * (I : ℂ)⟫ = ψ at *
  generalize ⟪X, f⟫ = χ at *
  generalize ‖a z‖ + ‖b z‖ = c at *
  have h11 : (S + (‖X‖ ^ 2 + χ)) / N - 2 * α * (α + φ) / N ^ 2 -
      ((S + -(‖X‖ ^ 2 + χ)) / N - 2 * -(β + ψ) * β / N ^ 2) = -(c ^ 2 / 2) +
        (2 * ((‖X‖ ^ 2 + χ + ‖f‖ ^ 2 / 4) * N - ((α + φ / 2) ^ 2 + (β + ψ / 2) ^ 2)) +
          (φ ^ 2 + ψ ^ 2) / 2 + (c ^ 2 * N - ‖f‖ ^ 2) * N / 2) / N ^ 2 := by
    field_simp
    ring
  rw [h11, le_add_iff_nonneg_right]
  have h12 : 0 ≤ (c ^ 2 * N - ‖f‖ ^ 2) * N := mul_nonneg (by linarith) hN0.le
  refine div_nonneg ?_ (sq_nonneg N)
  nlinarith [sq_nonneg φ, sq_nonneg ψ]

/-! ### Means over the circles -/

/-- The derivative of the integrals over vertical segments. -/
theorem hasDerivAt_integral_vertical {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (T x : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ y in (0 : ℝ)..T, f (x + y * I))
      (∫ y in (0 : ℝ)..T, fderiv ℝ f (x + y * I) 1) x := by
  have hd : Continuous fun z => fderiv ℝ f z 1 :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc : ∀ x : ℝ, Continuous fun y : ℝ => (x : ℂ) + y * I := fun x => by fun_prop
  have hK : IsCompact ((fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) ''
      (Icc (x - 1) (x + 1) ×ˢ uIcc 0 T)) :=
    (isCompact_Icc.prod isCompact_uIcc).image (by fun_prop)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (x : ℝ) (y : ℝ) => f (x + y * I))
    (F' := fun (x : ℝ) (y : ℝ) => fderiv ℝ f (x + y * I) 1) (bound := fun _ => C)
    (Icc_mem_nhds (sub_one_lt x) (lt_add_one x))
    (.of_forall fun x => ((hf.continuous.comp (hc x)).aestronglyMeasurable))
    ((hf.continuous.comp (hc x)).intervalIntegrable _ _)
    ((hd.comp (hc x)).aestronglyMeasurable)
    (ae_of_all _ fun y hy x hx => hC _ ⟨(x, y), ⟨hx, uIoc_subset_uIcc hy⟩, rfl⟩)
    intervalIntegrable_const (ae_of_all _ fun y hy x hx => ?_)).2
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + y * I) 1 x :=
    (Complex.ofRealCLM.hasDerivAt (x := x)).add_const _
  exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt x h1

/-- A function `h` with a limit at the right end, whose derivative is the sum of a function `m`
which decreases slowly and of a small function `r`, is not much smaller than its limit. -/
theorem lim_le_add_of_hasDerivAt {h m m' r : ℝ → ℝ} {l c d δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hh : ∀ x, HasDerivAt h (m x + r x) x) (hm : ∀ x, HasDerivAt m (m' x) x)
    (hm' : ∀ x, 0 ≤ x → -(c * Real.exp (-δ * x)) ≤ m' x)
    (hr : ∀ x, 0 ≤ x → |r x| ≤ d * Real.exp (-ε * x)) (hl : Tendsto h atTop (𝓝 l)) :
    l ≤ h 0 + c / δ ^ 2 + d / ε := by
  have e1 : ∀ c δ x : ℝ,
      HasDerivAt (fun x => c * Real.exp (-δ * x)) (-δ * c * Real.exp (-δ * x)) x := fun c δ x =>
    (((hasDerivAt_id' x).const_mul (-δ)).exp.const_mul c).congr_deriv (by ring)
  have e2 : ∀ {δ : ℝ} (c : ℝ), 0 < δ → Tendsto (fun x : ℝ => c * Real.exp (-δ * x)) atTop (𝓝 0) :=
    fun c hδ => by simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul c
  have hδ' : -δ * (c / δ ^ 2) = -(c / δ) := by field_simp
  have hε' : -ε * (d / ε) = -d := by field_simp
  have h1 : MonotoneOn (fun x => m x - c / δ * Real.exp (-δ * x)) (Ici 0) := by
    have h2 := fun x => (hm x).sub (e1 (c / δ) δ x)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (h2 x).continuousAt.continuousWithinAt) (fun x _ => (h2 x).hasDerivWithinAt)
      fun x hx => ?_
    have h3 := hm' x (interior_subset hx)
    have h4 : -δ * (c / δ) = -c := by field_simp
    rw [h4]
    linarith
  have h2 : ∀ x, 0 ≤ x → m x - c / δ * Real.exp (-δ * x) ≤ 0 := fun x hx => by
    by_contra! h0
    set η := m x - c / δ * Real.exp (-δ * x)
    set g : ℝ → ℝ := fun y => h y + c / δ ^ 2 * Real.exp (-δ * y) - d / ε * Real.exp (-ε * y)
    have h3 := fun y => (((hh y).add (e1 (c / δ ^ 2) δ y)).sub (e1 (d / ε) ε y)).sub
      ((hasDerivAt_id' y).const_mul η)
    have h4 : MonotoneOn (fun y => g y - η * y) (Ici x) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici x)
        (fun y _ => (h3 y).continuousAt.continuousWithinAt) (fun y _ => (h3 y).hasDerivWithinAt)
        fun y hy => by
          have hy' := interior_subset hy
          have h5 := h1 hx (hx.trans hy') hy'
          have h6 := (abs_le.1 (hr y (hx.trans hy'))).1
          simp only [hδ', hε'] at h5 ⊢
          linarith
    have h5 : Tendsto g atTop (𝓝 l) := by
      simpa [g] using (hl.add (e2 (c / δ ^ 2) hδ)).sub (e2 (d / ε) hε)
    refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' _ ?_
      (tendsto_atTop_add_const_right _ (g x - η * x) (tendsto_id.const_mul_atTop h0))) l h5
    filter_upwards [eventually_ge_atTop x] with y hy
    have h7 := h4 self_mem_Ici hy hy
    simp only [id] at h7 ⊢
    linarith
  have h3 := fun y => ((hh y).add (e1 (c / δ ^ 2) δ y)).add (e1 (d / ε) ε y)
  have h4 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun x _ => (h3 x).continuousAt.continuousWithinAt) (fun x _ => (h3 x).hasDerivWithinAt)
    fun x hx => by
      have h5 := h2 x (interior_subset hx)
      have h6 := (abs_le.1 (hr x (interior_subset hx))).2
      rw [hδ', hε']
      linarith
  have h5 := le_of_tendsto ((hl.add (e2 (c / δ ^ 2) hδ)).add (e2 (d / ε) hε))
    ((eventually_ge_atTop 0).mono fun x hx => h4 self_mem_Ici hx hx)
  simpa using h5

variable {T C ε : ℝ}

/-- **The mean of the logarithm** over the middle circle is not much smaller than its limit at an
end of the cylinder. -/
theorem mul_log_le (hs2 : ContDiff ℝ 2 s) (h0 : ∀ z, s z ≠ 0) (hd : ∀ z, lineDbar a b s z = 0)
    (ha0 : ∀ z, (a z).re = 0) (hbc : Continuous b) (hT : 0 < T) (hε : 0 < ε)
    (ha : HasEnds C ε a 0 0) (hb : HasEnds C ε b 0 0) (hper : ∀ z, s (z + T * I) = s z) {δ r : ℝ}
    (hδ : |δ| = 1) (hr : 0 < r)
    (hs : Tendsto (fun z => ‖s z‖) (comap (fun z => δ * z.re) atTop) (𝓝 r)) :
    T * Real.log (r ^ 2) ≤ (∫ y in (0 : ℝ)..T, Real.log (‖s (y * I)‖ ^ 2)) +
      T * (C ^ 2 / ε ^ 2 + 2 * C / ε) := by
  have hn : ∀ z, ‖s z‖ ^ 2 ≠ 0 := fun z => pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 z))
  set f : ℂ → ℝ := fun z => Real.log (‖s z‖ ^ 2) with hf
  set g : ℂ → ℝ := fun z => 2 * (⟪b z * s z, s z * (I : ℂ)⟫ / ‖s z‖ ^ 2) with hg
  set F : ℂ → ℂ → ℝ := fun e z => 2 * lineTurn s e z with hF
  have hf2 : ContDiff ℝ 2 f := (hs2.norm_sq ℝ).log hn
  have hgc : Continuous g := continuous_const.mul (((hbc.mul hs2.continuous).inner
    (hs2.continuous.mul continuous_const)).div (hs2.continuous.norm.pow 2) hn)
  have hFd : ∀ e, ContDiff ℝ 1 (F e) := fun e => contDiff_const.mul (contDiff_lineTurn hs2 h0 e)
  have hFc : ∀ e v, Continuous fun z => fderiv ℝ (F e) z v := fun e v =>
    ((hFd e).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc : ∀ x : ℝ, Continuous fun y : ℝ => (x : ℂ) + y * I := fun x => by fun_prop
  have hre : ∀ x y : ℝ, ((x : ℂ) + y * I).re = x := by simp
  have ha' : ∀ z, ‖a z‖ ≤ C * Real.exp (-(ε * |z.re|)) := fun z => by simpa using ha z
  have hb' : ∀ z, ‖b z‖ ≤ C * Real.exp (-(ε * |z.re|)) := fun z => by simpa using hb z
  have h1 : ∀ x : ℝ, |∫ y in (0 : ℝ)..T, g (x + y * I)| ≤ 2 * T * C * Real.exp (-(ε * |x|)) :=
    fun x => by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := 2 * (C * Real.exp (-(ε * |x|)))) fun y _ => ?_).trans_eq ?_
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hb' (x + y * I)).trans_eq (by rw [hre]))
          two_pos.le)
        rw [hg, norm_mul, Real.norm_ofNat, norm_div, norm_pow, norm_norm]
        refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos (norm_pos_iff.2 (h0 _)) 2)).2
          ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans_eq ?_)) two_pos.le
        rw [norm_mul, norm_mul_coeComplex_I]
        ring
      · rw [sub_zero, abs_of_pos hT]
        ring
  have h2 : ∀ x : ℝ, -(4 * T * C ^ 2 * Real.exp (-(2 * ε * |x|))) ≤
      ∫ y in (0 : ℝ)..T, fderiv ℝ (F I) (x + y * I) 1 := fun x => by
    have h3 : ∫ y in (0 : ℝ)..T, fderiv ℝ (F 1) (x + y * I) I = 0 := by
      have h4 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => F 1 (x + y * I)) (fderiv ℝ (F 1) (x + y * I) I)
          y := fun y => by
        have h5 : HasDerivAt (fun y : ℝ => (x : ℂ) + y * I) I y := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
        exact ((hFd 1).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y h5
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h4 y)
        (((hFc 1 I).comp (hc x)).intervalIntegrable _ _)]
      have h5 := fderiv_comp_add_right (𝕜 := ℝ) (f := s) (x := (x : ℂ)) (T * I)
      rw [show (fun z => s (z + T * I)) = s from funext hper] at h5
      simp [hF, lineTurn, h5, hper]
    have h4 : ∀ e v, IntervalIntegrable (fun y : ℝ => fderiv ℝ (F e) (x + y * I) v) volume 0 T :=
      fun e v => ((hFc e v).comp (hc x)).intervalIntegrable _ _
    calc -(4 * T * C ^ 2 * Real.exp (-(2 * ε * |x|)))
        = ∫ y in (0 : ℝ)..T, -(2 * (C * Real.exp (-(ε * |x|)))) ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_pow, mul_pow, ← Real.exp_nat_mul]
          push_cast
          ring_nf
      _ ≤ ∫ y in (0 : ℝ)..T, (fderiv ℝ (F I) (x + y * I) 1 - fderiv ℝ (F 1) (x + y * I) I) := by
          refine intervalIntegral.integral_mono_on hT.le intervalIntegrable_const
            ((h4 I 1).sub (h4 1 I)) fun y _ => ?_
          have h5 := neg_sq_le_fderiv_lineTurn hs2 h0 (hd (x + y * I))
          have h6 : ∀ e v, fderiv ℝ (F e) (x + y * I) v =
              2 * fderiv ℝ (lineTurn s e) (x + y * I) v := fun e v => by
            rw [hF, (((contDiff_lineTurn hs2 h0 e).differentiable one_ne_zero
              _).hasFDerivAt.const_mul 2).fderiv]
            rfl
          have h7 := pow_le_pow_left₀ (by positivity)
            (add_le_add (ha' (x + y * I)) (hb' (x + y * I))) 2
          rw [hre, ← two_mul] at h7
          rw [h6, h6]
          linarith
      _ = _ := by rw [intervalIntegral.integral_sub (h4 I 1) (h4 1 I), h3, sub_zero]
  have hδ2 : δ * δ = 1 := by rw [← abs_mul_abs_self, hδ, one_mul]
  have h3 := lim_le_add_of_hasDerivAt (δ := 2 * ε) (by positivity) hε (l := T * Real.log (r ^ 2))
    (c := 4 * T * C ^ 2) (d := 2 * T * C) (h := fun x => ∫ y in (0 : ℝ)..T, f ((δ * x : ℝ) + y * I))
    (m := fun x => δ * ∫ y in (0 : ℝ)..T, F I ((δ * x : ℝ) + y * I))
    (r := fun x => δ * ∫ y in (0 : ℝ)..T, g ((δ * x : ℝ) + y * I)) (fun x => by
      refine ((hasDerivAt_integral_vertical (hf2.of_le (by norm_num)) T (δ * x)).comp x
        ((hasDerivAt_id' x).const_mul δ)).congr_deriv ?_
      have h4 : ∀ {u : ℂ → ℝ}, Continuous u →
          IntervalIntegrable (fun y : ℝ => u ((δ * x : ℝ) + y * I)) volume 0 T :=
        fun hu => (hu.comp (hc _)).intervalIntegrable _ _
      rw [← mul_add, ← intervalIntegral.integral_add (h4 (hFd I).continuous) (h4 hgc), mul_one,
        mul_comm]
      exact congrArg _ (intervalIntegral.integral_congr fun y _ =>
        fderiv_log_norm_sq (ha0 _) (hs2.differentiable (by norm_num) _) (h0 _) (hd _)))
    (fun x => ((hasDerivAt_integral_vertical (hFd I) T (δ * x)).comp x
      ((hasDerivAt_id' x).const_mul δ)).const_mul δ) (fun x hx => by
      have h4 := h2 (δ * x)
      rw [abs_mul, hδ, one_mul, abs_of_nonneg hx] at h4
      rwa [mul_one, mul_comm _ δ, ← mul_assoc, hδ2, one_mul, neg_mul])
    (fun x hx => by
      have h4 := h1 (δ * x)
      rw [abs_mul, hδ, one_mul, abs_of_nonneg hx] at h4
      rwa [abs_mul, hδ, one_mul, neg_mul]) ?_
  · have h4 : 4 * T * C ^ 2 / (2 * ε) ^ 2 + 2 * T * C / ε = T * (C ^ 2 / ε ^ 2 + 2 * C / ε) := by
      field_simp
      ring
    rw [add_assoc, h4] at h3
    simpa [hf] using h3
  · have h3 : Tendsto f (comap (fun z => δ * z.re) atTop) (𝓝 (Real.log (r ^ 2))) :=
      (hs.pow 2).log (pow_ne_zero 2 hr.ne')
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [eventually_comap.1 (Metric.tendsto_nhds.1 h3 (η / (2 * T)) (by positivity))]
      with x hx
    have h4 : ∀ y : ℝ, ‖f ((δ * x : ℝ) + y * I) - Real.log (r ^ 2)‖ ≤ η / (2 * T) := fun y => by
      rw [← dist_eq_norm]
      refine (hx _ ?_).le
      simp [← mul_assoc, hδ2]
    have h5 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (f := fun y : ℝ => f ((δ * x : ℝ) + y * I) - Real.log (r ^ 2)) fun y _ => h4 y
    have h6 : IntervalIntegrable (fun y : ℝ => f ((δ * x : ℝ) + y * I)) volume 0 T :=
      (hf2.continuous.comp (hc _)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h6 intervalIntegrable_const, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, abs_of_pos hT] at h5
    rw [dist_eq_norm]
    refine h5.trans_lt ?_
    rw [div_mul_eq_mul_div, mul_comm 2 T, mul_comm η T, mul_div_mul_left _ _ hT.ne']
    exact half_lt_self hη

/-! ### The determinant of two sections -/

/-- The second component of a quaternion as a vector of a complex plane. -/
def secondPart : ℍ[ℝ] →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun q => ⟨q.imJ, -q.imK⟩
    map_add' := fun p q => Complex.ext (by simp) (by simp [add_comm])
    map_smul' := fun c q => Complex.ext (by simp) (by simp) }

theorem secondPart_apply (q : ℍ[ℝ]) : secondPart q = ⟨q.imJ, -q.imK⟩ := rfl

/-- The determinant of two vectors of the complex plane of the quaternions. -/
def lineDet (p q : ℍ[ℝ]) : ℂ := secondPart (star p * q)

theorem secondPart_mul_I (q : ℍ[ℝ]) : secondPart (q * (I : ℂ)) = I * secondPart q := by
  apply Complex.ext <;> simp [secondPart_apply]

theorem secondPart_star_I_mul (q : ℍ[ℝ]) :
    secondPart (star ((I : ℂ) : ℍ[ℝ]) * q) = I * secondPart q := by
  apply Complex.ext <;> simp [secondPart_apply]

theorem norm_secondPart_sq (q : ℍ[ℝ]) : ‖secondPart q‖ ^ 2 = q.imJ ^ 2 + q.imK ^ 2 := by
  rw [secondPart_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
  ring

theorem norm_sq_eq_components (q : ℍ[ℝ]) :
    ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

theorem norm_lineDet_le (p q : ℍ[ℝ]) : ‖lineDet p q‖ ≤ ‖p‖ * ‖q‖ := by
  rw [← norm_star p, ← norm_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), lineDet,
    norm_secondPart_sq, norm_sq_eq_components]
  nlinarith [sq_nonneg (star p * q).re, sq_nonneg (star p * q).imI]

/-- **The angle between the eigenlines** is bounded below by the endomorphism. -/
theorem norm_mul_norm_le_of_lineEnd {x y p q : ℍ[ℝ]} (hp : lineEnd x y p = p * (I : ℂ))
    (hq : lineEnd (-x) (-y) q = q * (I : ℂ)) :
    ‖p‖ * ‖q‖ ≤ (1 + (‖x‖ + ‖y‖)) / 2 * ‖lineDet q p‖ := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [lineDet]
  have hI : ‖((I : ℂ) : ℍ[ℝ])‖ = 1 := by
    simpa using norm_mul_coeComplex_I 1
  set α : ℂ := ⟨(star q * p).re, (star q * p).imI⟩
  set w := ‖q‖ ^ 2 • p - q * (α : ℂ) with hw
  have hαI : (α : ℍ[ℝ]) * (I : ℂ) = (I : ℂ) * (α : ℍ[ℝ]) := by
    rw [← Quaternion.coeComplex_mul, mul_comm, Quaternion.coeComplex_mul]
  have h1 : x * q + y * q * (I : ℂ) = -(q * (I : ℂ)) := by
    rw [← hq, lineEnd]
    noncomm_ring
  have h2 : w - lineEnd x y w * (I : ℂ) = (2 : ℝ) • ‖q‖ ^ 2 • p := by
    have h3 : lineEnd x y w = ‖q‖ ^ 2 • lineEnd x y p - (x * q + y * q * (I : ℂ)) * α := by
      rw [hw, lineEnd, lineEnd, mul_sub, mul_sub, sub_mul, mul_smul_comm, mul_smul_comm,
        smul_mul_assoc, smul_add, add_mul, ← mul_assoc x, ← mul_assoc y,
        mul_assoc (y * q) (α : ℍ[ℝ]), hαI, ← mul_assoc (y * q)]
      abel
    rw [h3, hp, h1, hw, sub_mul, smul_mul_assoc, mul_assoc p, coeComplex_I_mul_self, neg_mul,
      neg_mul, mul_assoc q, ← hαI, mul_assoc q, mul_assoc (α : ℍ[ℝ]), coeComplex_I_mul_self,
      two_smul]
    simp only [mul_neg, mul_one, smul_neg]
    abel
  have h3 : ‖w‖ = ‖q‖ * ‖lineDet q p‖ := by
    have h4 : star q * w = ‖q‖ ^ 2 • (star q * p - (α : ℍ[ℝ])) := by
      have h5 : star q * q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
        rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
      rw [hw, mul_sub, mul_smul_comm, ← mul_assoc, h5, smul_sub, Quaternion.coe_mul_eq_smul]
    have h5 : ‖star q * p - (α : ℍ[ℝ])‖ = ‖lineDet q p‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [norm_sq_eq_components, lineDet, norm_secondPart_sq]
      simp [α]
    have h6 := congrArg norm h4
    rw [norm_mul, norm_star, norm_smul, h5, Real.norm_of_nonneg (by positivity), sq,
      mul_assoc] at h6
    exact mul_left_cancel₀ (norm_ne_zero_iff.2 hq0) h6
  have h4 : 2 * (‖q‖ ^ 2 * ‖p‖) ≤ (1 + (‖x‖ + ‖y‖)) * ‖w‖ := by
    have h5 := congrArg norm h2
    rw [norm_smul, norm_smul, Real.norm_ofNat, Real.norm_of_nonneg (by positivity)] at h5
    rw [← h5]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hI, mul_one, add_mul, one_mul]
    gcongr
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, norm_mul, hI]
    ring
  rw [h3] at h4
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 hq0)
  nlinarith

/-- The determinant of two holomorphic functions is holomorphic. -/
theorem differentiable_lineDet {t : ℂ → ℍ[ℝ]} (ht : Differentiable ℝ t) (hs : Differentiable ℝ s)
    (ha : ∀ z, (a z).re = 0) (hb : ∀ z, (b z).re = 0) (ht' : ∀ z, lineDbar a b t z = 0)
    (hs' : ∀ z, lineDbar a b s z = 0) : Differentiable ℂ fun z => lineDet (t z) (s z) := fun z => by
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s a => by rw [star_trivial s]; exact Quaternion.star_smul s a⟩
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨?_, ?_⟩
  · exact secondPart.differentiableAt.comp z ((ht z).star.mul (hs z))
  have h1 : ∀ e, fderiv ℝ (fun z => lineDet (t z) (s z)) z e =
      secondPart (star (t z) * fderiv ℝ s z e + star (fderiv ℝ t z e) * s z) := fun e =>
    congrArg (fun L : ℂ →L[ℝ] ℂ => L e)
      (secondPart.hasFDerivAt.comp z ((ht z).hasFDerivAt.star.mul' (hs z).hasFDerivAt)).fderiv
  have h2 : ∀ {s : ℂ → ℍ[ℝ]}, lineDbar a b s z = 0 →
      fderiv ℝ s z I = (fderiv ℝ s z 1 + a z * s z) * (I : ℂ) - b z * s z := fun {s} h => by
    have h3 : (fderiv ℝ s z 1 + a z * s z + (fderiv ℝ s z I + b z * s z) * (I : ℂ)) * (I : ℂ) =
        0 := by rw [show _ + _ = (0 : ℍ[ℝ]) from h, zero_mul]
    rw [add_mul, mul_assoc (fderiv ℝ s z I + _), coeComplex_I_mul_self, mul_neg_one] at h3
    rw [add_neg_eq_zero.1 h3, add_sub_cancel_right]
  have h3 : star (a z) = -a z := Quaternion.star_eq_neg.2 (ha z)
  have h4 : star (b z) = -b z := Quaternion.star_eq_neg.2 (hb z)
  have h5 : star (t z) * fderiv ℝ s z I + star (fderiv ℝ t z I) * s z =
      (star (t z) * fderiv ℝ s z 1 + star (t z) * a z * s z) * (I : ℂ) +
        star ((I : ℂ) : ℍ[ℝ]) * (star (fderiv ℝ t z 1) * s z - star (t z) * a z * s z) := by
    rw [h2 (ht' z), h2 (hs' z), star_sub, star_mul, star_add, star_mul, star_mul, h3, h4]
    noncomm_ring
  rw [h1, h1, h5, map_add, secondPart_mul_I, secondPart_star_I_mul, ← mul_add, ← map_add,
    smul_eq_mul]
  congr 2
  abel

/-- A function on the cylinder with limits at both ends is bounded. -/
theorem isBounded_range_of_tendsto {f : ℂ → ℂ} (hf : Continuous f) (hp : ∀ z, f (z + 2 * I) = f z)
    {c d : ℂ} (hc : Tendsto f (comap Complex.re atBot) (𝓝 c))
    (hd : Tendsto f (comap Complex.re atTop) (𝓝 d)) : Bornology.IsBounded (range f) := by
  obtain ⟨r, hr⟩ := eventually_atBot.1 (eventually_comap.1
    (hc.norm.eventually_lt_const (lt_add_one _)))
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_comap.1
    (hd.norm.eventually_lt_const (lt_add_one _)))
  obtain ⟨M, hM⟩ := (isCompact_Icc.reProdIm (isCompact_Icc (a := (0 : ℝ)) (b := 2))
    (s := Icc r R)).exists_bound_of_continuousOn hf.continuousOn
  refine isBounded_iff_forall_norm_le.2 ⟨max M (max (‖c‖ + 1) (‖d‖ + 1)), ?_⟩
  rintro _ ⟨z, rfl⟩
  rcases le_total z.re r with h1 | h1
  · exact (hr _ h1 z rfl).le.trans ((le_max_left _ _).trans (le_max_right _ _))
  rcases le_total R z.re with h2 | h2
  · exact (hR _ h2 z rfl).le.trans ((le_max_right _ _).trans (le_max_right _ _))
  have h3 := (show Function.Periodic f (2 * I) from hp).sub_zsmul_eq (x := z) ⌊z.im / 2⌋
  rw [← h3]
  refine (hM _ ⟨⟨?_, ?_⟩, ?_, ?_⟩).trans (le_max_left _ _)
  · simpa using h1
  · simpa using h2
  · have := Int.floor_le (z.im / 2)
    simp
    linarith
  · have := Int.lt_floor_add_one (z.im / 2)
    simp
    linarith

namespace IsLineSection

variable {x y x' y' t : ℂ → ℍ[ℝ]} {v w v' w' : ℍ[ℝ]}

theorem tendsto_right_zero (h : IsLineSection a b x y 0 s v w) :
    Tendsto s (comap Complex.re atTop) (𝓝 w) := by
  refine h.tendsto_right.congr fun z => ?_
  simp

/-- The determinant of two sections is constant. -/
theorem lineDet_eq (h : IsLineSection a b x y 0 s v w) (h' : IsLineSection a b x' y' 0 t v' w')
    (ha : ∀ z, (a z).re = 0) (hb : ∀ z, (b z).re = 0) (z : ℂ) :
    lineDet (t z) (s z) = lineDet v' v := by
  have h1 := differentiable_lineDet (h'.contDiff.differentiable (by simp))
    (h.contDiff.differentiable (by simp)) ha hb h'.lineDbar_eq h.lineDbar_eq
  have h2 : Continuous fun p : ℍ[ℝ] × ℍ[ℝ] => lineDet p.1 p.2 :=
    secondPart.continuous.comp (continuous_fst.star.mul continuous_snd)
  have h3 := (h2.tendsto (v', v)).comp (h'.tendsto_left.prodMk_nhds h.tendsto_left)
  have h4 := (h2.tendsto (w', w)).comp (h'.tendsto_right_zero.prodMk_nhds h.tendsto_right_zero)
  have h5 := isBounded_range_of_tendsto h1.continuous (fun z => by rw [h.add, h'.add]) h3 h4
  have : (comap Complex.re atBot).NeBot := Filter.atBot_neBot.comap_of_surj Complex.re_surjective
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun z' => ?_) h3
  exact h1.apply_eq_apply_of_bounded h5 z z'

/-- **The growth of a section.** -/
theorem norm_le (hf : IsLineField a b x y) (h : IsLineSection a b x y 0 s v w)
    (h' : IsLineSection a b (-x) (-y) 0 t v' w') (hε : 0 < ε)
    (ha : HasEnds C ε a 0 0) (hb : HasEnds C ε b 0 0) {X : ℝ}
    (hX : ∀ r : ℝ, ‖x (r * I)‖ + ‖y (r * I)‖ ≤ X) :
    ‖w‖ ≤ (1 + X) / 2 * Real.exp (C ^ 2 / ε ^ 2 + 2 * C / ε) * ‖v‖ := by
  have hX0 : 0 ≤ X := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hX 0)
  rcases eq_or_ne w 0 with rfl | hw
  · rw [norm_zero]
    positivity
  set D := (1 + X) / 2 * ‖lineDet v' v‖ with hD
  have hst : ∀ r : ℝ, ‖s (r * I)‖ * ‖t (r * I)‖ ≤ D := fun r => by
    refine (norm_mul_norm_le_of_lineEnd (h.lineEnd_eq _) (h'.lineEnd_eq _)).trans ?_
    rw [h.lineDet_eq h' (fun z => (hf.re_eq z).1) (fun z => (hf.re_eq z).2.1)]
    exact mul_le_mul_of_nonneg_right (by linarith [hX r]) (norm_nonneg _)
  have hp : ∀ r : ℝ, 0 < ‖s (r * I)‖ ∧ 0 < ‖t (r * I)‖ := fun r =>
    ⟨norm_pos_iff.2 (h.ne_zero _), norm_pos_iff.2 (h'.ne_zero _)⟩
  have hD0 : 0 < D := (mul_pos (hp 0).1 (hp 0).2).trans_le (hst 0)
  have hv' : 0 < ‖v'‖ := norm_pos_iff.2 fun h0 => by
    rw [hD, h0, lineDet, star_zero, zero_mul, map_zero, norm_zero, mul_zero] at hD0
    exact hD0.false
  have hm := fun {s x y v w δ r} (h : IsLineSection a b x y 0 s v w) =>
    mul_log_le (δ := δ) (r := r) (T := 2) (contDiff_infty.1 h.contDiff 2) h.ne_zero h.lineDbar_eq
      (fun z => (hf.re_eq z).1) hf.contDiff.2.1.continuous two_pos hε ha hb
      (fun z => by exact_mod_cast h.add z)
  have e1 := hm h (δ := 1) (by simp) (norm_pos_iff.2 hw) (by simpa using h.tendsto_right_zero.norm)
  have e2 := hm h' (δ := -1) (by simp) hv' (by
    rw [show (fun z : ℂ => -1 * z.re) = Neg.neg ∘ Complex.re from funext fun z => neg_one_mul _,
      ← comap_comap, comap_neg_atTop]
    exact h'.tendsto_left.norm)
  have hi : ∀ {f : ℂ → ℍ[ℝ]}, Continuous f → (∀ z, f z ≠ 0) →
      IntervalIntegrable (fun r : ℝ => Real.log (‖f (r * I)‖ ^ 2)) volume 0 2 := fun hc h0 =>
    (Continuous.log ((hc.comp (by fun_prop)).norm.pow 2)
      fun r => pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 _))).intervalIntegrable _ _
  have e3 : (∫ r in (0 : ℝ)..2, Real.log (‖s (r * I)‖ ^ 2)) +
      ∫ r in (0 : ℝ)..2, Real.log (‖t (r * I)‖ ^ 2) ≤ 2 * Real.log (D ^ 2) := by
    rw [← intervalIntegral.integral_add (hi h.contDiff.continuous h.ne_zero)
      (hi h'.contDiff.continuous h'.ne_zero)]
    refine (intervalIntegral.integral_mono_on (g := fun _ => Real.log (D ^ 2)) two_pos.le
      ((hi h.contDiff.continuous h.ne_zero).add (hi h'.contDiff.continuous h'.ne_zero))
      intervalIntegrable_const fun r _ => ?_).trans_eq (by simp)
    rw [← Real.log_mul (pow_pos (hp r).1 2).ne' (pow_pos (hp r).2 2).ne', ← mul_pow]
    exact Real.log_le_log (pow_pos (mul_pos (hp r).1 (hp r).2) 2)
      (pow_le_pow_left₀ (mul_pos (hp r).1 (hp r).2).le (hst r) 2)
  rw [Real.log_pow] at e1 e2 e3
  have e4 : Real.log (‖w‖ * ‖v'‖) ≤ Real.log (D * Real.exp (C ^ 2 / ε ^ 2 + 2 * C / ε)) := by
    rw [Real.log_mul (norm_ne_zero_iff.2 hw) hv'.ne', Real.log_mul hD0.ne' (Real.exp_pos _).ne',
      Real.log_exp]
    push_cast at e1 e2 e3
    linarith
  have e5 := (Real.log_le_log_iff (mul_pos (norm_pos_iff.2 hw) hv') (by positivity)).1 e4
  refine le_of_mul_le_mul_right (e5.trans ?_) hv'
  have e6 := norm_lineDet_le v' v
  rw [hD]
  calc (1 + X) / 2 * ‖lineDet v' v‖ * Real.exp (C ^ 2 / ε ^ 2 + 2 * C / ε)
      ≤ (1 + X) / 2 * (‖v'‖ * ‖v‖) * Real.exp (C ^ 2 / ε ^ 2 + 2 * C / ε) := by gcongr
    _ = _ := by ring

end IsLineSection

end FurtherProofs.PropertyP
