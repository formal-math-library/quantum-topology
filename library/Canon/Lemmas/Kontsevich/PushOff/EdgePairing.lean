/-
The Gauss double integral of a string of a string link and its push-off in terms of the edges of a
string picture.
-/
import Canon.Lemmas.Analysis.GaussLinking.CloseUpPairing
import Canon.Lemmas.Analysis.GaussLinking.Stretch
import Canon.Lemmas.Kontsevich.PushOff.Clamp
import Canon.Lemmas.Kontsevich.PushOff.Points

/-!
# Integrals over a string by heights

An integral over the parameters of a string is the sum over the edges of the string of integrals
over their heights. For two curves with the heights of the string this turns the Gauss double
integral into a sum over the pairs of edges. Its limit for stretched heights is the signed sum of
the integrals of the imaginary part of `d(z - w) / (z - w)` over the common heights of two edges.

## Main results

* `Kontsevich.PushOff.integral_eq_sum_edges`: the integral of a function over a string.
* `Kontsevich.PushOff.tendsto_arcPairing_stringCurve`: the limit of the Gauss double integral.
-/

noncomputable section

namespace Kontsevich.PushOff

open Milnor Milnor.StringPicture Set Filter Topology MeasureTheory

variable {m : ℕ} {M : StringPicture m} {T : TangleB m 0} {a b : Fin M.c → ℝ}

/-- The open arc of an edge is the image of its open interval of heights. -/
theorem image_edgeParam (hP : M.PresentsBy T a b) (e : Fin M.c) :
    edgeParam M T a b e '' Ioo (M.lo e) (M.hi e) = Ioo (a e) (b e) := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact hP.edgeParam_mem ht
  · exact fun hx => ⟨_, hP.alive_arcHeight hx, hP.edgeParam_arcHeight hx⟩

/-- The integral of a function over the parameters of a string, as a sum of integrals over the
heights of the edges. -/
theorem integral_eq_sum_edges (hP : M.PresentsBy T a b) (hmono : Monotone M.strand)
    (hsurj : Function.Surjective M.strand) (i : Fin m) {g : ℝ → ℝ} (hg : IntegrableOn g (Icc 0 1)) :
    ∫ s in (0 : ℝ)..1, g s = ∑ e with M.strand e = i, ∫ t in Icc (M.lo e) (M.hi e),
      |(deriv (T.arcHeight (M.strand e)) (edgeParam M T a b e t))⁻¹| *
        g (edgeParam M T a b e t) := by
  have h1 : ∀ e, ∫ t in Icc (M.lo e) (M.hi e),
      |(deriv (T.arcHeight (M.strand e)) (edgeParam M T a b e t))⁻¹| * g (edgeParam M T a b e t) =
      ∫ s in Ioo (a e) (b e), g s := fun e => by
    rw [integral_Icc_eq_integral_Ioo, ← image_edgeParam hP e]
    refine (integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t ht => (hasDerivAt_edgeParam hP ht).hasDerivWithinAt) ?_ g).symm
    exact fun t ht t' ht' h => by
      rw [← hP.arcHeight_edgeParam ht, h, hP.arcHeight_edgeParam ht']
  simp only [h1]
  have hsub : ∀ e, Ioo (a e) (b e) ⊆ Ioc (0 : ℝ) 1 := fun e x hx =>
    ⟨(hP.mem e).1.trans_lt hx.1, hx.2.le.trans (hP.mem e).2.2⟩
  rw [← integral_biUnion_finset _ (fun e _ => measurableSet_Ioo) (fun e he f hf hef => ?_)
    fun e _ => hg.mono_set ((hsub e).trans Ioc_subset_Icc_self),
    intervalIntegral.integral_of_le zero_le_one]
  · refine setIntegral_congr_set (eventuallyEq_set.2 ?_)
    filter_upwards [Measure.ae_ne volume 1, (finite_range b).countable.ae_notMem volume]
      with x hx1 hxb
    constructor
    · intro hx
      obtain ⟨e, he, h | ⟨-, h⟩⟩ := hP.exists_mem_Ioo_or_tip hsurj i
        (⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩ : x ∈ Ioo (0 : ℝ) 1)
      · exact mem_iUnion₂.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩, h⟩
      · exact absurd ⟨e, h.symm⟩ hxb
    · intro hx
      obtain ⟨e, -, h⟩ := mem_iUnion₂.1 hx
      exact hsub e h
  · rw [Function.onFun, Set.disjoint_left]
    have he' := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2
    have hf' := (Finset.mem_filter.1 (Finset.mem_coe.1 hf)).2
    exact fun x hx hy => hef (hP.eq_of_mem_Ioo hmono (he'.trans hf'.symm) hx hy)

/-- The sign of an edge as a real number: `1` if it is ascending, `-1` if it is descending. -/
def edgeSign (M : StringPicture m) (e : Fin M.c) : ℝ := if M.up e then 1 else -1

theorem ofReal_edgeSign (e : Fin M.c) : (edgeSign M e : ℂ) = M.dir e := by
  rw [edgeSign, StringPicture.dir]
  split_ifs <;> simp

theorem edgeSign_mul_self (e : Fin M.c) : edgeSign M e * edgeSign M e = 1 := by
  rw [edgeSign]
  split_ifs <;> norm_num

/-- The curve of space over the plane curve `ζ` with `S` times the heights of the string `i`. -/
def stringCurve (T : TangleB m 0) (i : Fin m) (ζ : ℝ → ℂ) (S s : ℝ) : ℝ × ℝ × ℝ :=
  ((ζ s).re, (ζ s).im, S * T.arcHeight i s)

/-- The slope of the plane curve `ζ` at the point of height `t` of the edge `e`. -/
def edgeSlope (M : StringPicture m) (T : TangleB m 0) (a b : Fin M.c → ℝ) (ζ : ℝ → ℂ) (e : Fin M.c)
    (t : ℝ) : ℂ :=
  deriv ζ (edgeParam M T a b e t) / deriv (T.arcHeight (M.strand e)) (edgeParam M T a b e t)

theorem abs_inv_deriv_arcHeight (hP : M.PresentsBy T a b) {e : Fin M.c} {t : ℝ}
    (ht : M.Alive e t) : |(deriv (T.arcHeight (M.strand e)) (edgeParam M T a b e t))⁻¹| =
      edgeSign M e * (deriv (T.arcHeight (M.strand e)) (edgeParam M T a b e t))⁻¹ := by
  rw [edgeSign]
  by_cases he : M.up e = true
  · rw [if_pos he, one_mul,
      abs_of_pos (inv_pos.2 (hP.deriv_arcHeight_pos he (hP.edgeParam_mem ht)))]
  · rw [if_neg he, neg_one_mul, abs_of_neg (inv_lt_zero.2
      (hP.deriv_arcHeight_neg (Bool.eq_false_of_not_eq_true he) (hP.edgeParam_mem ht)))]

/-- The slope of a continuously differentiable plane curve is an integrable function of the height
of an edge. -/
theorem integrableOn_edgeSlope (hP : M.PresentsBy T a b) {ζ : ℝ → ℂ} (hζ : ContDiff ℝ 1 ζ)
    (e : Fin M.c) : IntegrableOn (edgeSlope M T a b ζ e) (Icc (M.lo e) (M.hi e)) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  have h1 : IntegrableOn (deriv ζ) (Ioo (a e) (b e)) :=
    ((hζ.continuous_deriv le_rfl).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  rw [← image_edgeParam hP e, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t ht => (hasDerivAt_edgeParam hP ht).hasDerivWithinAt) fun t ht t' ht' h => by
      rw [← hP.arcHeight_edgeParam ht, h, hP.arcHeight_edgeParam ht']] at h1
  refine IntegrableOn.congr_fun (Integrable.smul (edgeSign M e) h1) (fun t ht => ?_)
    measurableSet_Ioo
  rw [Pi.smul_apply, abs_inv_deriv_arcHeight hP ht, smul_smul, ← mul_assoc, edgeSign_mul_self,
    one_mul, Complex.real_smul, Complex.ofReal_inv, ← div_eq_inv_mul, edgeSlope]

theorem contDiff_stringCurve (T : TangleB m 0) (i : Fin m) {ζ : ℝ → ℂ} (hζ : ContDiff ℝ 1 ζ)
    (S : ℝ) : ContDiff ℝ 1 (stringCurve T i ζ S) :=
  (Complex.reCLM.contDiff.comp hζ).prodMk ((Complex.imCLM.contDiff.comp hζ).prodMk
    (contDiff_const.mul (contDiff_infty.1 (TangleB.contDiff_arcHeight T i) 1)))

theorem deriv_stringCurve (T : TangleB m 0) (i : Fin m) {ζ : ℝ → ℂ} (hζ : ContDiff ℝ 1 ζ)
    (S s : ℝ) : deriv (stringCurve T i ζ S) s =
      ((deriv ζ s).re, (deriv ζ s).im, S * deriv (T.arcHeight i) s) := by
  have h1 := (hζ.differentiable one_ne_zero s).hasDerivAt
  have h2 := ((contDiff_infty.1 (TangleB.contDiff_arcHeight T i) 1).differentiable one_ne_zero
    s).hasDerivAt
  exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h1).prodMk
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h1).prodMk (h2.const_mul S))).deriv

/-- The velocity of a curve over a string at the point of an edge, in terms of the slope. -/
theorem smul_deriv_stringCurve (hP : M.PresentsBy T a b) {ζ : ℝ → ℂ} (hζ : ContDiff ℝ 1 ζ) (S : ℝ)
    {i : Fin m} {e : Fin M.c} (he : M.strand e = i) {t : ℝ} (ht : M.Alive e t) :
    (deriv (T.arcHeight (M.strand e)) (edgeParam M T a b e t))⁻¹ •
        deriv (stringCurve T i ζ S) (edgeParam M T a b e t) =
      ((edgeSlope M T a b ζ e t).re, (edgeSlope M T a b ζ e t).im, S) := by
  subst he
  have h0 := hP.deriv_ne e _ (hP.edgeParam_mem ht)
  have h1 : edgeSlope M T a b ζ e t = (deriv (T.arcHeight (M.strand e)) (edgeParam M T a b e t))⁻¹ •
      deriv ζ (edgeParam M T a b e t) := by
    rw [Complex.real_smul, Complex.ofReal_inv, ← div_eq_inv_mul, edgeSlope]
  rw [deriv_stringCurve T _ hζ, h1, Complex.smul_re, Complex.smul_im]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [Prod.smul_snd, smul_eq_mul]
  field_simp

theorem stringCurve_edgeParam (hP : M.PresentsBy T a b) (ζ : ℝ → ℂ) (S : ℝ) {i : Fin m}
    {e : Fin M.c} (he : M.strand e = i) {t : ℝ} (ht : M.Alive e t) :
    stringCurve T i ζ S (edgeParam M T a b e t) =
      ((ζ (edgeClamp M T a b e t)).re, (ζ (edgeClamp M T a b e t)).im, S * t) := by
  subst he
  rw [stringCurve, hP.arcHeight_edgeParam ht, edgeClamp_of_alive ht]

theorem stringCurve_ne {i : Fin m} {ζ ξ : ℝ → ℂ} (hne : ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ t ∈ Icc (0 : ℝ) 1, T.arcHeight i s = T.arcHeight i t → ζ s ≠ ξ t) {S : ℝ} (hS : 1 ≤ S) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, stringCurve T i ζ S s ≠ stringCurve T i ξ S t :=
  fun s hs t ht h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
    have h3 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
    exact hne s hs t ht (mul_left_cancel₀ (one_pos.trans_le hS).ne' h3) (Complex.ext h1 h2)

/-- The Gauss integral along a curve over a string, for a fixed point and a fixed vector, as a sum
of integrals over the heights of the edges. -/
theorem integral_gaussIntegrand_stringCurve (hP : M.PresentsBy T a b) (hmono : Monotone M.strand)
    (hsurj : Function.Surjective M.strand) (i : Fin m) {ξ : ℝ → ℂ} (hξ : ContDiff ℝ 1 ξ)
    (p : ℝ × ℝ × ℝ) (x : ℂ) {u S : ℝ}
    (hne : ∀ v ∈ Icc (0 : ℝ) 1, (x.re, x.im, S * u) ≠ stringCurve T i ξ S v) :
    ∫ v in (0 : ℝ)..1, GaussLinking.gaussIntegrand p (deriv (stringCurve T i ξ S) v)
        ((x.re, x.im, S * u) - stringCurve T i ξ S v) =
      ∑ f with M.strand f = i, edgeSign M f * ∫ v in Icc (M.lo f) (M.hi f),
        GaussLinking.gaussIntegrand p
          ((edgeSlope M T a b ξ f v).re, (edgeSlope M T a b ξ f v).im, S)
          ((x - ξ (edgeClamp M T a b f v)).re, (x - ξ (edgeClamp M T a b f v)).im,
            S * (u - v)) := by
  have hd := contDiff_stringCurve T i hξ S
  have hg : ContinuousOn (fun v => GaussLinking.gaussIntegrand p (deriv (stringCurve T i ξ S) v)
      ((x.re, x.im, S * u) - stringCurve T i ξ S v)) (Icc 0 1) := by
    have h2 := hd.continuous_deriv le_rfl
    have h3 := hd.continuous
    exact GaussLinking.continuousOn_gaussIntegrand.comp (by fun_prop : Continuous fun v =>
      (p, deriv (stringCurve T i ξ S) v, (x.re, x.im, S * u) - stringCurve T i ξ S v)).continuousOn
      fun v hv => sub_ne_zero.2 (hne v hv)
  rw [integral_eq_sum_edges hP hmono hsurj i (hg.integrableOn_compact isCompact_Icc)]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hfi := (Finset.mem_filter.1 hf).2
  rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have h4 : ((x.re, x.im, S * u) : ℝ × ℝ × ℝ) -
      ((ξ (edgeClamp M T a b f v)).re, (ξ (edgeClamp M T a b f v)).im, S * v) =
      ((x - ξ (edgeClamp M T a b f v)).re, (x - ξ (edgeClamp M T a b f v)).im, S * (u - v)) := by
    simp [mul_sub]
  rw [← smul_deriv_stringCurve hP hξ S hfi hv, GaussLinking.gaussIntegrand_smul_right,
    abs_inv_deriv_arcHeight hP hv, stringCurve_edgeParam hP ξ S hfi hv, h4, mul_assoc]

/-- The Gauss double integral of two curves over a string, as a sum of integrals over the heights of
pairs of edges. -/
theorem arcPairing_stringCurve (hP : M.PresentsBy T a b) (hmono : Monotone M.strand)
    (hsurj : Function.Surjective M.strand) (i : Fin m) {ζ ξ : ℝ → ℂ} (hζ : ContDiff ℝ 1 ζ)
    (hξ : ContDiff ℝ 1 ξ) (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      T.arcHeight i s = T.arcHeight i t → ζ s ≠ ξ t) {S : ℝ} (hS : 1 ≤ S) :
    GaussLinking.arcPairing (stringCurve T i ζ S) (stringCurve T i ξ S) =
      ∑ e with M.strand e = i, ∑ f with M.strand f = i, edgeSign M e * edgeSign M f *
        ∫ u in Icc (M.lo e) (M.hi e), ∫ v in Icc (M.lo f) (M.hi f), GaussLinking.gaussIntegrand
          ((edgeSlope M T a b ζ e u).re, (edgeSlope M T a b ζ e u).im, S)
          ((edgeSlope M T a b ξ f v).re, (edgeSlope M T a b ξ f v).im, S)
          ((ζ (edgeClamp M T a b e u) - ξ (edgeClamp M T a b f v)).re,
            (ζ (edgeClamp M T a b e u) - ξ (edgeClamp M T a b f v)).im, S * (u - v)) := by
  have hc := contDiff_stringCurve T i hζ S
  have hd := contDiff_stringCurve T i hξ S
  have hdisj := stringCurve_ne hne hS
  have hK := GaussLinking.continuousOn_integral_gaussIntegrand hd hc.continuous
    (hc.continuous_deriv le_rfl) hdisj
  rw [GaussLinking.arcPairing, integral_eq_sum_edges hP hmono hsurj i
    (hK.integrableOn_compact isCompact_Icc)]
  refine Finset.sum_congr rfl fun e he => ?_
  have hei := (Finset.mem_filter.1 he).2
  have h1 : ∀ u ∈ Ioo (M.lo e) (M.hi e),
      |(deriv (T.arcHeight (M.strand e)) (edgeParam M T a b e u))⁻¹| *
        ∫ v in (0 : ℝ)..1, GaussLinking.gaussIntegrand
          (deriv (stringCurve T i ζ S) (edgeParam M T a b e u)) (deriv (stringCurve T i ξ S) v)
          (stringCurve T i ζ S (edgeParam M T a b e u) - stringCurve T i ξ S v) =
      ∑ f with M.strand f = i, edgeSign M e * edgeSign M f *
        ∫ v in Icc (M.lo f) (M.hi f), GaussLinking.gaussIntegrand
          ((edgeSlope M T a b ζ e u).re, (edgeSlope M T a b ζ e u).im, S)
          ((edgeSlope M T a b ξ f v).re, (edgeSlope M T a b ξ f v).im, S)
          ((ζ (edgeClamp M T a b e u) - ξ (edgeClamp M T a b f v)).re,
            (ζ (edgeClamp M T a b e u) - ξ (edgeClamp M T a b f v)).im, S * (u - v)) := by
    intro u hu
    have hs := hdisj _ (hP.mem_Icc_of_mem_Ioo (hP.edgeParam_mem hu))
    rw [stringCurve_edgeParam hP ζ S hei hu] at hs ⊢
    rw [integral_gaussIntegrand_stringCurve hP hmono hsurj i hξ _ _ hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← smul_deriv_stringCurve hP hζ S hei hu, abs_inv_deriv_arcHeight hP hu]
    simp only [GaussLinking.gaussIntegrand_smul_left, integral_const_mul]
    ring
  have h2 : ∀ f ∈ Finset.univ.filter fun f => M.strand f = i, Integrable (fun u =>
      ∫ v in Icc (M.lo f) (M.hi f), GaussLinking.gaussIntegrand
        ((edgeSlope M T a b ζ e u).re, (edgeSlope M T a b ζ e u).im, S)
        ((edgeSlope M T a b ξ f v).re, (edgeSlope M T a b ξ f v).im, S)
        ((ζ (edgeClamp M T a b e u) - ξ (edgeClamp M T a b f v)).re,
          (ζ (edgeClamp M T a b e u) - ξ (edgeClamp M T a b f v)).im, S * (u - v)))
      (volume.restrict (Icc (M.lo e) (M.hi e))) := fun f hf => by
    have hfi := (Finset.mem_filter.1 hf).2
    exact (GaussLinking.integrable_gaussIntegrand_stretch
      (hζ.continuous.comp (continuous_edgeClamp hP e)).continuousOn
      (hξ.continuous.comp (continuous_edgeClamp hP f)).continuousOn (integrableOn_edgeSlope hP hζ e)
      (integrableOn_edgeSlope hP hξ f) (fun u hu => hne _ (edgeClamp_mem hP e u) _
        (edgeClamp_mem hP f u) (by
          have h3 := arcHeight_edgeClamp hP hu.1
          have h4 := arcHeight_edgeClamp hP hu.2
          rw [hei] at h3
          rw [hfi] at h4
          rw [h3, h4])) hS).integral_prod_left
  rw [integral_Icc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo h1,
    ← integral_Icc_eq_integral_Ioo, integral_finsetSum _ fun f hf => (h2 f hf).const_mul _]
  exact Finset.sum_congr rfl fun f _ => integral_const_mul _ _

/-- **The limit of the Gauss double integral of two curves over a string** for stretched heights. -/
theorem tendsto_arcPairing_stringCurve (hP : M.PresentsBy T a b) (hmono : Monotone M.strand)
    (hsurj : Function.Surjective M.strand) (i : Fin m) {ζ ξ : ℝ → ℂ} (hζ : ContDiff ℝ 1 ζ)
    (hξ : ContDiff ℝ 1 ξ) (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      T.arcHeight i s = T.arcHeight i t → ζ s ≠ ξ t) :
    Tendsto (fun S => GaussLinking.arcPairing (stringCurve T i ζ S) (stringCurve T i ξ S)) atTop
      (𝓝 (∑ e with M.strand e = i, ∑ f with M.strand f = i, edgeSign M e * edgeSign M f *
        (2 * ∫ t in Icc (M.lo e) (M.hi e) ∩ Icc (M.lo f) (M.hi f),
          ((edgeSlope M T a b ζ e t - edgeSlope M T a b ξ f t) /
            (ζ (edgeClamp M T a b e t) - ξ (edgeClamp M T a b f t))).im))) := by
  refine Tendsto.congr' ?_ (tendsto_finsetSum _ fun e he => tendsto_finsetSum _ fun f hf =>
    (GaussLinking.tendsto_integral_gaussIntegrand_stretch
      (hζ.continuous.comp (continuous_edgeClamp hP e)).continuousOn
      (hξ.continuous.comp (continuous_edgeClamp hP f)).continuousOn (integrableOn_edgeSlope hP hζ e)
      (integrableOn_edgeSlope hP hξ f) fun t ht => ?_).const_mul _)
  · filter_upwards [eventually_ge_atTop 1] with S hS
    exact (arcPairing_stringCurve hP hmono hsurj i hζ hξ hne hS).symm
  · have h3 := arcHeight_edgeClamp hP ht.1
    have h4 := arcHeight_edgeClamp hP ht.2
    rw [(Finset.mem_filter.1 he).2] at h3
    rw [(Finset.mem_filter.1 hf).2] at h4
    exact hne _ (edgeClamp_mem hP e t) _ (edgeClamp_mem hP f t) (h3.trans h4.symm)

end Kontsevich.PushOff

end
