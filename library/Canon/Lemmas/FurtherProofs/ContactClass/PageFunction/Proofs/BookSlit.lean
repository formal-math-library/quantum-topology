/-
Slit functions of open books.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.Existence
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.SaddleHeight
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.SlitFactor

/-!
# The slit function of a function on the page

The slit factor of a function `μ` on the page of angle `π` makes the complex function `1 + k F` from
the book function `F`.  Its slit is the part of the page where `μ` is at least `1`.  It is a slit
function if `μ` is regular at the value `1` and has only saddles below.

## Main definitions

* `FurtherProofs.ContactClass.bookSlit`: the complex function.

## Main results

* `FurtherProofs.ContactClass.IsPageProfile.isSlitFunction`: it is a slit function.
-/

noncomputable section

open Set Function Filter ContactClass Canon HandleCalculus
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {ι : X → M}
  {μ : X → ℝ} {ℓ : ℝ → ℝ} [Nonempty X]

/-- The complex function of a function on the page of angle `π`. -/
def bookSlit (π : M → ℂ) (T : Knot.Tube L) (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (ι : X → M) (μ : X → ℝ)
    (ℓ : ℝ → ℝ) (x : M) : ℂ :=
  1 + slitFactor π T H ι μ ℓ x • bookFunction π T x

/-- The derivatives along the turn are the values of the differentials at one vector. -/
theorem IsSmoothTurn.exists_hasDerivAt (h : IsSmoothTurn π T H) {x y : M} {s : ℝ} (hy : H s x = y) :
    ∃ V : TangentSpace (𝓡 3) y, ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : M → E), MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) g y →
        HasDerivAt (fun t => g (H t x)) (mfderiv (𝓡 3) 𝓘(ℝ, E) g y V : E) s := by
  subst hy
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => H t x) s :=
    ((h.contMDiff (s, x)).comp (f := fun t : ℝ => (t, x)) s
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => H t x) s (1 : ℝ), fun E _ _ g hg => ?_⟩
  refine (mdifferentiableAt_iff_differentiableAt.1 (hg.comp s h1)).hasDerivAt.congr_deriv ?_
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
  exact mfderiv_comp_apply s hg h1 (1 : ℝ)

/-- The imaginary part of the book function has no critical zeros. -/
theorem IsSmoothTurn.mfderiv_im_bookFunction_ne_zero [T2Space M] (h : IsSmoothTurn π T H) {x : M}
    (hx : (bookFunction π T x).im = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (bookFunction π T y).im) x ≠ 0 := fun h0 => by
  have hF := (h.contMDiff_bookFunction x).mdifferentiableAt (by simp)
  by_cases hxL : x ∈ ⋃ i, range (L i)
  · obtain ⟨v, hv⟩ := h.surjective_mfderiv_bookFunction hxL Complex.I
    have h1 := mfderiv_comp_apply x Complex.imCLM.differentiableAt.mdifferentiableAt hF v
    rw [hv, mfderiv_eq_fderiv, Complex.imCLM.fderiv] at h1
    have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (Complex.imCLM ∘ bookFunction π T) x = 0 := h0
    rw [h2] at h1
    exact zero_ne_one (α := ℝ) h1
  · obtain ⟨V, hV⟩ := h.exists_hasDerivAt (h.turn_zero x)
    have h1 := hV ℝ (fun y => (bookFunction π T y).im)
      (Complex.imCLM.differentiableAt.mdifferentiableAt.comp x hF)
    have h2 : HasDerivAt (fun t => (bookFunction π T (H t x)).im) (bookFunction π T x).re 0 := by
      have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp).mul_const
          (bookFunction π T x))
      refine (h3.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp [h.bookFunction_turn, Circle.coe_exp]
    rw [h0] at h1
    exact (h.bookFunction_eq hxL).2 (Complex.ext (h2.unique h1) hx)

section Turn

variable (hι : IsDoublePage L π ι) (h : IsSmoothTurn π T H)
include hι h

/-- The complex function on the turned pages. -/
theorem bookSlit_turn {p : X} (hp : ι p ∈ openPage L π) {s : ℝ}
    (hs : s ∈ Ioc (-Real.pi) Real.pi ∨ Real.cos s ≤ -(1 / 2)) :
    bookSlit π T H ι μ ℓ (H s (ι p)) =
      1 - ((ℓ (‖bookFunction π T (ι p)‖ ^ 2) * ‖bookFunction π T (ι p)‖ + fade (-Real.cos s) *
        (μ p - ℓ (‖bookFunction π T (ι p)‖ ^ 2) * ‖bookFunction π T (ι p)‖) : ℝ) : ℂ) *
          Complex.exp (s * Complex.I) := by
  rw [bookSlit, Complex.real_smul, slitFactor_mul_turn hι h hp hs, ← sub_eq_add_neg]

/-- The complex function on the pages at the left. -/
theorem bookSlit_turn_of_nonneg {p : X} (hp : ι p ∈ openPage L π) {s : ℝ}
    (hs : s ∈ Ioc (-Real.pi) Real.pi) (hs0 : 0 ≤ Real.cos s) :
    bookSlit π T H ι μ ℓ (H s (ι p)) = 1 - μ p * Complex.exp (s * Complex.I) := by
  rw [bookSlit_turn hι h hp (.inl hs), fade_of_nonpos (neg_nonpos.2 hs0), one_mul, add_sub_cancel]

/-- On the page of angle `π` the complex function is real. -/
theorem bookSlit_page {p : X} (hp : ι p ∈ openPage L π) :
    bookSlit π T H ι μ ℓ (ι p) = (1 - μ p : ℝ) := by
  have h1 := bookSlit_turn_of_nonneg (μ := μ) (ℓ := ℓ) hι h hp (s := 0)
    ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos.le⟩ (by simp)
  rw [h.turn_zero] at h1
  rw [h1]
  simp

end Turn

namespace IsPageProfile

variable (hP : IsPageProfile π T ι μ ℓ) (hι : IsDoublePage L π ι) (h : IsSmoothTurn π T H)
include hP hι h

/-- The complex function is smooth. -/
theorem contMDiff_bookSlit [T2Space M] :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (bookSlit π T H ι μ ℓ) :=
  contMDiff_const.add ((hP.contMDiff_slitFactor hι h).smul h.contMDiff_bookFunction)

omit [Nonempty X] hι in
/-- The radius of the turned point is positive. -/
private theorem radius_pos {p : X} (hp : ι p ∈ openPage L π) (s : ℝ) :
    0 < ℓ (‖bookFunction π T (ι p)‖ ^ 2) * ‖bookFunction π T (ι p)‖ + fade (-Real.cos s) *
        (μ p - ℓ (‖bookFunction π T (ι p)‖ ^ 2) * ‖bookFunction π T (ι p)‖) :=
  add_pos_of_pos_of_nonneg (mul_pos (hP.pos _) (h.bookFunction_page hp).2)
    (mul_nonneg (fade_mem _).1 (sub_nonneg.2 (hP.le p hp)))

/-- **The slit** is the part of the page of angle `π` where `μ` is at least `1`. -/
theorem exists_of_notMem_slitPlane {x : M} (hx : bookSlit π T H ι μ ℓ x ∉ Complex.slitPlane) :
    ∃ p, ι p ∈ openPage L π ∧ ι p = x ∧ 1 ≤ μ p := by
  by_cases hxL : x ∈ ⋃ i, range (L i)
  · rw [bookSlit, h.bookFunction_eq_zero_iff.2 hxL, smul_zero, add_zero] at hx
    exact absurd Complex.one_mem_slitPlane hx
  obtain ⟨p, hp, s, hs, rfl⟩ := hι.exists_turn h hxL
  have hN := hP.radius_pos h hp s
  rw [bookSlit_turn hι h hp (.inl hs), Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hx
  simp only [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at hx
  have hc : 0 < Real.cos s := by nlinarith
  have hs0 : s = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt hs.1 (hs.2.lt_of_ne fun h0 => by
    norm_num [h0] at hc)).1 (by simpa [hN.ne'] using hx.2)
  refine ⟨p, hp, by rw [hs0, h.turn_zero], ?_⟩
  simpa [hs0, fade_of_nonpos] using hx.1

/-- Zero is a regular value of the complex function if `1` is one of the function on the page. -/
theorem surjective_mfderiv_bookSlit [T2Space M]
    (hμ : ∀ p, ι p ∈ openPage L π → μ p = 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) μ p ≠ 0) {x : M}
    (hx : bookSlit π T H ι μ ℓ x = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (bookSlit π T H ι μ ℓ) x) := by
  obtain ⟨p, hp, rfl, -⟩ := hP.exists_of_notMem_slitPlane hι h (x := x)
    (by rw [hx]; exact Complex.zero_notMem_slitPlane)
  have hp1 : μ p = 1 := by
    rw [bookSlit_page hι h hp] at hx
    linarith [Complex.ofReal_eq_zero.1 hx]
  have hW := (hP.contMDiff_bookSlit hι h (ι p)).mdifferentiableAt (by simp)
  -- across the page
  obtain ⟨V, hV⟩ := h.exists_hasDerivAt (h.turn_zero (ι p))
  have h1 : (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (bookSlit π T H ι μ ℓ) (ι p) V : ℂ) = -Complex.I := by
    refine (hV ℂ _ hW).unique ?_
    have h2 : HasDerivAt (fun t : ℝ => 1 - Complex.exp (t * Complex.I)) (-Complex.I) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp).const_sub 1
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨neg_lt_zero.2 Real.pi_div_two_pos, Real.pi_div_two_pos⟩)] with t ht
    rw [bookSlit_turn_of_nonneg hι h hp ⟨by linarith [ht.1, Real.pi_pos], by
      linarith [ht.2, Real.pi_pos]⟩ (Real.cos_pos_of_mem_Ioo ht).le, hp1, Complex.ofReal_one,
      one_mul]
  -- along the page
  obtain ⟨v, r, hr, hv⟩ : ∃ (v : TangentSpace (𝓡 2) p) (r : ℝ), r ≠ 0 ∧
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) μ p v = r := by
    by_contra! h0
    exact hμ p hp hp1 (ContinuousLinearMap.ext fun v => not_not.1 fun hv => h0 v _ hv rfl)
  have h2 : (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (bookSlit π T H ι μ ℓ) (ι p)
      (mfderiv (𝓡 2) (𝓡 3) ι p v) : ℂ) = (-r : ℂ) := by
    refine (mfderiv_comp_apply p hW ((hι.contMDiff p).mdifferentiableAt (by simp)) v).symm.trans ?_
    have he : bookSlit π T H ι μ ℓ ∘ ι =ᶠ[𝓝 p] (fun r : ℝ => ((1 - r : ℝ) : ℂ)) ∘ μ := by
      filter_upwards [hι.eventually_page h hp] with q hq using bookSlit_page hι h hq
    have hg : HasDerivAt (fun r : ℝ => ((1 - r : ℝ) : ℂ)) (-1) (μ p) := by
      simpa using ((hasDerivAt_id (μ p)).const_sub 1).ofReal_comp
    rw [he.mfderiv_eq]
    refine (mfderiv_comp_apply p hg.differentiableAt.mdifferentiableAt
      ((hP.contMDiff p).mdifferentiableAt (by simp)) v).trans ?_
    rw [hv, mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
    change r • (-1 : ℂ) = -(r : ℂ)
    simp
  intro (w : ℂ)
  refine ⟨(-w.im) • V + (-(w.re / r)) • mfderiv (𝓡 2) (𝓡 3) ι p v, ?_⟩
  rw [map_add, map_smul, map_smul, h1, h2]
  change (-w.im) • (-Complex.I) + (-(w.re / r)) • (-r : ℂ) = w
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp
  linear_combination Complex.re_add_im w

/-- Zero is a regular value of the imaginary part. -/
theorem mfderiv_im_bookSlit_ne_zero [T2Space M] {x : M} (hx : (bookSlit π T H ι μ ℓ x).im = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (bookSlit π T H ι μ ℓ y).im) x ≠ 0 := by
  have he : (fun y => (bookSlit π T H ι μ ℓ y).im) =
      fun y => slitFactor π T H ι μ ℓ y * (bookFunction π T y).im := by
    funext y
    simp [bookSlit]
  have hk := hP.slitFactor_pos hι h x
  have hF : (bookFunction π T x).im = 0 := by
    have := congrFun he x
    simp only [hx] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hk.ne'
  have h1 := ((hP.contMDiff_slitFactor hι h x).mdifferentiableAt (by simp)).hasMFDerivAt.mul
    (Complex.imCLM.differentiableAt.mdifferentiableAt.comp x
      ((h.contMDiff_bookFunction x).mdifferentiableAt (by simp))).hasMFDerivAt
  rw [he]
  have key : ∀ a b : ℝ, slitFactor π T H ι μ ℓ x * a + (bookFunction π T x).im * b = 0 → a = 0 :=
    fun a b h => by
      rw [hF, zero_mul, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_left hk.ne'
  exact fun h0 => h.mfderiv_im_bookFunction_ne_zero hF (ContinuousLinearMap.ext fun v =>
    key _ _ (DFunLike.congr_fun (h1.mfderiv.symm.trans h0) v))

/-- **The critical points of the angle** lie over critical points of the function on the page. -/
theorem exists_of_isCriticalPoint [T2Space M] {x : M}
    (hx : bookSlit π T H ι μ ℓ x ∈ Complex.slitPlane)
    (hc : IsCriticalPoint (𝓡 3) (fun y => (bookSlit π T H ι μ ℓ y).arg) x) :
    ∃ p, ι p ∈ openPage L π ∧ ∃ s ∈ Ioo (-Real.pi) Real.pi, H s (ι p) = x ∧ 0 < Real.cos s ∧
      μ p = Real.cos s ∧ Real.sin s ≠ 0 ∧ mfderiv (𝓡 2) 𝓘(ℝ, ℝ) μ p = 0 := by
  have hW := (hP.contMDiff_bookSlit hι h x).mdifferentiableAt (by simp)
  have hxL : x ∉ ⋃ i, range (L i) := fun hxL => by
    have h1 : bookSlit π T H ι μ ℓ x = 1 := by
      rw [bookSlit, h.bookFunction_eq_zero_iff.2 hxL, smul_zero, add_zero]
    refine hP.mfderiv_im_bookSlit_ne_zero hι h (x := x) (by rw [h1, Complex.one_im])
      (ContinuousLinearMap.ext fun v => ?_)
    have h2 := mfderiv_comp_apply x
      ((Manifold.contDiffAt_arg (n := ∞) hx).differentiableAt (by simp)).mdifferentiableAt hW v
    have h3 := mfderiv_comp_apply x Complex.imCLM.differentiableAt.mdifferentiableAt hW v
    have h4 : ∀ z : ℂ, fderiv ℝ Complex.arg (bookSlit π T H ι μ ℓ x) z = z.im := fun z => by
      rw [fderiv_arg hx, h1, div_one]
    rw [mfderiv_eq_fderiv, Complex.imCLM.fderiv] at h3
    rw [mfderiv_eq_fderiv] at h2
    exact (h3.trans ((h4 _).symm.trans h2.symm)).trans (DFunLike.congr_fun hc.2 v)
  obtain ⟨p, hp, s, hs, rfl⟩ := hι.exists_turn h hxL
  obtain ⟨V, hV⟩ := h.exists_hasDerivAt (rfl : H s (ι p) = _)
  have h1 := hV ℝ _ hc.1
  rw [hc.2] at h1
  have hev : ∀ᶠ t in 𝓝 s, t ∈ Ioc (-Real.pi) Real.pi ∨ Real.cos t ≤ -(1 / 2) := by
    rcases hs.2.lt_or_eq with h0 | h0
    · filter_upwards [isOpen_Ioo.mem_nhds ⟨hs.1, h0⟩] with t ht using .inl (Ioo_subset_Ioc_self ht)
    · filter_upwards [Real.continuous_cos.continuousAt.eventually (gt_mem_nhds
        (show Real.cos s < -(1 / 2) by rw [h0, Real.cos_pi]; norm_num))] with t ht using .inr ht.le
  have h2 := hx
  rw [bookSlit_turn hι h hp (.inl hs)] at h2
  obtain ⟨hs0, hμs⟩ := eq_cos_of_hasDerivAt_arg (mul_pos (hP.pos _) (h.bookFunction_page hp).2)
    (hP.le p hp) h2 (h1.congr_of_eventuallyEq (hev.mono fun t ht =>
      congrArg Complex.arg (bookSlit_turn hι h hp ht).symm))
  rw [bookSlit_turn_of_nonneg hι h hp hs hs0.le, hμs] at hx
  have hsin : Real.sin s ≠ 0 := fun h0 => by
    have h3 : Real.cos s = 1 := by nlinarith [Real.sin_sq_add_cos_sq s]
    refine Complex.slitPlane_ne_zero hx ?_
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h0, h3]
    simp
  refine ⟨p, hp, s, ⟨hs.1, hs.2.lt_of_ne fun h0 => hsin (by rw [h0, Real.sin_pi])⟩, rfl, hs0, hμs,
    hsin, ContinuousLinearMap.ext fun v => ?_⟩
  -- along the page
  have h3 : HasDerivAt (fun r : ℝ => (1 - r * Complex.exp (s * Complex.I)).arg)
      (-Complex.exp (s * Complex.I) / (1 - Real.cos s * Complex.exp (s * Complex.I))).im (μ p) := by
    have h4 : HasDerivAt (fun r : ℝ => 1 - r * Complex.exp (s * Complex.I))
        (-Complex.exp (s * Complex.I)) (Real.cos s) := by
      simpa using (((hasDerivAt_id (Real.cos s)).ofReal_comp).mul_const
        (Complex.exp (s * Complex.I))).const_sub 1
    rw [hμs, ← fderiv_arg hx]
    exact (((Manifold.contDiffAt_arg (n := ∞) hx).differentiableAt (by simp)).hasFDerivAt
      ).comp_hasDerivAt (Real.cos s) h4
  have h4 : (-Complex.exp (s * Complex.I) /
      (1 - Real.cos s * Complex.exp (s * Complex.I))).im ≠ 0 := by
    rw [Complex.div_im, ← sub_div]
    refine div_ne_zero ?_ (by simpa using Complex.slitPlane_ne_zero hx)
    simp only [Complex.neg_im, Complex.neg_re, Complex.sub_im, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    refine fun h0 => hsin ?_
    linear_combination -h0
  have h5 : MDifferentiableAt (𝓡 2) (𝓡 3) (fun q => H s (ι q)) p :=
    ((H s).contMDiff.comp hι.contMDiff p).mdifferentiableAt (by simp)
  have h6 := mfderiv_comp_apply p hc.1 h5 v
  rw [hc.2] at h6
  have he : (fun y => (bookSlit π T H ι μ ℓ y).arg) ∘ (fun q => H s (ι q)) =ᶠ[𝓝 p]
      (fun r : ℝ => (1 - r * Complex.exp (s * Complex.I)).arg) ∘ μ := by
    filter_upwards [hι.eventually_page h hp] with q hq using
      congrArg Complex.arg (bookSlit_turn_of_nonneg hι h hq hs hs0.le)
  rw [he.mfderiv_eq] at h6
  have h7 := (mfderiv_comp_apply p h3.differentiableAt.mdifferentiableAt
      ((hP.contMDiff p).mdifferentiableAt (by simp)) v).symm.trans h6
  rw [mfderiv_eq_fderiv, h3.hasFDerivAt.fderiv] at h7
  exact (mul_eq_zero.1 h7).resolve_right h4

/-- **The complex function is a slit function** if the function on the page is regular at the value
`1` and has only saddles below. -/
theorem isSlitFunction [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (hμ : ∀ p, ι p ∈ openPage L π → μ p = 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) μ p ≠ 0)
    (hμs : ∀ p, ι p ∈ openPage L π → μ p < 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) μ p = 0 →
      HasMorseIndex 2 μ p 1) :
    IsSlitFunction (bookSlit π T H ι μ ℓ) := by
  have key : ∀ x, bookSlit π T H ι μ ℓ x ∈ Complex.slitPlane →
      IsCriticalPoint (𝓡 3) (fun y => (bookSlit π T H ι μ ℓ y).arg) x →
      IsNondegenerateCriticalPoint (𝓡 3) (fun y => (bookSlit π T H ι μ ℓ y).arg) x ∧
        ((bookSlit π T H ι μ ℓ x).im < 0 ↔
          IsLowCritical (fun y => (bookSlit π T H ι μ ℓ y).arg) x) := fun x hx hcr => by
    obtain ⟨p, hp, s, hs, rfl, hcos, hps, hsin, hd⟩ := hP.exists_of_isCriticalPoint hι h hx hcr
    obtain ⟨c, hc, rfl, hci, hcμ⟩ := exists_saddleChart (hμs p hp (by
      rw [hps]
      nlinarith [Real.sin_sq_add_cos_sq s, sq_pos_of_ne_zero hsin]) hd)
    have hE := hι.isLocalDiffeomorphAt_turn h hc hci hp hs
    have h0 : H (s + (0 : ℝ × ℂ).1) (ι (c (0 : ℝ × ℂ).2)) = H s (ι (c 0)) := by simp
    have he : (fun y => (bookSlit π T H ι μ ℓ y).arg) ∘ (fun q : ℝ × ℂ => H (s + q.1) (ι (c q.2)))
        =ᶠ[𝓝 0] fun q => (1 - ((Real.cos s + (q.2 ^ 2).re : ℝ) : ℂ) *
          Complex.exp ((s + q.1 : ℝ) * Complex.I)).arg := by
      have h2 : ContinuousAt (fun q : ℝ × ℂ => s + q.1) 0 := by fun_prop
      have h3 : Tendsto (fun q : ℝ × ℂ => q.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto (0 : ℝ × ℂ)
      filter_upwards [h2.eventually_mem (isOpen_Ioo.mem_nhds (by simpa using hs)),
        (Real.continuous_cos.continuousAt.comp h2).eventually_const_lt (by simpa using hcos),
        h3.eventually hcμ, h3.eventually (hc.self_of_nhds.continuousAt.eventually
          (hι.eventually_page h hp))] with q h4 h5 h6 h7
      rw [← hps, ← h6]
      exact congrArg Complex.arg
        (bookSlit_turn_of_nonneg hι h h7 (Ioo_subset_Ioc_self h4) (le_of_lt h5))
    have h1 := isNondegenerateCriticalPoint_of_saddle hE (by
        rw [h0]
        exact ((Manifold.contDiffAt_arg (n := ∞) hx).contMDiffAt.comp _
          (hP.contMDiff_bookSlit hι h _)).of_le ENat.LEInfty.out) hcos hsin he
    rw [h0] at h1
    refine ⟨h1.1, Iff.trans ?_ h1.2.symm⟩
    rw [bookSlit_turn_of_nonneg hι h hp (Ioo_subset_Ioc_self hs) hcos.le, hps, Complex.sub_im,
      Complex.one_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, zero_sub, neg_lt_zero,
      mul_pos_iff_of_pos_left hcos]
  exact
    { contMDiff := hP.contMDiff_bookSlit hι h
      surjective := fun x hx => hP.surjective_mfderiv_bookSlit hι h hμ hx
      regular := fun x hx => hP.mfderiv_im_bookSlit_ne_zero hι h hx
      nondegenerate := fun x hx hc => (key x hx hc).1
      neg_iff := fun x hx hc => (key x hx hc).2 }

end IsPageProfile

end FurtherProofs.ContactClass
