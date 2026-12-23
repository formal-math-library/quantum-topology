/-
A homeomorphism exchanging the two axes of a cross in a surface.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Exchanging the axes of a cross

The cross in the torus consists of the points with one coordinate near `1`.  A quarter turn of
the torus, undone in a disc about `(-1, -1)`, exchanges the two axes of the cross and fixes the
points outside it.  So it acts on every space that holds a cross with its boundary as frontier.

## Main results

* `HandleCalculus.DiagramModels.exists_homeomorph_torus_swap`: the homeomorphism of the torus.
* `HandleCalculus.DiagramModels.exists_homeomorph_cross_swap`: the homeomorphism of a space.
-/

open Set Filter Function
open scoped Real Topology

noncomputable section

namespace HandleCalculus.DiagramModels

/-- The points of the torus with a coordinate of real part at least `h`. -/
def circleCross (h : ℝ) : Set (Circle × Circle) :=
  {p | h ≤ (p.1 : ℂ).re ∨ h ≤ (p.2 : ℂ).re}

/-- The cross is compact. -/
theorem isCompact_cross (h : ℝ) : IsCompact (circleCross h) :=
  have hc : IsClosed (circleCross h) := (isClosed_le continuous_const
      (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst))).union
    (isClosed_le continuous_const
      (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)))
  hc.isCompact

/-- The two angles at the point `(-1, -1)` as a complex number. -/
def angles (p : Circle × Circle) : ℂ :=
  ⟨Complex.arg (-(p.1 : ℂ)), Complex.arg (-(p.2 : ℂ))⟩

/-- The point with the two angles at `(-1, -1)`. -/
def ofAngles (z : ℂ) : Circle × Circle :=
  (Circle.exp (z.re + π), Circle.exp (z.im + π))

/-- The angles determine the point. -/
theorem ofAngles_angles (p : Circle × Circle) : ofAngles (angles p) = p := by
  have key : ∀ u : Circle, Circle.exp (Complex.arg (-(u : ℂ)) + π) = u := fun u => by
    ext
    have h := Complex.norm_mul_exp_arg_mul_I (-(u : ℂ))
    rw [norm_neg, Circle.norm_coe] at h
    simp only [Complex.ofReal_one, one_mul] at h
    rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, h]
    ring
  exact Prod.ext (key _) (key _)

/-- Small angles are the angles of their point. -/
theorem angles_ofAngles {z : ℂ} (hz : ‖z‖ ≤ 2) : angles (ofAngles z) = z := by
  have key : ∀ a : ℝ, |a| ≤ 2 → Complex.arg (-(Circle.exp (a + π) : ℂ)) = a := fun a ha => by
    rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      mul_neg_one, neg_neg, Complex.arg_exp_mul_I, toIocMod_eq_self]
    have := Real.two_le_pi
    have := Real.pi_gt_three
    constructor <;> linarith [(abs_le.1 ha).1, (abs_le.1 ha).2]
  exact Complex.ext (key _ ((Complex.abs_re_le_norm z).trans hz))
    (key _ ((Complex.abs_im_le_norm z).trans hz))

/-- The function cutting off the turn: `1` up to the radius one, `0` from two on. -/
def cutoff (t : ℝ) : ℝ :=
  max 0 (min 1 (2 - t))

/-- Turning by the angle `s` near `(-1, -1)`. -/
def twist (s : ℝ) (p : Circle × Circle) : Circle × Circle :=
  ofAngles (Circle.exp (s * cutoff ‖angles p‖) * angles p)

/-- From the radius two on nothing is turned. -/
theorem twist_of_two_le {s : ℝ} {p : Circle × Circle} (h : 2 ≤ ‖angles p‖) : twist s p = p := by
  have hc : cutoff ‖angles p‖ = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
  simp [twist, hc, ofAngles_angles]

/-- Turning back undoes the turn. -/
theorem twist_neg_twist (s : ℝ) (p : Circle × Circle) : twist (-s) (twist s p) = p := by
  rcases le_total 2 ‖angles p‖ with h | h
  · rw [twist_of_two_le (s := s) h, twist_of_two_le h]
  · have hn : ‖(Circle.exp (s * cutoff ‖angles p‖) : ℂ) * angles p‖ = ‖angles p‖ := by
      rw [norm_mul, Circle.norm_coe, one_mul]
    unfold twist
    rw [angles_ofAngles (hn.trans_le h), hn, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add,
      neg_mul, neg_add_cancel, Circle.exp_zero, Circle.coe_one, one_mul, ofAngles_angles]

/-- Turning is continuous. -/
theorem continuous_twist (s : ℝ) : Continuous (twist s) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : -(p.1 : ℂ) ∈ Complex.slitPlane ∧ -(p.2 : ℂ) ∈ Complex.slitPlane
  · have ha : ContinuousAt angles p := by
      have h1 := (Complex.continuousAt_arg hp.1).comp
        (f := fun q : Circle × Circle => -(q.1 : ℂ)) (by fun_prop : ContinuousAt _ p)
      have h2 := (Complex.continuousAt_arg hp.2).comp
        (f := fun q : Circle × Circle => -(q.2 : ℂ)) (by fun_prop : ContinuousAt _ p)
      exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (h1.prodMk h2)
    have hf : Continuous fun z : ℂ => ofAngles (Circle.exp (s * cutoff ‖z‖) * z) := by
      unfold ofAngles cutoff
      fun_prop
    exact hf.continuousAt.comp ha
  · have hev : ∀ᶠ q in 𝓝 p, 2 ≤ ‖angles q‖ := by
      have hcos : -1 < Real.cos 2 := by
        rw [← Real.cos_pi]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) le_rfl
          (by linarith [Real.pi_gt_three])
      have key : ∀ u : Circle, (-(u : ℂ)).re < Real.cos 2 → 2 ≤ |Complex.arg (-(u : ℂ))| :=
        fun u hu => by
          by_contra hlt
          have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
            (by linarith [Real.pi_gt_three]) (not_le.1 hlt).le
          rw [Real.cos_abs, Complex.cos_arg (neg_ne_zero.2 u.coe_ne_zero), norm_neg,
            Circle.norm_coe, div_one] at h1
          linarith
      have bad : ∀ u : Circle, -(u : ℂ) ∉ Complex.slitPlane → (-(u : ℂ)).re < Real.cos 2 :=
        fun u hu => by
          rw [Complex.mem_slitPlane_iff, not_or, not_not] at hu
          have h1 : (-(u : ℂ)).re ^ 2 = 1 := by
            have h := Complex.sq_norm (-(u : ℂ))
            rw [norm_neg, Circle.norm_coe, Complex.normSq_apply, hu.2] at h
            nlinarith
          nlinarith [not_lt.1 hu.1]
      rcases not_and_or.1 hp with h | h
      · filter_upwards [(isOpen_lt (f := fun q : Circle × Circle => (-(q.1 : ℂ)).re)
          (by fun_prop) continuous_const).mem_nhds (bad _ h)] with q hq
        exact (key _ hq).trans (Complex.abs_re_le_norm (angles q))
      · filter_upwards [(isOpen_lt (f := fun q : Circle × Circle => (-(q.2 : ℂ)).re)
          (by fun_prop) continuous_const).mem_nhds (bad _ h)] with q hq
        exact (key _ hq).trans (Complex.abs_im_le_norm (angles q))
    exact continuousAt_id.congr (hev.mono fun q hq => (twist_of_two_le hq).symm)

/-- Turning by a fixed angle near `(-1, -1)`, a homeomorphism of the torus. -/
def twistHomeomorph (s : ℝ) : Circle × Circle ≃ₜ Circle × Circle where
  toFun := twist s
  invFun := twist (-s)
  left_inv := twist_neg_twist s
  right_inv p := by simpa using twist_neg_twist (-s) p
  continuous_toFun := continuous_twist s
  continuous_invFun := continuous_twist (-s)

/-- The quarter turn of the torus about `(-1, -1)`. -/
def quarter : Circle × Circle ≃ₜ Circle × Circle :=
  (Homeomorph.prodComm _ _).trans ((Homeomorph.refl _).prodCongr (Homeomorph.inv Circle))

theorem quarter_apply (p : Circle × Circle) : quarter p = (p.2, p.1⁻¹) := rfl

/-- On the torus some homeomorphism exchanges the two axes through `(1, 1)` and fixes the
points whose coordinates both have real part at most `-cos (1 / 2)`. -/
theorem exists_swap_fixing_corner :
    ∃ τ : Circle × Circle ≃ₜ Circle × Circle,
      τ '' (univ ×ˢ {1}) = {1} ×ˢ univ ∧ τ '' ({1} ×ˢ univ) = univ ×ˢ {1} ∧
      ∀ p : Circle × Circle, (p.1 : ℂ).re ≤ -Real.cos (1 / 2) →
        (p.2 : ℂ).re ≤ -Real.cos (1 / 2) → τ p = p := by
  refine ⟨(twistHomeomorph (π / 2)).trans quarter, ?_, ?_, fun p h1 h2 => ?_⟩
  · have hfar : ∀ u : Circle, twist (π / 2) (u, 1) = (u, 1) := fun u =>
      twist_of_two_le (le_trans (by simp [angles, abs_of_pos Real.pi_pos, Real.two_le_pi])
        (Complex.abs_im_le_norm _))
    ext ⟨a, b⟩
    simp only [mem_image, mem_prod, mem_univ, true_and, and_true, mem_singleton_iff]
    constructor
    · rintro ⟨⟨u, _⟩, rfl, hu⟩
      rw [Homeomorph.trans_apply, show twistHomeomorph (π / 2) (u, 1) = (u, 1) from hfar u,
        quarter_apply] at hu
      exact (congrArg Prod.fst hu).symm
    · rintro rfl
      refine ⟨(b⁻¹, 1), rfl, ?_⟩
      rw [Homeomorph.trans_apply, show twistHomeomorph (π / 2) (b⁻¹, 1) = (b⁻¹, 1) from hfar _,
        quarter_apply, inv_inv]
  · have hfar : ∀ u : Circle, twist (π / 2) (1, u) = (1, u) := fun u =>
      twist_of_two_le (le_trans (by simp [angles, abs_of_pos Real.pi_pos, Real.two_le_pi])
        (Complex.abs_re_le_norm _))
    ext ⟨a, b⟩
    simp only [mem_image, mem_prod, mem_univ, true_and, and_true, mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, u⟩, rfl, hu⟩
      rw [Homeomorph.trans_apply, show twistHomeomorph (π / 2) (1, u) = (1, u) from hfar u,
        quarter_apply, inv_one] at hu
      exact (congrArg Prod.snd hu).symm
    · rintro rfl
      refine ⟨(1, a), rfl, ?_⟩
      rw [Homeomorph.trans_apply, show twistHomeomorph (π / 2) (1, a) = (1, a) from hfar _,
        quarter_apply, inv_one]
  · have hsmall : ∀ u : Circle, (u : ℂ).re ≤ -Real.cos (1 / 2) →
        |Complex.arg (-(u : ℂ))| ≤ 1 / 2 := fun u hu => by
      by_contra hlt
      have h := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (Complex.abs_arg_le_pi _)
        (not_le.1 hlt)
      rw [Real.cos_abs, Complex.cos_arg (neg_ne_zero.2 u.coe_ne_zero), norm_neg,
        Circle.norm_coe, div_one, Complex.neg_re] at h
      linarith
    have hn : ‖angles p‖ ≤ 1 := (Complex.norm_le_abs_re_add_abs_im _).trans
      ((add_le_add (hsmall _ h1) (hsmall _ h2)).trans_eq (by norm_num))
    have hc : cutoff ‖angles p‖ = 1 := by
      rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one]
    have hI : ((Circle.exp (π / 2) : Circle) : ℂ) = Complex.I := by
      simp [Circle.coe_exp, Complex.exp_pi_div_two_mul_I]
    show quarter (twist (π / 2) p) = p
    rw [quarter_apply, twist, hc, mul_one, hI]
    conv_rhs => rw [← ofAngles_angles p]
    ext : 1
    · simp [ofAngles, Complex.I_mul]
    · simp only [ofAngles, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub]
      rw [← Circle.exp_neg, Circle.exp_eq_exp]
      exact ⟨-1, by push_cast; ring⟩

/-- The homeomorphism of the circle contracting it towards `1` with the parameter `q`. -/
theorem exists_squeeze {h : ℝ} (h1 : h < 1) {c : ℝ} (hc : -1 < c) :
    ∃ μ : Circle ≃ₜ Circle, μ 1 = 1 ∧ ∀ u : Circle, (u : ℂ).re ≤ h → (μ.symm u : ℂ).re ≤ c := by
  obtain ⟨q, hq1, hq0, hq⟩ : ∃ q : ℝ, q < 1 ∧ 0 < q ∧
      h * (1 + q ^ 2 + 2 * q * c) < c * (1 + q ^ 2) + 2 * q := by
    have hev : ∀ᶠ q in 𝓝[<] (1 : ℝ), 0 < q ∧
        h * (1 + q ^ 2 + 2 * q * c) < c * (1 + q ^ 2) + 2 * q := by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      refine (eventually_gt_nhds zero_lt_one).and ?_
      exact (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds
        (show h * (1 + 1 ^ 2 + 2 * 1 * c) < c * (1 + 1 ^ 2) + 2 * 1 by nlinarith)
    obtain ⟨q, hq, hlt⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨q, hlt, hq⟩
  have hden : ∀ r : ℝ, |r| < 1 → ∀ u : Circle, (1 : ℂ) + r * u ≠ 0 := fun r hr u h0 => by
    have : ‖(r : ℂ) * u‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have hunit : ∀ r : ℝ, |r| < 1 → ∀ u : Circle,
      ((u : ℂ) + r) / (1 + r * u) ∈ Submonoid.unitSphere ℂ := fun r hr u => by
    rw [← SetLike.mem_coe, Submonoid.coe_unitSphere, mem_sphere_zero_iff_norm, norm_div,
      div_eq_one_iff_eq (norm_ne_zero_iff.2 (hden r hr u))]
    have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
      have h := Circle.normSq_coe u
      rw [Complex.normSq_apply] at h
      nlinarith
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp
    linear_combination (1 - r ^ 2) * hu
  let f : ∀ r : ℝ, |r| < 1 → Circle → Circle := fun r hr u =>
    ⟨((u : ℂ) + r) / (1 + r * u), hunit r hr u⟩
  have hcont : ∀ r hr, Continuous (f r hr) := fun r hr =>
    ((by fun_prop : Continuous fun u : Circle => (u : ℂ) + r).div₀ (by fun_prop)
      (hden r hr)).subtype_mk _
  have habs : |q| < 1 := abs_lt.2 ⟨by linarith, hq1⟩
  have habs' : |(-q)| < 1 := by rwa [abs_neg]
  have hinv : ∀ r hr hr' u, f (-r) hr' (f r hr u) = u := fun r hr hr' u => by
    have d := hden r hr u
    have hr2 : (1 : ℂ) - r * r ≠ 0 := by
      have : r * r < 1 := by nlinarith [abs_lt.1 hr]
      norm_cast
      intro h0
      linarith
    ext
    show (((u : ℂ) + r) / (1 + r * u) + ((-r : ℝ) : ℂ)) /
      (1 + ((-r : ℝ) : ℂ) * (((u : ℂ) + r) / (1 + r * u))) = u
    have d2 : (1 : ℂ) + r * u - r * ((u : ℂ) + r) ≠ 0 := by
      rwa [show (1 : ℂ) + r * u - r * ((u : ℂ) + r) = 1 - r * r by ring]
    push_cast
    rw [div_add' _ _ _ d, mul_div_assoc', one_add_div d, div_div_div_cancel_right₀ d,
      div_eq_iff (by rwa [neg_mul, ← sub_eq_add_neg])]
    ring
  refine ⟨{ toFun := f q habs
            invFun := f (-q) habs'
            left_inv := hinv q habs habs'
            right_inv := fun u => by simpa only [neg_neg] using hinv (-q) habs' (by simpa) u
            continuous_toFun := hcont q habs
            continuous_invFun := hcont (-q) habs' }, ?_, fun u hu => ?_⟩
  · ext
    show ((1 : ℂ) + q) / (1 + q * 1) = 1
    rw [mul_one, div_self]
    simpa using hden q habs 1
  · show ((((u : ℂ) + ((-q : ℝ) : ℂ)) / (1 + ((-q : ℝ) : ℂ) * u))).re ≤ c
    have hs : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
      have h := Circle.normSq_coe u
      rw [Complex.normSq_apply] at h
      nlinarith
    have hre : |(u : ℂ).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (Circle.norm_coe u).le
    obtain ⟨hre1, hre2⟩ := abs_le.1 hre
    have hval : ((((u : ℂ) + ((-q : ℝ) : ℂ)) / (1 + ((-q : ℝ) : ℂ) * u))).re =
        ((1 + q ^ 2) * (u : ℂ).re - 2 * q) / (1 + q ^ 2 - 2 * q * (u : ℂ).re) := by
      rw [Complex.div_re, ← add_div]
      have hd : Complex.normSq (1 + ((-q : ℝ) : ℂ) * (u : ℂ)) =
          1 + q ^ 2 - 2 * q * (u : ℂ).re := by
        rw [Complex.normSq_apply]
        simp
        linear_combination q ^ 2 * hs
      rw [hd]
      congr 1
      simp
      linear_combination (-q) * hs
    rw [hval, div_le_iff₀ (by nlinarith [sq_pos_of_pos (sub_pos.2 hq1)])]
    nlinarith [mul_le_mul_of_nonneg_left hu
      (show (0 : ℝ) ≤ 1 + q ^ 2 + 2 * q * c by nlinarith [sq_pos_of_pos (sub_pos.2 hq1)])]

/-- On the torus some homeomorphism exchanges the two axes through `(1, 1)` and fixes the
points whose coordinates both have real part at most `h`. -/
theorem exists_homeomorph_torus_swap {h : ℝ} (h1 : h < 1) :
    ∃ τ : Circle × Circle ≃ₜ Circle × Circle,
      τ '' (univ ×ˢ {1}) = {1} ×ˢ univ ∧ τ '' ({1} ×ˢ univ) = univ ×ˢ {1} ∧
      ∀ p : Circle × Circle, (p.1 : ℂ).re ≤ h → (p.2 : ℂ).re ≤ h → τ p = p := by
  obtain ⟨τ, ha, hb, hfix⟩ := exists_swap_fixing_corner
  have hcos : Real.cos (1 / 2) < 1 := by
    refine lt_of_lt_of_eq ?_ Real.cos_zero
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (show (1 / 2 : ℝ) ≤ π by linarith [Real.pi_gt_three]) (by norm_num)
  obtain ⟨μ, hμ1, hμ⟩ := exists_squeeze h1 (show -1 < -Real.cos (1 / 2) by linarith)
  let M := μ.prodCongr μ
  have hM : ∀ s t : Set Circle, M '' (s ×ˢ t) = (μ '' s) ×ˢ (μ '' t) := fun s t => by
    rw [Homeomorph.coe_prodCongr, prodMap_image_prod]
  have hMs : ∀ s t : Set Circle, M.symm '' (s ×ˢ t) =
      (μ.symm '' s) ×ˢ (μ.symm '' t) := fun s t => by
    rw [Homeomorph.prodCongr_symm, Homeomorph.coe_prodCongr, prodMap_image_prod]
  have hμ1' : μ.symm 1 = 1 := by rw [μ.symm_apply_eq, hμ1]
  refine ⟨M.symm.trans (τ.trans M), ?_, ?_, fun p hp1 hp2 => ?_⟩
  · rw [show ⇑(M.symm.trans (τ.trans M)) = M ∘ τ ∘ M.symm from rfl, image_comp, image_comp, hMs,
      image_singleton, hμ1', image_univ, μ.symm.surjective.range_eq, ha, hM, image_univ,
      μ.surjective.range_eq, image_singleton, hμ1]
  · rw [show ⇑(M.symm.trans (τ.trans M)) = M ∘ τ ∘ M.symm from rfl, image_comp, image_comp, hMs,
      image_singleton, hμ1', image_univ, μ.symm.surjective.range_eq, hb, hM, image_univ,
      μ.surjective.range_eq, image_singleton, hμ1]
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply,
      hfix (M.symm p) (hμ _ hp1) (hμ _ hp2), M.apply_symm_apply]

/-- A space holding a cross whose frontier lies in the boundary of the cross has a homeomorphism
that exchanges the two axes and is the identity off the cross. -/
theorem exists_homeomorph_cross_swap {X : Type*} [TopologicalSpace X] [T2Space X] {h : ℝ}
    (h1 : h < 1) (ε : Circle × Circle → X) (hc : ContinuousOn ε (circleCross h))
    (hi : InjOn ε (circleCross h))
    (hfr : frontier (ε '' circleCross h) ⊆
      ε '' {p ∈ circleCross h | (p.1 : ℂ).re ≤ h ∧ (p.2 : ℂ).re ≤ h}) :
    ∃ σ : X ≃ₜ X, σ '' (ε '' (univ ×ˢ {1})) = ε '' ({1} ×ˢ univ) ∧
      σ '' (ε '' ({1} ×ˢ univ)) = ε '' (univ ×ˢ {1}) ∧ ∀ x, x ∉ ε '' circleCross h → σ x = x := by
  classical
  obtain ⟨τ, ha, hb, hfix⟩ := exists_homeomorph_torus_swap h1
  have hRc : IsClosed (ε '' circleCross h) :=
    ((isCompact_cross h).image_of_continuousOn hc).isClosed
  have : CompactSpace (circleCross h) := isCompact_iff_compactSpace.1 (isCompact_cross h)
  let e : circleCross h ≃ₜ ε '' circleCross h := Continuous.homeoOfEquivCompactToT2
    (f := (Equiv.Set.imageOfInjOn ε (circleCross h) hi)) (hc.domRestrict.subtype_mk _)
  have hpos : ∀ T : Circle × Circle ≃ₜ Circle × Circle,
      (∀ p : Circle × Circle, (p.1 : ℂ).re ≤ h → (p.2 : ℂ).re ≤ h → T p = p) →
        ∀ p ∈ circleCross h, T p ∈ circleCross h := fun T hT p hp => by
    by_contra hn
    simp only [circleCross, mem_ofPred_eq, not_or, not_le] at hn
    have hfixT := T.injective (hT (T p) hn.1.le hn.2.le)
    rw [hfixT] at hn
    exact hp.elim (not_le.2 hn.1) (not_le.2 hn.2)
  let F : (Circle × Circle ≃ₜ Circle × Circle) → X → X := fun T x =>
    if hx : x ∈ ε '' circleCross h then ε (T (e.symm ⟨x, hx⟩)) else x
  have hF : ∀ T, ∀ p ∈ circleCross h, F T (ε p) = ε (T p) := fun T p hp => by
    simp only [F, dif_pos (mem_image_of_mem ε hp)]
    rw [show e.symm ⟨ε p, mem_image_of_mem ε hp⟩ = ⟨p, hp⟩ from e.symm_apply_eq.2 rfl]
  have hcont : ∀ T, (∀ p : Circle × Circle, (p.1 : ℂ).re ≤ h → (p.2 : ℂ).re ≤ h → T p = p) →
      Continuous (F T) := fun T hT => by
    rw [← continuousOn_univ, ← union_compl_self (ε '' circleCross h)]
    refine ContinuousOn.mono (s := ε '' circleCross h ∪ closure (ε '' circleCross h)ᶜ) ?_
      (union_subset_union_right _ subset_closure)
    refine ContinuousOn.union_of_isClosed ?_ ?_ hRc isClosed_closure
    · rw [continuousOn_iff_continuous_domRestrict]
      have hcT : Continuous fun y : ε '' circleCross h => ε (T (e.symm y)) :=
        hc.comp_continuous
          (T.continuous.comp (continuous_subtype_val.comp e.symm.continuous))
          fun y => hpos T hT _ (e.symm y).2
      exact hcT.congr fun y => by
        show _ = F T y
        simp only [F, dif_pos y.2]
    · refine continuousOn_id.congr fun x hx => ?_
      by_cases hxR : x ∈ ε '' circleCross h
      · obtain ⟨p, ⟨hp, h1', h2'⟩, rfl⟩ := hfr ⟨subset_closure hxR, fun hint => by
          rw [closure_compl] at hx
          exact hx hint⟩
        rw [hF T p hp, hT p h1' h2']
        rfl
      · simp only [F, dif_neg hxR, id]
  have hsymm : ∀ p : Circle × Circle, (p.1 : ℂ).re ≤ h → (p.2 : ℂ).re ≤ h → τ.symm p = p :=
    fun p p1 p2 => τ.symm_apply_eq.2 (hfix p p1 p2).symm
  have hinv : ∀ T : Circle × Circle ≃ₜ Circle × Circle,
      (∀ p : Circle × Circle, (p.1 : ℂ).re ≤ h → (p.2 : ℂ).re ≤ h → T p = p) →
        ∀ x, F T.symm (F T x) = x := fun T hT x => by
    by_cases hx : x ∈ ε '' circleCross h
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [hF T p hp, hF T.symm _ (hpos T hT p hp), T.symm_apply_apply]
    · simp only [F, dif_neg hx]
  let σ : X ≃ₜ X :=
    { toFun := F τ
      invFun := F τ.symm
      left_inv := hinv τ hfix
      right_inv := fun x => by simpa only [Homeomorph.symm_symm] using hinv τ.symm hsymm x
      continuous_toFun := hcont τ hfix
      continuous_invFun := hcont τ.symm hsymm }
  have hax : univ ×ˢ ({1} : Set Circle) ⊆ circleCross h ∧
      ({1} : Set Circle) ×ˢ univ ⊆ circleCross h :=
    ⟨fun p hp => .inr (by rw [show p.2 = 1 from hp.2]; simpa using h1.le),
      fun p hp => .inl (by rw [show p.1 = 1 from hp.1]; simpa using h1.le)⟩
  have himg : ∀ s ⊆ circleCross h, σ '' (ε '' s) = ε '' (τ '' s) := fun s hs => by
    rw [← image_comp, ← image_comp]
    exact image_congr fun p hp => hF τ p (hs hp)
  exact ⟨σ, by rw [himg _ hax.1, ha], by rw [himg _ hax.2, hb], fun x hx => dif_neg hx⟩

end HandleCalculus.DiagramModels

end
