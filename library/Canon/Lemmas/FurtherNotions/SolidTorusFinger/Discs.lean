/-
The conformal maps of the disc onto the regions between a line and the graph of the cosine.
-/
import Canon.Lemmas.BorderedFloer.ConformalTriangle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Between

/-!
# Regions between graphs

The part of a vertical strip between two graphs is open and connected, and so is its complement.
The region between the graph of `-cos` and the horizontal axis over a quarter of a period, with its
three corners, and over half a period, with its two, are the images of the closed disc under
explicit embeddings, hence under maps that are holomorphic inside.

## Main definitions

* `BorderedFloer.FingerTorus.between`: the points of a strip between two graphs.

## Main results

* `BorderedFloer.FingerTorus.exists_conformal_quarter`: a quarter of a period.
* `BorderedFloer.FingerTorus.exists_conformal_half`: half a period.
-/

noncomputable section

open Set Filter Metric Complex FloerTheory.BorderedUniqueness
open scoped ContDiff Topology Real ComplexConjugate

namespace BorderedFloer.FingerTorus

/-! ### Strips between graphs -/

/-- The points of the strip `l < x < r` above the graph of `g` and below that of `f`. -/
def between (l r : ℝ) (g f : ℝ → ℝ) : Set ℂ :=
  {z | l < z.re ∧ z.re < r ∧ g z.re < z.im ∧ z.im < f z.re}

variable {l r : ℝ} {g f : ℝ → ℝ} (hg : Continuous g) (hf : Continuous f)
include hg hf

omit hg hf in
/-- The region in the two real coordinates. -/
theorem between_eq :
    between l r g f = equivRealProdCLM.toHomeomorph ⁻¹' FingerDrawing.between l r g f :=
  Set.ext fun _ => and_assoc.symm

/-- The region is open. -/
theorem isOpen_between : IsOpen (between l r g f) :=
  between_eq ▸ (FingerDrawing.isOpen_between hg hf).preimage (Homeomorph.continuous _)

/-- The region is connected when the second graph is above the first. -/
theorem isPreconnected_between (h : ∀ x ∈ Ioo l r, g x < f x) :
    IsPreconnected (between l r g f) :=
  between_eq ▸ (Homeomorph.isPreconnected_preimage _).2
    (FingerDrawing.isPreconnected_between hg hf h)

/-- The complement of the region is connected. -/
theorem isPreconnected_compl_between : IsPreconnected (between l r g f)ᶜ := by
  have key : ∀ {k : ℝ → ℝ}, Continuous k →
      IsPreconnected {z : ℂ | z.im ≤ k z.re} ∧ IsPreconnected {z : ℂ | k z.re ≤ z.im} := by
    intro k hk
    let m : ℝ × ℝ → ℂ := fun p => p.1 + (k p.1 + p.2 : ℝ) * I
    have hm : Continuous m := by
      have h1 := hk.comp (continuous_fst (X := ℝ) (Y := ℝ))
      simp only [Function.comp_def] at h1
      fun_prop
    have hre : ∀ p, (m p).re = p.1 ∧ (m p).im = k p.1 + p.2 := fun p => by simp [m]
    constructor
    · convert (convex_univ.prod (convex_Iic (0 : ℝ))).isPreconnected.image m hm.continuousOn
      ext z
      refine ⟨fun hz => ⟨(z.re, z.im - k z.re), ⟨trivial, mem_Iic.2 (sub_nonpos.2 hz)⟩,
        Complex.ext (hre _).1 ((hre _).2.trans (by ring))⟩, ?_⟩
      rintro ⟨p, hp, rfl⟩
      show (m p).im ≤ k (m p).re
      rw [(hre p).1, (hre p).2]
      linarith [show p.2 ≤ 0 from hp.2]
    · convert (convex_univ.prod (convex_Ici (0 : ℝ))).isPreconnected.image m hm.continuousOn
      ext z
      refine ⟨fun hz => ⟨(z.re, z.im - k z.re), ⟨trivial, mem_Ici.2 (sub_nonneg.2 hz)⟩,
        Complex.ext (hre _).1 ((hre _).2.trans (by ring))⟩, ?_⟩
      rintro ⟨p, hp, rfl⟩
      show k (m p).re ≤ (m p).im
      rw [(hre p).1, (hre p).2]
      linarith [show 0 ≤ p.2 from hp.2]
  have h : (between l r g f)ᶜ = {z | z.re ≤ l} ∪ {z | z.im ≤ g z.re} ∪ {z | f z.re ≤ z.im} ∪
      {z | r ≤ z.re} := by
    ext z
    simp only [between, mem_compl_iff, mem_ofPred_eq, mem_union, not_and_or, not_lt]
    tauto
  rw [h]
  refine IsPreconnected.union ⟨r, f r⟩ ?_ ?_ (IsPreconnected.union ⟨l, f l⟩ ?_ ?_
    (IsPreconnected.union ⟨l, g l⟩ ?_ ?_ (convex_halfSpace_re_le l).isPreconnected (key hg).1)
      (key hf).2) (convex_halfSpace_re_ge r).isPreconnected <;> simp

omit hg hf

/-! ### The model embeddings -/

/-- A map that changes the two coordinates separately has the product of the two derivatives for
its determinant. -/
theorem hasFDerivAt_coordinates {f g : ℝ → ℝ} {p q : ℝ} {w : ℂ} (hf : HasDerivAt f p w.re)
    (hg : HasDerivAt g q w.im) : HasFDerivAt (fun z : ℂ => (f z.re : ℂ) + (g z.im : ℂ) * I)
      (reCLM.smulRight (p : ℂ) + imCLM.smulRight ((q : ℂ) * I)) w ∧
    (reCLM.smulRight (p : ℂ) + imCLM.smulRight ((q : ℂ) * I) : ℂ →L[ℝ] ℂ).det = p * q := by
  refine ⟨?_, by rw [FloerAnalysis.det_reCLM_smulRight_add]; simp⟩
  have h1 := (show HasDerivAt _ _ (reCLM w) from hf.ofReal_comp).hasFDerivAt.comp w
    reCLM.hasFDerivAt
  have h2 := (show HasDerivAt _ _ (imCLM w) from hg.ofReal_comp.mul_const I).hasFDerivAt.comp w
    imCLM.hasFDerivAt
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp [mul_comm]

/-- **A quarter of a period.**  A homeomorphism of the closed disc onto the closed region between
the graph of `-cos` and the horizontal axis over `[0, π / 2]`, holomorphic inside, sends `1`, `i`,
`-1` to the corners on the axis and below it. -/
theorem exists_conformal_quarter : ∃ Φ : ℂ → ℂ, ContinuousOn Φ (closedBall 0 1) ∧
    InjOn Φ (closedBall 0 1) ∧ DifferentiableOn ℂ Φ (ball 0 1) ∧
    Φ '' ball 0 1 = between 0 (π / 2) (fun x => -Real.cos x) 0 ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, (Φ z).re ∈ Icc 0 (π / 2) ∧ (Φ z).im ∈ Icc (-1) 0) ∧
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im → (Φ z).re = 0 ∨ (Φ z).im = 0) ∧
    (∀ z : ℂ, ‖z‖ = 1 → z.im ≤ 0 → (Φ z).im = -Real.cos (Φ z).re) ∧
    Φ 1 = ((π / 2 : ℝ) : ℂ) ∧ Φ I = 0 ∧ Φ (-1) = -I := by
  have hπ := Real.pi_pos
  let F : ℝ → ℝ := fun a => Real.arcsin √(a / π)
  let G : ℝ → ℝ := fun b => -√(-b / π)
  let κ : ℂ → ℂ := fun w => (F w.re : ℂ) + (G w.im : ℂ) * I
  have hκ : ∀ w, (κ w).re = F w.re ∧ (κ w).im = G w.im := fun w => by simp [κ]
  have hFc : Continuous F := by fun_prop
  have hGc : Continuous G := by fun_prop
  have hκc : Continuous κ := by fun_prop
  have hs : ∀ {a}, a ≤ π → √(a / π) ≤ 1 := fun h => Real.sqrt_le_one.2 ((div_le_one hπ).2 h)
  have hcos : ∀ a, Real.cos (F a) = √(1 - √(a / π) ^ 2) := fun a => Real.cos_arcsin _
  have him : (κ ∘ ConformalTriangle.model) '' ball 0 1 =
      between 0 (π / 2) (fun x => -Real.cos x) 0 := by
    rw [image_comp, ConformalTriangle.image_ball_model]
    ext z
    constructor
    · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩
      have e : w.re / π + -w.im / π < 1 := by
        rw [← add_div, div_lt_one hπ]; linarith
      have h5 : 0 < w.re / π := div_pos h1 hπ
      have h6 : 0 < -w.im / π := div_pos (neg_pos.2 h2) hπ
      simp only [between, mem_ofPred_eq, hκ, hcos, Real.sq_sqrt h5.le]
      refine ⟨Real.arcsin_pos.2 (Real.sqrt_pos.2 h5), Real.arcsin_lt_pi_div_two.2
        ((Real.sqrt_lt' one_pos).2 (by linarith)), neg_lt_neg (Real.sqrt_lt_sqrt h6.le
          (by linarith)), neg_lt_zero.2 (Real.sqrt_pos.2 h6)⟩
    · rintro ⟨h1, h2, h3, h4⟩
      have hc : Real.cos z.re ^ 2 = 1 - Real.sin z.re ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq z.re]
      have hc0 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
      have hs0 := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)
      have h4' : z.im < 0 := h4
      refine ⟨⟨π * Real.sin z.re ^ 2, -(π * z.im ^ 2)⟩, ⟨by positivity, by
        have := mul_pos hπ (sq_pos_iff.2 h4'.ne)
        linarith, ?_⟩, Complex.ext ?_ ?_⟩
      · show π * Real.sin z.re ^ 2 - -(π * z.im ^ 2) < π
        nlinarith [mul_pos hπ (show 0 < Real.cos z.re ^ 2 - z.im ^ 2 by nlinarith)]
      · rw [(hκ _).1]
        show Real.arcsin √(π * Real.sin z.re ^ 2 / π) = z.re
        rw [mul_div_cancel_left₀ _ hπ.ne', Real.sqrt_sq hs0.le, Real.arcsin_sin (by linarith) h2.le]
      · rw [(hκ _).2]
        show -√(-(-(π * z.im ^ 2)) / π) = z.im
        rw [neg_neg, mul_div_cancel_left₀ _ hπ.ne', Real.sqrt_sq_eq_abs, abs_of_neg h4', neg_neg]
  have hinj : InjOn (κ ∘ ConformalTriangle.model) (closedBall 0 1) := by
    intro a ha b hb h
    rw [mem_closedBall_zero_iff] at ha hb
    obtain ⟨a1, a2, a3⟩ := ConformalTriangle.model_mem ha
    obtain ⟨b1, b2, b3⟩ := ConformalTriangle.model_mem hb
    have e1 : F _ = F _ := (hκ _).1.symm.trans ((congrArg re h).trans (hκ _).1)
    have e2 : G _ = G _ := (hκ _).2.symm.trans ((congrArg im h).trans (hκ _).2)
    refine ConformalTriangle.model_injOn ha hb (Complex.ext ?_ ?_)
    · have h0 : ∀ c : ℂ, -1 ≤ √((ConformalTriangle.model c).re / π) := fun c => by
        linarith [Real.sqrt_nonneg ((ConformalTriangle.model c).re / π)]
      have := Real.injOn_arcsin ⟨h0 a, hs (by linarith)⟩ ⟨h0 b, hs (by linarith)⟩ e1
      exact (div_left_inj' hπ.ne').1
        ((Real.sqrt_inj (div_nonneg a1 hπ.le) (div_nonneg b1 hπ.le)).1 this)
    · exact neg_injective ((div_left_inj' hπ.ne').1 ((Real.sqrt_inj
        (div_nonneg (neg_nonneg.2 a2) hπ.le) (div_nonneg (neg_nonneg.2 b2) hπ.le)).1
          (neg_injective e2)))
  have hF : ∀ a, 0 < a → a < π → ∃ p, 0 < p ∧ HasDerivAt F p a := fun a h0 h1 => by
    have q0 := div_pos h0 hπ
    have q1 : √(a / π) < 1 := (Real.sqrt_lt' one_pos).2 (by rwa [one_pow, div_lt_one hπ])
    have q2 := Real.sqrt_pos.2 q0
    have h2 : HasDerivAt (fun a => √(a / π)) _ a := ((hasDerivAt_id' a).div_const π).sqrt q0.ne'
    refine ⟨_, ?_, HasDerivAt.comp (h₂ := Real.arcsin) a
      (Real.hasDerivAt_arcsin (by linarith) q1.ne) h2⟩
    have : 0 < √(1 - √(a / π) ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    positivity
  have hG : ∀ b, b < 0 → ∃ q, 0 < q ∧ HasDerivAt G q b := fun b h0 => by
    have q0 := div_pos (neg_pos.2 h0) hπ
    have h2 : HasDerivAt G _ b := (((hasDerivAt_id' b).neg.div_const π).sqrt q0.ne').neg
    refine ⟨_, ?_, h2⟩
    rw [neg_div, neg_div, neg_neg]
    positivity
  obtain ⟨L, hL, hLdet⟩ := ConformalTriangle.hasFDerivAt_model_zero
  obtain ⟨-, -, h1, h2, h3⟩ := ConformalTriangle.model_interior (z := 0) (by simp)
  obtain ⟨p, hp, hFp⟩ := hF _ h1 (by linarith)
  obtain ⟨q, hq, hGq⟩ := hG _ h2
  obtain ⟨hK, hKdet⟩ := hasFDerivAt_coordinates hFp hGq
  obtain ⟨Φ, hc, hi, hd, hb, hcl, hup, hlow, e1, e2, e3⟩ :=
    ConformalTriangle.exists_conformal_of_embedding (m := κ ∘ ConformalTriangle.model)
      (hκc.comp ConformalTriangle.continuous_model) hinj
      (him ▸ isOpen_between Real.continuous_cos.neg continuous_const)
      (him ▸ isPreconnected_compl_between Real.continuous_cos.neg continuous_const)
      (hK.comp 0 hL) (by
        show 0 < LinearMap.det (ContinuousLinearMap.toLinearMap _ ∘ₗ L.toLinearMap)
        rw [LinearMap.det_comp]
        exact mul_pos ((mul_pos hp hq).trans_eq hKdet.symm) hLdet)
  obtain ⟨m1, m2, m3⟩ := ConformalTriangle.model_vertices
  have hF0 : F 0 = 0 := by simp [F]
  have hG0 : G 0 = 0 := by simp [G]
  refine ⟨Φ, hc, hi, hd, hb.trans him, fun z hz => ?_, fun z hz hy => ?_, fun z hz hy => ?_,
    e1.trans ?_, e2.trans ?_, e3.trans ?_⟩
  · obtain ⟨w, hw, e⟩ := hcl.le (mem_image_of_mem Φ hz)
    obtain ⟨w1, w2, w3⟩ := ConformalTriangle.model_mem (mem_closedBall_zero_iff.1 hw)
    rw [← e, Function.comp_apply, (hκ _).1, (hκ _).2]
    exact ⟨⟨Real.arcsin_nonneg.2 (Real.sqrt_nonneg _), Real.arcsin_le_pi_div_two _⟩,
      neg_le_neg (hs (by linarith)), neg_nonpos.2 (Real.sqrt_nonneg _)⟩
  · rcases le_total 0 z.re with hx | hx
    · obtain ⟨w, hw, hwy, hwx, e⟩ := (hup z hz hy).1 hx
      exact Or.inr (by rw [e, Function.comp_apply, (hκ _).2,
        ((ConformalTriangle.model_upper hw hwy).2 hwx).1, hG0])
    · obtain ⟨w, hw, hwy, hwx, e⟩ := (hup z hz hy).2 hx
      exact Or.inl (by rw [e, Function.comp_apply, (hκ _).1,
        ((ConformalTriangle.model_upper hw hwy).1 hwx).1, hF0])
  · obtain ⟨w, hw, hwy, e⟩ := hlow z hz hy
    obtain ⟨w1, w2, w3⟩ := ConformalTriangle.model_mem hw.le
    have h := ConformalTriangle.model_lower hw hwy
    rw [e, Function.comp_apply, (hκ _).1, (hκ _).2, hcos, Real.sq_sqrt (div_nonneg w1 hπ.le)]
    refine congrArg (fun s => -√s) ?_
    rw [eq_sub_iff_add_eq, ← add_div, neg_add_eq_sub, h, div_self hπ.ne']
  · refine Complex.ext ?_ ?_ <;> simp [m1, hκ, F, G, hπ.ne']
  · refine Complex.ext ?_ ?_ <;> simp [m2, hκ, F, G]
  · refine Complex.ext ?_ ?_ <;> simp [m3, hκ, F, G, hπ.ne']

/-- **The reflected quarter of a period.**  The same over `[3π / 2, 2π]`, where `1`, `i`, `-1` go to
the corner below the axis and to those on it. -/
theorem exists_conformal_last_quarter : ∃ Φ : ℂ → ℂ, ContinuousOn Φ (closedBall 0 1) ∧
    InjOn Φ (closedBall 0 1) ∧ DifferentiableOn ℂ Φ (ball 0 1) ∧
    Φ '' ball 0 1 = between (3 * π / 2) (2 * π) (fun x => -Real.cos x) 0 ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, (Φ z).re ∈ Icc (3 * π / 2) (2 * π) ∧ (Φ z).im ∈ Icc (-1) 0) ∧
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im → (Φ z).re = 2 * π ∨ (Φ z).im = 0) ∧
    (∀ z : ℂ, ‖z‖ = 1 → z.im ≤ 0 → (Φ z).im = -Real.cos (Φ z).re) ∧
    Φ 1 = ((2 * π : ℝ) : ℂ) - I ∧ Φ I = ((2 * π : ℝ) : ℂ) ∧ Φ (-1) = ((3 * π / 2 : ℝ) : ℂ) := by
  obtain ⟨Φ, hc, hi, hd, hb, hcl, hup, hlow, e1, e2, e3⟩ := exists_conformal_quarter
  let r : ℂ → ℂ := fun z => -conj z
  let Ψ : ℂ → ℂ := fun z => ((2 * π : ℝ) : ℂ) + r (Φ (r z))
  have hr : ∀ z, (r z).re = -z.re ∧ (r z).im = z.im := fun z => by simp [r]
  have hrr : ∀ z, r (r z) = z := fun z => by simp [r]
  have hrn : ∀ z, ‖r z‖ = ‖z‖ := fun z => by simp [r]
  have hrc : Continuous r := by fun_prop
  have hΨ : ∀ z, (Ψ z).re = 2 * π - (Φ (r z)).re ∧ (Ψ z).im = (Φ (r z)).im := fun z => by
    simp [Ψ, r, sub_eq_add_neg]
  have hcos : ∀ z, Real.cos (Ψ z).re = Real.cos (Φ (r z)).re := fun z => by
    rw [(hΨ z).1, Real.cos_two_pi_sub]
  have hmb : MapsTo r (ball 0 1) (ball 0 1) := fun z hz => by simpa [hrn] using hz
  have hmc : MapsTo r (closedBall 0 1) (closedBall 0 1) := fun z hz => by simpa [hrn] using hz
  refine ⟨Ψ, ?_, ?_, ?_, ?_, fun z hz => ?_, fun z hz hy => ?_, fun z hz hy => ?_, ?_, ?_, ?_⟩
  · exact continuousOn_const.add (hrc.comp_continuousOn (hc.comp hrc.continuousOn hmc))
  · intro a ha b hb h
    have h1 := hi (hmc ha) (hmc hb) ((hrr _).symm.trans
      ((congrArg r (add_left_cancel h)).trans (hrr _)))
    rw [← hrr a, h1, hrr]
  · intro z hz
    have h := (DifferentiableAt.comp (g := Φ) (f := Neg.neg) (conj z)
      (hd.differentiableAt (isOpen_ball.mem_nhds (hmb hz))) differentiableAt_id.neg).conj_conj
    rw [Complex.conj_conj] at h
    exact (h.neg.const_add _).differentiableWithinAt
  · ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := hb.le (mem_image_of_mem Φ (hmb hz))
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [(hΨ z).1]; linarith
      · rw [(hΨ z).1]; linarith
      · show -Real.cos _ < _
        rw [hcos, (hΨ z).2]; exact h3
      · rw [(hΨ z).2]; exact h4
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨z, hz, e⟩ := hb.ge (show r (w - ((2 * π : ℝ) : ℂ)) ∈ _ from by
        have h5 : (r (w - ((2 * π : ℝ) : ℂ))).re = 2 * π - w.re := by rw [(hr _).1]; simp
        have h6 : (r (w - ((2 * π : ℝ) : ℂ))).im = w.im := by rw [(hr _).2]; simp
        simp only [between, mem_ofPred_eq, h5, h6, Real.cos_two_pi_sub]
        exact ⟨by linarith, by linarith, h3, h4⟩)
      refine ⟨r z, hmb hz, ?_⟩
      show _ + r (Φ (r (r z))) = w
      rw [hrr, e, hrr, add_sub_cancel]
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hcl _ (hmc hz)
    rw [(hΨ z).1, (hΨ z).2]
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
  · rw [(hΨ z).1, (hΨ z).2]
    exact (hup (r z) ((hrn z).trans hz) (hy.trans_eq (hr z).2.symm)).imp_left fun h => by
      rw [h, sub_zero]
  · rw [hcos, (hΨ z).2]
    exact hlow (r z) ((hrn z).trans hz) ((hr z).2.trans_le hy)
  · simp [Ψ, r, e3, sub_eq_add_neg]
  · simp [Ψ, r, e2]
  · simp only [Ψ, r, map_neg, map_one, neg_neg, e1, conj_ofReal]
    push_cast
    ring

/-- **Half a period.**  A homeomorphism of the closed disc onto the closed region between the
horizontal axis and the graph of `-cos` over `[π / 2, 3π / 2]`, holomorphic inside, sends `1` and
`-1` to the two corners. -/
theorem exists_conformal_half : ∃ Φ : ℂ → ℂ, ContinuousOn Φ (closedBall 0 1) ∧
    InjOn Φ (closedBall 0 1) ∧ DifferentiableOn ℂ Φ (ball 0 1) ∧
    Φ '' ball 0 1 = between (π / 2) (3 * π / 2) 0 (fun x => -Real.cos x) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, (Φ z).re ∈ Icc (π / 2) (3 * π / 2) ∧ (Φ z).im ∈ Icc 0 1) ∧
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im → (Φ z).im = 0) ∧
    (∀ z : ℂ, ‖z‖ = 1 → z.im ≤ 0 → (Φ z).im = -Real.cos (Φ z).re) ∧
    Φ 1 = ((π / 2 : ℝ) : ℂ) ∧ Φ (-1) = ((3 * π / 2 : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  let m : ℂ → ℂ := fun w => ((π - Real.arcsin w.re : ℝ) : ℂ) +
    (((√(1 - w.re ^ 2) - w.im) / 2 : ℝ) : ℂ) * I
  have hm : ∀ w, (m w).re = π - Real.arcsin w.re ∧ (m w).im = (√(1 - w.re ^ 2) - w.im) / 2 :=
    fun w => by simp [m]
  have hmc : Continuous m := by fun_prop
  have hcos : ∀ w, Real.cos (m w).re = -√(1 - w.re ^ 2) := fun w => by
    rw [(hm w).1, Real.cos_pi_sub, Real.cos_arcsin]
  have hre : ∀ {w : ℂ}, ‖w‖ ≤ 1 → -1 ≤ w.re ∧ w.re ≤ 1 := fun h =>
    abs_le.1 ((Complex.abs_re_le_norm _).trans h)
  have him : ∀ {w : ℂ}, ‖w‖ = 1 → (0 ≤ w.im → √(1 - w.re ^ 2) = w.im) ∧
      (w.im ≤ 0 → √(1 - w.re ^ 2) = -w.im) := fun {w} hw => by
    have h := Complex.sq_norm w
    rw [Complex.normSq_apply, hw] at h
    exact ⟨fun h0 => by rw [← Real.sqrt_sq h0]; congr 1; linarith,
      fun h0 => by rw [← Real.sqrt_sq (neg_nonneg.2 h0)]; congr 1; linarith⟩
  have hb : m '' ball 0 1 = between (π / 2) (3 * π / 2) 0 (fun x => -Real.cos x) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_ball_zero_iff] at hw
      have h := Complex.sq_norm w
      rw [Complex.normSq_apply] at h
      have h1 : |w.im| < √(1 - w.re ^ 2) :=
        (Real.lt_sqrt (abs_nonneg _)).2 (by rw [sq_abs]; nlinarith [norm_nonneg w])
      obtain ⟨h2, h3⟩ := abs_lt.1 h1
      obtain ⟨h4, h5⟩ := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hw)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [(hm w).1]; linarith [Real.arcsin_lt_pi_div_two.2 h5]
      · rw [(hm w).1]; linarith [Real.neg_pi_div_two_lt_arcsin.2 h4]
      · rw [(hm w).2]; exact half_pos (by linarith)
      · show _ < -Real.cos _
        rw [hcos, (hm w).2]
        linarith
    · rintro ⟨h1, h2, h3, h4⟩
      have h3' : 0 < z.im := h3
      have h4' : z.im < -Real.cos z.re := h4
      have hs := Real.sin_sq_add_cos_sq z.re
      have hq : √(1 - Real.sin z.re ^ 2) = -Real.cos z.re := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ -Real.cos z.re)]; congr 1; linarith
      refine ⟨⟨Real.sin z.re, -Real.cos z.re - 2 * z.im⟩, ?_, Complex.ext ?_ ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_def, Complex.normSq_apply, Real.sqrt_lt' one_pos]
        show Real.sin z.re * Real.sin z.re +
          (-Real.cos z.re - 2 * z.im) * (-Real.cos z.re - 2 * z.im) < _
        nlinarith
      · rw [(hm _).1]
        show π - Real.arcsin (Real.sin z.re) = z.re
        rw [← Real.sin_pi_sub, Real.arcsin_sin (by linarith) (by linarith), sub_sub_cancel]
      · rw [(hm _).2]
        show (√(1 - Real.sin z.re ^ 2) - (-Real.cos z.re - 2 * z.im)) / 2 = z.im
        rw [hq]
        ring
  have hinj : InjOn m (closedBall 0 1) := by
    intro a ha b hb h
    rw [mem_closedBall_zero_iff] at ha hb
    have e1 := (hm a).1.symm.trans ((congrArg re h).trans (hm b).1)
    have e2 := (hm a).2.symm.trans ((congrArg im h).trans (hm b).2)
    have e3 : a.re = b.re := Real.injOn_arcsin (hre ha) (hre hb) (by linarith)
    rw [e3] at e2
    exact Complex.ext e3 (by linarith)
  have hL : HasFDerivAt m (reCLM.smulRight (-1 : ℂ) + imCLM.smulRight (-(1 / 2) * I)) 0 := by
    have h1 : HasFDerivAt (fun w : ℂ => w.re) reCLM 0 := reCLM.hasFDerivAt
    have h2 : HasFDerivAt (fun w : ℂ => w.im) imCLM 0 := imCLM.hasFDerivAt
    have h3 := ((Real.hasDerivAt_arcsin (x := (0 : ℂ).re) (by simp) (by simp)).comp_hasFDerivAt
      (0 : ℂ) h1).const_sub π
    have h4 := ((((h1.pow 2).const_sub (1 : ℝ)).sqrt (by simp)).fun_sub h2).mul_const (2⁻¹ : ℝ)
    refine ((ofRealCLM.hasFDerivAt.comp (0 : ℂ) h3).fun_add
      ((ofRealCLM.hasFDerivAt.comp (0 : ℂ) h4).mul_const I)).congr_fderiv ?_
    ext v
    simp [div_eq_mul_inv]
    ring
  obtain ⟨Φ, hc, hi, hd, hb', hcl, hup, hlow, e1, -, e3⟩ :=
    ConformalTriangle.exists_conformal_of_embedding hmc hinj
      (hb ▸ isOpen_between continuous_const Real.continuous_cos.neg)
      (hb ▸ isPreconnected_compl_between continuous_const Real.continuous_cos.neg) hL (by
        rw [FloerAnalysis.det_reCLM_smulRight_add]
        norm_num)
  refine ⟨Φ, hc, hi, hd, hb'.trans hb, fun z hz => ?_, fun z hz hy => ?_, fun z hz hy => ?_,
    e1.trans ?_, e3.trans ?_⟩
  · obtain ⟨w, hw, e⟩ := hcl.le (mem_image_of_mem Φ hz)
    rw [mem_closedBall_zero_iff] at hw
    rw [← e, (hm w).1, (hm w).2]
    have h := Complex.sq_norm w
    rw [Complex.normSq_apply] at h
    have h1 : |w.im| ≤ √(1 - w.re ^ 2) := Real.abs_le_sqrt (by nlinarith [norm_nonneg w])
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have h4 : √(1 - w.re ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · linarith [Real.arcsin_le_pi_div_two w.re]
    · linarith [Real.neg_pi_div_two_le_arcsin w.re]
    · linarith
    · linarith
  · obtain ⟨w, hw, hwy, e⟩ : ∃ w : ℂ, ‖w‖ = 1 ∧ 0 ≤ w.im ∧ Φ z = m w := by
      rcases le_total 0 z.re with hx | hx
      · obtain ⟨w, hw, hwy, -, e⟩ := (hup z hz hy).1 hx
        exact ⟨w, hw, hwy, e⟩
      · obtain ⟨w, hw, hwy, -, e⟩ := (hup z hz hy).2 hx
        exact ⟨w, hw, hwy, e⟩
    rw [e, (hm w).2, (him hw).1 hwy, sub_self, zero_div]
  · obtain ⟨w, hw, hwy, e⟩ := hlow z hz hy
    rw [e, hcos, (hm w).2, (him hw).2 hwy]
    ring
  · refine Complex.ext ?_ ?_
    · rw [(hm 1).1]; simp; ring
    · rw [(hm 1).2]; simp
  · refine Complex.ext ?_ ?_
    · rw [(hm _).1]; simp; ring
    · rw [(hm _).2]; simp

end BorderedFloer.FingerTorus
