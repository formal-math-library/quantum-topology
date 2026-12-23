/-
An upright ribbon slides over an upright annulus.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherNotions.KirbyErase.Rising
import Canon.Lemmas.FurtherNotions.KirbyErase.Spread
import Canon.Lemmas.FurtherNotions.KirbyErase.StandardSlide

/-!
# The upright slide

A framed link contains an upright annulus over a circle of the plane and an upright ribbon over a
graph that passes below the circle.  By isotopies and slides the ribbon is moved to a graph that
passes above the circle.

## Main results

* `FurtherNotions.KirbyErase.exists_uprightSlide`
-/

open Set Function Metric Complex Manifold Skein RibbonGraphB FurtherNotions.RelativeHandlebody
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyErase

variable {f g u ℓ : ℝ → ℝ} {s ρ b c d ε δ x : ℝ} {z : ℂ} {Ξ : ℂ → ℂ}

/-- A graph that avoids a disc avoids a larger disc. -/
theorem exists_forall_le_norm (hu : Continuous u) (h : ∀ x, ρ < ‖(x + u x * I : ℂ)‖) :
    ∃ d > ρ, ∀ x, d ≤ ‖(x + u x * I : ℂ)‖ := by
  have hc : Continuous fun x : ℝ => ‖(x + u x * I : ℂ)‖ := by fun_prop
  have h1 : ∀ x : ℝ, ‖x‖ ≤ ‖(x + u x * I : ℂ)‖ := fun x => by
    simpa using abs_re_le_norm (x + u x * I : ℂ)
  obtain ⟨x₀, hx₀⟩ := hc.exists_forall_le
    (Filter.tendsto_atTop_mono h1 (tendsto_norm_cocompact_atTop (E := ℝ)))
  exact ⟨_, h x₀, hx₀⟩

/-- A graph that passes below the origin and avoids a disc passes below the disc. -/
theorem neg_of_abs_lt (hu : Continuous u) (h : ∀ x, d ≤ ‖(x + u x * I : ℂ)‖) (h0 : u 0 < 0)
    (hx : |x| < d) : u x < 0 := by
  by_contra! h1
  obtain ⟨y, hy, hy0⟩ := intermediate_value_uIcc (a := 0) (b := x) hu.continuousOn
    (mem_uIcc.2 (Or.inl ⟨h0.le, h1⟩))
  have h2 := abs_sub_left_of_mem_uIcc hy
  have h3 := h y
  rw [hy0, ofReal_zero, zero_mul, add_zero, norm_real, Real.norm_eq_abs] at h3
  rw [sub_zero, sub_zero] at h2
  linarith

/-- The graph of `f` passes below the disc of radius `ρ`, the graph of `g` above, and they agree
outside the interval `[-s, s]`. -/
structure IsPassage (f g : ℝ → ℝ) (s ρ c : ℝ) : Prop where
  contDiff_left : ContDiff ℝ ∞ f
  contDiff_right : ContDiff ℝ ∞ g
  le : ∀ x, f x ≤ g x
  eq : ∀ x, s ≤ |x| → f x = g x
  lt_norm_left : ∀ x, ρ < ‖(x + f x * I : ℂ)‖
  lt_norm_right : ∀ x, ρ < ‖(x + g x * I : ℂ)‖
  neg : ∀ x, |x| ≤ c → f x < 0
  pos : ∀ x, |x| ≤ c → 0 < g x

/-- The region between the two graphs. -/
def between (f g : ℝ → ℝ) (s : ℝ) : Set ℂ :=
  {z | |z.re| ≤ s ∧ f z.re ≤ z.im ∧ z.im ≤ g z.re}

/-- The region between the two graphs is compact. -/
theorem isCompact_between (hf : Continuous f) (hg : Continuous g) : IsCompact (between f g s) := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-s) s) hf.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-s) s) hg.continuousOn
  refine IsCompact.of_isClosed_subset
    (isCompact_Icc.reProdIm isCompact_Icc (s := Icc (-s) s) (t := Icc (-A) B)) ?_ fun z hz => ?_
  · exact (isClosed_le (continuous_abs.comp continuous_re) continuous_const).inter
      ((isClosed_le (hf.comp continuous_re) continuous_im).inter
        (isClosed_le continuous_im (hg.comp continuous_re)))
  · have h1 := abs_le.1 hz.1
    exact ⟨h1, (abs_le.1 (hA _ h1)).1.trans hz.2.1, hz.2.2.trans (abs_le.1 (hB _ h1)).2⟩

/-- A function whose zero set is the graph of `f` far from the disc, and is mapped near the disc to
the graph of `ℓ - 4`. -/
def bentLine (f ℓ : ℝ → ℝ) (b c : ℝ) (Ξ : ℂ → ℂ) (z : ℂ) : ℝ :=
  (1 - (1 - smoothStep (b ^ 2) (c ^ 2) (z.re ^ 2))) * (z.im - f z.re) +
    (1 - smoothStep (b ^ 2) (c ^ 2) (z.re ^ 2)) * ((Ξ z).im + 4 - ℓ (Ξ z).re)

/-- The function is a mixture of the heights above the two lines, with a weight that is `1` in the
middle and `0` far away. -/
theorem exists_bentLine_eq (hb : 0 < b) (hbc : b < c) (f ℓ : ℝ → ℝ) (Ξ : ℂ → ℂ) (z : ℂ) :
    ∃ t ∈ Icc (0 : ℝ) 1, (|z.re| ≤ b → t = 1) ∧ (c ≤ |z.re| → t = 0) ∧
      bentLine f ℓ b c Ξ z = (1 - t) * (z.im - f z.re) + t * ((Ξ z).im + 4 - ℓ (Ξ z).re) := by
  have h1 : b ^ 2 < c ^ 2 := by nlinarith
  refine ⟨_, ⟨sub_nonneg.2 (smoothStep_le_one _ _ _), sub_le_self _ (smoothStep_nonneg _ _ _)⟩,
    fun h => ?_, fun h => ?_, rfl⟩
  · rw [smoothStep_of_le h1 (by rw [← sq_abs z.re]; exact pow_le_pow_left₀ (abs_nonneg _) h 2),
      sub_zero]
  · rw [smoothStep_of_ge h1 (by rw [← sq_abs z.re]; exact pow_le_pow_left₀ (by linarith) h 2),
      sub_self]

/-- A mixture of two positive numbers is positive. -/
theorem mix_pos {t a b : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - t) * a + t * b := by
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]
    linarith
  · linarith [mul_pos h hb, mul_nonneg (sub_nonneg.2 ht.2) ha.le]

/-- The function of the bent line is rising. -/
theorem IsSpread.isRising_bentLine (h : IsSpread f g ρ b c Ξ) (hf : ContDiff ℝ ∞ f)
    (hℓ : ContDiff ℝ ∞ ℓ) : IsRising (bentLine f ℓ b c Ξ) := by
  refine (isRising_im_sub hf).mix (G₁ := fun z => (Ξ z).im + 4 - ℓ (Ξ z).re)
    (β := fun x => 1 - smoothStep (b ^ 2) (c ^ 2) (x ^ 2)) ⟨?_, fun z => ?_⟩
    (contDiff_const.sub ((contDiff_smoothStep _ _).comp (contDiff_id.pow 2)))
    (fun x => sub_nonneg.2 (smoothStep_le_one _ _ _))
    fun x => sub_le_self _ (smoothStep_nonneg _ _ _)
  · exact ((imCLM.contDiff.comp h.contDiff).add contDiff_const).sub
      (hℓ.comp (reCLM.contDiff.comp h.contDiff))
  · have h1 := (h.contDiff.differentiable (by simp) z).hasFDerivAt
    have h2 : HasFDerivAt (fun w => (Ξ w).im + 4 - ℓ (Ξ w).re) _ z :=
      ((imCLM.hasFDerivAt.comp z h1).add_const 4).sub
        ((hℓ.differentiable (by simp) (Ξ z).re).hasDerivAt.comp_hasFDerivAt z
          (reCLM.hasFDerivAt.comp z h1))
    rw [h2.fderiv]
    obtain ⟨h3, h4⟩ := h.fderiv_I z
    simpa [h3] using h4

/-- The lower graph avoids the disc. -/
theorem IsPassage.norm_lt_of_eq_left (h : IsPassage f g s ρ c) (hz : z.im = f z.re) :
    ρ < ‖z‖ := by
  have h1 := h.lt_norm_left z.re
  rwa [← hz, re_add_im] at h1

/-- The upper graph avoids the disc. -/
theorem IsPassage.norm_lt_of_eq_right (h : IsPassage f g s ρ c) (hz : z.im = g z.re) :
    ρ < ‖z‖ := by
  have h1 := h.lt_norm_right z.re
  rwa [← hz, re_add_im] at h1

/-- The abscissas up to `c`, where the graphs pass below and above the origin, are less than `s`. -/
theorem IsPassage.abs_lt (h : IsPassage f g s ρ c) (hx : |x| ≤ c) : |x| < s := by
  by_contra! h1
  linarith [h.neg x hx, h.pos x hx, h.eq x h1]

/-- The graph of `f` and the bent line have the same signs outside the region. -/
theorem IsPassage.of_mul_bentLine_le (h : IsPassage f g s ρ c) (hΞ : IsSpread f g ρ b c Ξ)
    (hb : 0 < b) (hbc : b < c) (hz : (z.im - f z.re) * bentLine f 0 b c Ξ z ≤ 0) :
    ρ < ‖z‖ ∧ (z ∈ between f g s ∨ z.im - f z.re = 0 ∧ bentLine f 0 b c Ξ z = 0) := by
  obtain ⟨t, ht, -, htc, he⟩ := exists_bentLine_eq hb hbc f 0 Ξ z
  rcases le_or_gt c |z.re| with hc | hc
  · rw [htc hc, sub_zero, one_mul, zero_mul, add_zero] at he
    rw [he] at hz ⊢
    have h1 : z.im - f z.re = 0 := by nlinarith [mul_self_nonneg (z.im - f z.re)]
    exact ⟨h.norm_lt_of_eq_left (by linarith), Or.inr ⟨h1, h1⟩⟩
  · have hf0 := h.neg z.re hc.le
    have hg0 := h.pos z.re hc.le
    have hs := (h.abs_lt hc.le).le
    have he' : bentLine f 0 b c Ξ z = (1 - t) * (z.im - f z.re) + t * ((Ξ z).im + 4) := by
      rw [he, Pi.zero_apply, sub_zero]
    rcases lt_trichotomy z.im (f z.re) with h1 | h1 | h1
    · have h2 := hΞ.im_lt z hc.le h1
      have h3 := mix_pos ht (a := f z.re - z.im) (b := -((Ξ z).im + 4)) (by linarith) (by linarith)
      nlinarith
    · exact ⟨h.norm_lt_of_eq_left h1, Or.inl ⟨hs, h1.ge, by linarith⟩⟩
    · have h2 : (Ξ z).im ≤ -4 := by
        by_contra! h2
        have h3 := mix_pos ht (a := z.im - f z.re) (b := (Ξ z).im + 4) (by linarith) (by linarith)
        nlinarith
      have h3 := hΞ.im_neg z (by linarith)
      refine ⟨not_le.1 fun h4 => ?_, Or.inl ⟨hs, h1.le, by linarith⟩⟩
      linarith [(hΞ.norm_le_iff z).2 h4, (abs_le.1 (abs_im_le_norm (Ξ z))).1]

/-- The graph of `g` and the lifted line have the same signs outside the region. -/
theorem IsPassage.of_bentLine_mul_le (h : IsPassage f g s ρ c) (hΞ : IsSpread f g ρ b c Ξ)
    (hb : 0 < b) (hρb : ρ < b) (hbc : b < c) (hz : bentLine f lift b c Ξ z * (z.im - g z.re) ≤ 0) :
    ρ < ‖z‖ ∧ (z ∈ between f g s ∨ bentLine f lift b c Ξ z = 0 ∧ z.im - g z.re = 0) := by
  obtain ⟨t, ht, htb, htc, he⟩ := exists_bentLine_eq hb hbc f lift Ξ z
  rcases le_or_gt c |z.re| with hc | hc
  · rw [htc hc, sub_zero, one_mul, zero_mul, add_zero] at he
    rw [he] at hz ⊢
    have h1 := h.le z.re
    have h2 : f z.re ≤ z.im := by
      by_contra! h2
      nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 (h2.trans_le h1))]
    have h3 : z.im ≤ g z.re := by
      by_contra! h3
      nlinarith [mul_pos (sub_pos.2 h3) (sub_pos.2 (h1.trans_lt h3))]
    refine ⟨by linarith [abs_re_le_norm z], ?_⟩
    rcases le_or_gt |z.re| s with hs | hs
    · exact Or.inl ⟨hs, h2, h3⟩
    · have h4 := h.eq z.re hs.le
      exact Or.inr ⟨by linarith, by linarith⟩
  · have hf0 := h.neg z.re hc.le
    have hg0 := h.pos z.re hc.le
    have hℓ0 := lift_nonneg (Ξ z).re
    have hℓ8 := lift_le (Ξ z).re
    have h2 : f z.re ≤ z.im := by
      by_contra! h2
      have h3 := hΞ.im_lt z hc.le h2
      have h4 := mix_pos ht (a := f z.re - z.im) (b := -((Ξ z).im + 4 - lift (Ξ z).re))
        (by linarith) (by linarith)
      nlinarith
    have h3 : z.im ≤ g z.re := by
      by_contra! h3
      have h4 := hΞ.lt_im z hc.le h3
      have h5 := mix_pos ht (a := z.im - f z.re) (b := (Ξ z).im + 4 - lift (Ξ z).re)
        (by linarith) (by linarith)
      nlinarith
    refine ⟨not_le.1 fun h4 => ?_, Or.inl ⟨(h.abs_lt hc.le).le, h2, h3⟩⟩
    have h5 := (hΞ.norm_le_iff z).2 h4
    rw [htb (by linarith [abs_re_le_norm z]), sub_self, zero_mul, zero_add, one_mul,
      lift_of_abs_le (by linarith [abs_re_le_norm (Ξ z)])] at he
    rcases h3.eq_or_lt with h6 | h6
    · exact (h.norm_lt_of_eq_right h6).not_ge h4
    · nlinarith [(abs_le.1 (abs_im_le_norm (Ξ z))).2]

/-- In the middle the function is the height of the image above the graph of `ℓ - 4`. -/
theorem bentLine_of_abs_le (hb : 0 < b) (hbc : b < c) (hz : |z.re| ≤ b) :
    bentLine f ℓ b c Ξ z = (Ξ z).im + 4 - ℓ (Ξ z).re := by
  obtain ⟨t, -, htb, -, he⟩ := exists_bentLine_eq hb hbc f ℓ Ξ z
  rw [he, htb hz, sub_self, zero_mul, zero_add, one_mul]

/-- Far from the disc the zero set does not depend on the graph in the middle. -/
theorem IsSpread.bentLine_eq_zero_iff (h : IsSpread f g ρ b c Ξ) (hb : 0 < b) (hbc : b < c)
    (hz : b ≤ ‖z‖) : bentLine f 0 b c Ξ z = 0 ↔ bentLine f lift b c Ξ z = 0 := by
  rcases le_or_gt (9 / 2) |(Ξ z).re| with h1 | h1
  · rw [bentLine, bentLine, lift_of_le_abs h1, Pi.zero_apply]
  · have h2 : |z.re| ≤ b := not_lt.1 fun h2 => by linarith [h.lt_abs_re z h2.le]
    have h3 : 10 < ‖Ξ z‖ := not_le.1 fun h3 => by
      obtain ⟨w, hw, hwz⟩ := h.exists_eq _ h3
      rw [h.injective hwz] at hw
      linarith
    have h4 : 8 < |(Ξ z).im| := by
      by_contra! h4
      have h5 : ‖Ξ z‖ ^ 2 < 10 ^ 2 := by
        rw [Complex.sq_norm, normSq_apply]
        nlinarith [abs_le.1 h4, abs_lt.1 h1]
      exact (lt_of_pow_lt_pow_left₀ 2 (by norm_num) h5).not_gt h3
    have h5 := lift_nonneg (Ξ z).re
    have h6 := lift_le (Ξ z).re
    rw [bentLine_of_abs_le hb hbc h2, bentLine_of_abs_le hb hbc h2, Pi.zero_apply]
    refine iff_of_false (fun h7 => ?_) fun h7 => ?_ <;> rcases lt_abs.1 h4 with h8 | h8 <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {q : ℂ × ℝ → M} {U : Set ℂ}

/-- The slide in the middle. -/
theorem exists_bentSlide [BoundarylessManifold J M] (h : IsSpread f g ρ b c Ξ) (hb : 0 < b)
    (hbc : b < c) (hU : IsOpen U) (hbU : ∀ z, ρ ≤ ‖z‖ → ‖z‖ < b → z ∈ U)
    (hq : ∀ p ∈ U ×ˢ Ioo (-δ) δ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) J ∞ q p)
    (hi : InjOn q (U ×ˢ Ioo (-δ) δ)) (hε : 0 < ε) (hεδ : ε < δ) {L : FramedLink J M}
    (hL : ∀ p ∈ U ×ˢ Ioo (-δ) δ,
      q p ∈ (L : Set M) ↔ |p.2| ≤ ε ∧ (‖p.1‖ = ρ ∨ bentLine f 0 b c Ξ p.1 = 0)) :
    ∃ L' : FramedLink J M,
      Relation.EqvGen (fun K K' => K.IsotopicB K' ∨ IsLinkSlide K K') L L' ∧
      (∀ p ∈ U ×ˢ Ioo (-δ) δ,
        q p ∈ (L' : Set M) ↔ |p.2| ≤ ε ∧ (‖p.1‖ = ρ ∨ bentLine f lift b c Ξ p.1 = 0)) ∧
      ∀ x ∉ q '' (U ×ˢ Ioo (-δ) δ), x ∈ (L' : Set M) ↔ x ∈ (L : Set M) := by
  -- the spread chart
  set P : ℂ × ℝ → ℂ × ℝ := fun p => (Ξ p.1, p.2)
  have hPi : Injective P := fun p p' hp =>
    Prod.ext (h.injective (Prod.mk.inj hp).1) (Prod.mk.inj hp).2
  have hΞd := h.contDiff.differentiable (by simp)
  have hΞb : ∀ z, Bijective (fderiv ℝ Ξ z) := fun z => ⟨h.injective_fderiv z,
    LinearMap.injective_iff_surjective (f := (fderiv ℝ Ξ z : ℂ →ₗ[ℝ] ℂ)).1 (h.injective_fderiv z)⟩
  have hΞl : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ξ z := fun z =>
    isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun w => h.contDiff.contDiffAt)
      (hΞd z).hasFDerivAt (hΞb z)
  have hPl : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ P p := fun p => by
    refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun w =>
      ((h.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)
      ((hΞd p.1).hasFDerivAt.prodMap p (hasFDerivAt_id p.2)) ((hΞb p.1).prodMap bijective_id)
  set R := invFunOn P univ
  have hRP : ∀ p, R (P p) = p := fun p => hPi.injOn.leftInvOn_invFunOn (mem_univ p)
  set V := U ∩ ball 0 b
  have hV : IsOpen V := hU.inter isOpen_ball
  have hVU : V ×ˢ Ioo (-δ) δ ⊆ U ×ˢ Ioo (-δ) δ := prod_mono_left inter_subset_left
  have hD : ∀ p ∈ (Ξ '' V) ×ˢ Ioo (-δ) δ, ∃ p' ∈ V ×ˢ Ioo (-δ) δ, P p' = p := by
    rintro ⟨_, y⟩ ⟨⟨z, hz, rfl⟩, hy⟩
    exact ⟨(z, y), ⟨hz, hy⟩, rfl⟩
  have himage : (q ∘ R) '' ((Ξ '' V) ×ˢ Ioo (-δ) δ) ⊆ q '' (V ×ˢ Ioo (-δ) δ) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨p', hp', rfl⟩ := hD p hp
    exact ⟨p', hp', congrArg q (hRP p').symm⟩
  have hnorm : ∀ z, ‖Ξ z‖ = 3 / 2 ↔ ‖z‖ = ρ := fun z => by
    rw [eq_iff_le_not_lt, eq_iff_le_not_lt, h.norm_le_iff, h.norm_lt_iff]
  have hwalls : ∀ ℓ : ℝ → ℝ, ∀ p ∈ V ×ˢ Ioo (-δ) δ, P p ∈ walls ε ℓ ↔
      |p.2| ≤ ε ∧ (‖p.1‖ = ρ ∨ bentLine f ℓ b c Ξ p.1 = 0) := fun ℓ p hp => by
    rw [bentLine_of_abs_le hb hbc ((abs_re_le_norm _).trans (mem_ball_zero_iff.1 hp.1.2).le),
      ← hnorm]
    refine and_congr_right' (or_congr_right ?_)
    show (Ξ p.1).im = -4 + ℓ (Ξ p.1).re ↔ _
    constructor <;> intro h <;> linarith
  obtain ⟨L', h₁, h₂, h₃⟩ := exists_standardSlide (q := q ∘ R) (D := Ξ '' V) (δ := δ) (ε := ε)
    (isOpen_image_of_isLocalDiffeomorphAt hV fun z _ => hΞl z) (fun w hw => by
      obtain ⟨z, hz, rfl⟩ := h.exists_eq w (mem_closedBall_zero_iff.1 hw.1)
      refine mem_image_of_mem Ξ ⟨hbU z (not_lt.1 fun h1 => hw.2 ?_) hz, mem_ball_zero_iff.2 hz⟩
      exact mem_ball_zero_iff.2 ((h.norm_lt_iff z).2 h1)) (fun p hp => by
      obtain ⟨p', hp', rfl⟩ := hD p hp
      refine IsLocalDiffeomorphAt.comp J M (isLocalDiffeomorphAt_invFunOn isOpen_univ hPi.injOn
        (mem_univ p') (hPl p')) ?_
      show IsLocalDiffeomorphAt _ _ _ q (R (P p'))
      rw [hRP]
      exact hq p' (hVU hp')) (fun p₁ hp₁ p₂ hp₂ hpp => by
      obtain ⟨p₁', hp₁', rfl⟩ := hD p₁ hp₁
      obtain ⟨p₂', hp₂', rfl⟩ := hD p₂ hp₂
      have h1 : q (R (P p₁')) = q (R (P p₂')) := hpp
      rw [hRP, hRP] at h1
      rw [hi (hVU hp₁') (hVU hp₂') h1]) hε hεδ (L := L) fun p hp => by
      obtain ⟨p', hp', rfl⟩ := hD p hp
      rw [hwalls 0 p' hp', ← hL p' (hVU hp'), comp_apply, hRP]
  refine ⟨L', h₁, fun p hp => ?_, fun x hx => h₃ x fun h4 => hx (image_mono hVU (himage h4))⟩
  rcases lt_or_ge ‖p.1‖ b with h4 | h4
  · have hpV : p ∈ V ×ˢ Ioo (-δ) δ := ⟨⟨hp.1, mem_ball_zero_iff.2 h4⟩, hp.2⟩
    have h5 := h₂ (P p) ⟨mem_image_of_mem Ξ hpV.1, hp.2⟩
    rwa [comp_apply, hRP, hwalls lift p hpV] at h5
  · rw [← h.bentLine_eq_zero_iff hb hbc h4, ← hL p hp]
    refine h₃ _ fun h5 => ?_
    obtain ⟨p', hp', h6⟩ := himage h5
    rw [hi (hVU hp') hp h6] at hp'
    exact h4.not_gt (mem_ball_zero_iff.1 hp'.1.2)

/-- A point that is not nearer to the axis than a graph outside the disc is outside the disc. -/
theorem le_norm_of_abs_le (h : ∀ x, d ≤ ‖(x + u x * I : ℂ)‖) (hz : |u z.re| ≤ |z.im|) :
    d ≤ ‖z‖ := by
  refine (h z.re).trans ?_
  rw [norm_add_mul_I, norm_eq_sqrt_sq_add_sq]
  exact Real.sqrt_le_sqrt (add_le_add le_rfl (sq_le_sq.2 hz))

end FurtherNotions.KirbyErase

namespace FurtherNotions.KirbyErase

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **The upright slide.**  A framed link is in a chart an upright annulus over the circle of radius
`ρ` and an upright ribbon over the graph of `f`, which passes below the circle.  The graph of `g`
passes above the circle, agrees with the graph of `f` outside an interval, and the chart contains
the region between the graphs, outside the circle.  By isotopies and slides the ribbon is moved to
the graph of `g`, and nothing changes outside the chart. -/
theorem exists_uprightSlide {q : ℂ × ℝ → M} {U : Set ℂ} {δ ε ρ s : ℝ} {f g : ℝ → ℝ} (hU : IsOpen U)
    (hq : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ q (U ×ˢ Ioo (-δ) δ)) (hi : InjOn q (U ×ˢ Ioo (-δ) δ))
    (hd : ∀ p ∈ U ×ˢ Ioo (-δ) δ, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) q p)) (hε : 0 < ε)
    (hεδ : ε < δ) (hρ : 0 < ρ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfg : ∀ x, f x ≤ g x)
    (hs : ∀ x, s ≤ |x| → f x = g x) (hfρ : ∀ x, ρ < ‖(x + f x * I : ℂ)‖)
    (hgρ : ∀ x, ρ < ‖(x + g x * I : ℂ)‖) (hf0 : f 0 < 0) (hg0 : 0 < g 0)
    (hUfg : ∀ z : ℂ, |z.re| ≤ s → f z.re ≤ z.im → z.im ≤ g z.re → ρ ≤ ‖z‖ → z ∈ U)
    {L : FramedLink (𝓡 3) M} (hL : ∀ z ∈ U, ∀ y, |y| < δ →
      (q (z, y) ∈ (L : Set M) ↔ |y| ≤ ε ∧ (‖z‖ = ρ ∨ z.im = f z.re))) :
    ∃ L' : FramedLink (𝓡 3) M,
      Relation.EqvGen (fun K K' => K.IsotopicB K' ∨ IsLinkSlide K K') L L' ∧
      (∀ z ∈ U, ∀ y, |y| < δ →
        (q (z, y) ∈ (L' : Set M) ↔ |y| ≤ ε ∧ (‖z‖ = ρ ∨ z.im = g z.re))) ∧
      ∀ x, x ∉ q '' (U ×ˢ Ioo (-δ) δ) → (x ∈ (L' : Set M) ↔ x ∈ (L : Set M)) := by
  have := L.isManifold
  obtain ⟨d₁, hd₁, hfd⟩ := exists_forall_le_norm hf.continuous hfρ
  obtain ⟨d₂, hd₂, hgd⟩ := exists_forall_le_norm hg.continuous hgρ
  obtain ⟨b, hb, hb'⟩ := exists_between (lt_min hd₁ hd₂)
  obtain ⟨c, hc, hc'⟩ := exists_between hb'
  have hfd' := fun x => (min_le_left d₁ d₂).trans (hfd x)
  have hgd' := fun x => (min_le_right d₁ d₂).trans (hgd x)
  set d := min d₁ d₂
  have hP : IsPassage f g s ρ c := by
    refine ⟨hf, hg, hfg, hs, hfρ, hgρ, fun x hx => neg_of_abs_lt hf.continuous hfd' hf0
      (hx.trans_lt hc'), fun x hx => ?_⟩
    refine neg_neg_iff_pos.1 (neg_of_abs_lt (u := fun x => -g x) (d := d) hg.continuous.neg
      (fun x => ?_) (neg_neg_iff_pos.2 hg0) (hx.trans_lt hc'))
    refine (hgd' x).trans_eq ?_
    rw [norm_add_mul_I, norm_add_mul_I, neg_sq]
  obtain ⟨Ξ, hΞ⟩ := exists_isSpread hρ hb hc hc' hP.neg hP.pos hfd' hgd'
  have hb0 := hρ.trans hb
  have hq' : ∀ p ∈ U ×ˢ Ioo (-δ) δ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ q p := fun p hp => by
    have hO := hU.prod (isOpen_Ioo (a := -δ) (b := δ))
    let A : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) q p
    exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (Filter.eventually_of_mem (hO.mem_nhds hp) fun y hy => hq.contMDiffAt (hO.mem_nhds hy))
      ⟨hd p hp, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := A.toLinearMap) (by simp)).1 (hd p hp)⟩
  have hK := isCompact_between (s := s) hf.continuous hg.continuous
  have hKU : ∀ z ∈ between f g s, ρ ≤ ‖z‖ → z ∈ U := fun z hz => hUfg z hz.1 hz.2.1 hz.2.2
  obtain ⟨L₁, h₁, hL₁, hL₁'⟩ := exists_isotopicB_rising (isRising_im_sub hf)
    (hΞ.isRising_bentLine hf contDiff_const) hU hq' hi hε hεδ hK hKU
    (fun z hz => hP.of_mul_bentLine_le hΞ hb0 hc hz) (L := L) fun p hp => by
      rw [sub_eq_zero]
      exact hL p.1 hp.1 p.2 (abs_lt.2 hp.2)
  obtain ⟨L₂, h₂, hL₂, hL₂'⟩ := exists_bentSlide hΞ hb0 hc hU (fun z hz hzb => by
    have h1 : |z.re| ≤ c := (abs_re_le_norm z).trans (hzb.trans hc).le
    have h2 := hP.neg z.re h1
    have h3 := hP.pos z.re h1
    refine hUfg z (hP.abs_lt h1).le (not_lt.1 fun h4 => ?_) (not_lt.1 fun h4 => ?_) hz
    · linarith [le_norm_of_abs_le hfd' (z := z) (by
        rw [abs_of_neg h2, abs_of_neg (h4.trans h2)]
        linarith)]
    · linarith [le_norm_of_abs_le hgd' (z := z) (by
        rw [abs_of_pos h3, abs_of_pos (h3.trans h4)]
        exact h4.le)]) hq' hi hε hεδ hL₁
  obtain ⟨L₃, h₃, hL₃, hL₃'⟩ := exists_isotopicB_rising (hΞ.isRising_bentLine hf contDiff_lift)
    (isRising_im_sub hg) hU hq' hi hε hεδ hK hKU
    (fun z hz => hP.of_bentLine_mul_le hΞ hb0 hb hc hz) hL₂
  refine ⟨L₃, .trans _ _ _ (.rel _ _ (Or.inl h₁)) (.trans _ _ _ h₂ (.rel _ _ (Or.inl h₃))),
    fun z hz y hy => ?_, fun x hx => (hL₃' x hx).trans ((hL₂' x hx).trans (hL₁' x hx))⟩
  rw [hL₃ (z, y) ⟨hz, abs_lt.1 hy⟩, sub_eq_zero]

end FurtherNotions.KirbyErase

end
