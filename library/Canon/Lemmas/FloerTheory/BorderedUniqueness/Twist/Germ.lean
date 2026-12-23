/-
Germs on the sides of a line made compactly supported isotopies that fix the line.
-/
import Canon.Lemmas.Jordan.LineGerm

/-!
# Straightening across a line

An injective germ at the origin of the plane that keeps the real line, its direction and its two
sides extends to a homeomorphism of the plane with compact support.  Followed by the inverse of
its restriction to the line, damped away from it, that homeomorphism fixes the line pointwise, and
still carries the curve on which the germ is imaginary into the imaginary axis.  Alexander's trick
joins it to the identity through homeomorphisms fixing the line.

## Main results

* `FloerTheory.BorderedUniqueness.exists_axisStraightening`: the homeomorphism.
* `FloerTheory.BorderedUniqueness.continuous_alexander`: Alexander's isotopy.
-/

noncomputable section

open Set Metric Filter Topology

namespace FloerTheory.BorderedUniqueness

/-- A plane map that keeps the height and is increasing along each horizontal line. -/
theorem exists_homeomorph_horizontal {A : ℂ → ℝ} (hA : Continuous A)
    (hmono : ∀ y : ℝ, StrictMono fun x : ℝ => A ⟨x, y⟩) {R : ℝ} (hR : 0 ≤ R)
    (hout : ∀ z : ℂ, R ≤ |z.re| → A z = z.re) :
    ∃ K : ℂ ≃ₜ ℂ, ∀ z, K z = ⟨A z, z.im⟩ := by
  set K : ℂ → ℂ := fun z => ⟨A z, z.im⟩ with hK
  have hKc : Continuous K := by
    have : K = fun z => (A z : ℂ) + z.im * Complex.I := funext fun z => Complex.ext (by simp [hK])
      (by simp [hK])
    rw [this]
    fun_prop
  have hbij : Function.Bijective K := by
    refine ⟨fun z w e => ?_, fun v => ?_⟩
    · have him : z.im = w.im := by simpa [hK] using congrArg Complex.im e
      refine Complex.ext ((hmono z.im).injective ?_) him
      show A ⟨z.re, z.im⟩ = A ⟨w.re, z.im⟩
      rw [Complex.eta, him, Complex.eta]
      exact congrArg Complex.re e
    · set L := R + |v.re| with hL
      have hc : Continuous fun x : ℝ => A ⟨x, v.im⟩ := by
        have : (fun x : ℝ => A ⟨x, v.im⟩) = fun x : ℝ => A ((x : ℂ) + v.im * Complex.I) :=
          funext fun x => congrArg A (Complex.ext (by simp) (by simp))
        rw [this]
        fun_prop
      have h1 : A ⟨-L, v.im⟩ = -L := hout _ (by
        show R ≤ |-L|
        rw [abs_neg, abs_of_nonneg (by positivity)]
        linarith [abs_nonneg v.re])
      have h2 : A ⟨L, v.im⟩ = L := hout _ (by
        show R ≤ |L|
        rw [abs_of_nonneg (by positivity)]
        linarith [abs_nonneg v.re])
      have hmem : v.re ∈ Icc (A ⟨-L, v.im⟩) (A ⟨L, v.im⟩) :=
        ⟨by rw [h1]; linarith [neg_abs_le v.re], by rw [h2]; linarith [le_abs_self v.re]⟩
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -L ≤ L by linarith [abs_nonneg v.re])
        hc.continuousOn hmem
      exact ⟨⟨x, v.im⟩, Complex.ext hx rfl⟩
  have hopen : IsOpenMap K := fun W hW =>
    Complex.isOpen_image_of_continuousOn_of_injOn hW hKc.continuousOn hbij.1.injOn
  exact ⟨(Equiv.ofBijective K hbij).toHomeomorphOfContinuousOpen hKc hopen, fun z => rfl⟩

/-- **A germ on the sides of the line straightens with the line fixed.**  The homeomorphism fixes
the line and moves no point off a square; the germ is imaginary exactly on the image of the
imaginary axis, and keeps its height. -/
theorem exists_axisStraightening {h : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hc : ContinuousOn h (closedBall 0 r)) (hi : InjOn h (closedBall 0 r)) (h0 : h 0 = 0)
    (hup : ∀ z ∈ closedBall (0 : ℂ) r, 0 < z.im → 0 < (h z).im)
    (hdown : ∀ z ∈ closedBall (0 : ℂ) r, z.im < 0 → (h z).im < 0)
    (hline : ∀ z ∈ closedBall (0 : ℂ) r, z.im = 0 → (h z).im = 0)
    (hR : MapsTo h (closedBall 0 r) (ball 0 R))
    (hdir : (h ((-r : ℝ) : ℂ)).re < (h ((r : ℝ) : ℂ)).re) :
    ∃ ψ : ℂ ≃ₜ ℂ, (∀ z : ℂ, z.im = 0 → ψ z = z) ∧
      (∀ z : ℂ, R ≤ |z.re| ∨ R ≤ |z.im| → ψ z = z) ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), (h (ψ w)).im = w.im ∧ ((h (ψ w)).re = 0 ↔ w.re = 0) := by
  obtain ⟨Φ, hΦ, hΦout, hΦline⟩ :=
    Jordan.exists_homeomorph_extend_lineGerm hr hrR hc hi hup hdown hline hR hdir
  have hR0 : 0 < R := hr.trans hrR
  set f : ℝ → ℝ := fun x => (Φ x).re with hf
  have hfc : Continuous f := Complex.continuous_re.comp (Φ.continuous.comp Complex.continuous_ofReal)
  have hfv : ∀ x : ℝ, Φ x = f x := fun x =>
    Complex.ext (by simp [hf]) (by simpa using (hΦline x).2 (Complex.ofReal_im x))
  have hfi : Function.Injective f := fun x y e =>
    Complex.ofReal_injective (Φ.injective (by rw [hfv, hfv, e]))
  have hfout : ∀ x : ℝ, R ≤ |x| → f x = x := fun x hx => by
    simp [hf, hΦout (x : ℂ) (by simpa using hx)]
  have hfm : StrictMono f := by
    refine (hfc.strictMono_of_inj hfi).resolve_right fun ha => ?_
    have := ha (show R < R + 1 by linarith)
    rw [hfout R (le_abs_self R), hfout (R + 1) (le_trans (by linarith) (le_abs_self _))] at this
    linarith
  set f' : ℝ → ℝ := fun y => (Φ.symm y).re with hf'
  have hf'v : ∀ y : ℝ, Φ.symm y = f' y := fun y => by
    refine Complex.ext (by simp [hf']) ?_
    rw [Complex.ofReal_im]
    exact (hΦline _).1 (by simp)
  have hff' : ∀ y : ℝ, f (f' y) = y := fun y => by
    have := hfv (f' y)
    rw [← hf'v, Homeomorph.apply_symm_apply] at this
    exact (Complex.ofReal_injective this).symm
  have hf'm : StrictMono f' := fun x y hxy => hfm.lt_iff_lt.1 (by rwa [hff', hff'])
  have hf'c : Continuous f' :=
    Complex.continuous_re.comp (Φ.symm.continuous.comp Complex.continuous_ofReal)
  have hf'f : ∀ x : ℝ, f' (f x) = x := fun x => hfi (hff' (f x))
  have hf'out : ∀ x : ℝ, R ≤ |x| → f' x = x := fun x hx => hfi ((hff' x).trans (hfout x hx).symm)
  have hf'0 : f' 0 = 0 := by
    refine hfi ((hff' 0).trans ?_)
    have := hΦ (mem_closedBall_self hr.le)
    rw [h0] at this
    simp [hf, this]
  set u : ℝ → ℝ := fun y => min (|y| / R) 1 with hu
  have hu01 : ∀ y, 0 ≤ u y ∧ u y ≤ 1 := fun y => ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  set A : ℂ → ℝ := fun z => (1 - u z.im) * f' z.re + u z.im * z.re with hA
  have hAc : Continuous A := by
    have : Continuous u := by fun_prop
    fun_prop
  have hAm : ∀ y : ℝ, StrictMono fun x : ℝ => A ⟨x, y⟩ := fun y x x' hx => by
    have h1 := hf'm hx
    show (1 - u y) * f' x + u y * x < (1 - u y) * f' x' + u y * x'
    rcases eq_or_lt_of_le (hu01 y).1 with e | e
    · rw [← e]; linarith
    · nlinarith [mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 (hu01 y).2)]
  have hAout : ∀ z : ℂ, R ≤ |z.re| → A z = z.re := fun z hz => by
    simp only [hA, hf'out _ hz]; ring
  have hAhigh : ∀ z : ℂ, R ≤ |z.im| → A z = z.re := fun z hz => by
    have : u z.im = 1 := min_eq_right (by rwa [le_div_iff₀ hR0, one_mul])
    simp [hA, this]
  have hA0 : ∀ y : ℝ, A ⟨0, y⟩ = 0 := fun y => by simp [hA, hf'0]
  obtain ⟨K, hK⟩ := exists_homeomorph_horizontal hAc hAm hR0.le hAout
  refine ⟨(Φ.trans K).symm, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · rw [Homeomorph.symm_apply_eq]
    have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz)
    rw [Homeomorph.trans_apply, hK, hzr, hfv]
    refine Complex.ext ?_ rfl
    simp [hA, hu, hf'f]
  · rw [Homeomorph.symm_apply_eq]
    have hn : R ≤ ‖z‖ := hz.elim (fun w => w.trans (Complex.abs_re_le_norm z))
      fun w => w.trans (Complex.abs_im_le_norm z)
    rw [Homeomorph.trans_apply, hK, hΦout z hn]
    exact Complex.ext (hz.elim (hAout z) (hAhigh z)).symm rfl
  · set ψ := (Φ.trans K).symm with hψ
    have hψ0 : ψ 0 = 0 := by
      rw [hψ, Homeomorph.symm_apply_eq, Homeomorph.trans_apply, hK,
        hΦ (mem_closedBall_self hr.le), h0]
      exact Complex.ext (by simp [hA, hf'0]) rfl
    filter_upwards [ψ.continuous.continuousAt.preimage_mem_nhds
      (show closedBall (0 : ℂ) r ∈ 𝓝 (ψ 0) by rw [hψ0]; exact closedBall_mem_nhds _ hr)] with w hw
    have hKw : K (h (ψ w)) = w := by
      rw [← hΦ hw]
      exact (Φ.trans K).apply_symm_apply w
    rw [hK] at hKw
    have him : (h (ψ w)).im = w.im := by simpa using congrArg Complex.im hKw
    have hre : A (h (ψ w)) = w.re := by simpa using congrArg Complex.re hKw
    refine ⟨him, fun e => ?_, fun e => ?_⟩
    · rw [← hre, show h (ψ w) = ⟨0, (h (ψ w)).im⟩ from Complex.ext e rfl]
      exact hA0 _
    · refine (hAm (h (ψ w)).im).injective ?_
      show A ⟨(h (ψ w)).re, (h (ψ w)).im⟩ = A ⟨0, (h (ψ w)).im⟩
      rw [Complex.eta, hA0, hre, e]

/-- Alexander's isotopy of a map of the plane, the identity at time one. -/
def alexander (ψ : ℂ → ℂ) (τ : ℝ) (z : ℂ) : ℂ :=
  z + (1 - τ) • (ψ ((1 - τ)⁻¹ • z) - (1 - τ)⁻¹ • z)

theorem alexander_zero (ψ : ℂ → ℂ) (z : ℂ) : alexander ψ 0 z = ψ z := by
  simp [alexander]

theorem alexander_one (ψ : ℂ → ℂ) (z : ℂ) : alexander ψ 1 z = z := by
  simp [alexander]

/-- Where the map is fixed so is the isotopy. -/
theorem alexander_eq_self {ψ : ℂ → ℂ} {τ : ℝ} {z : ℂ} (h : ψ ((1 - τ)⁻¹ • z) = (1 - τ)⁻¹ • z) :
    alexander ψ τ z = z := by
  rw [alexander, h, sub_self, smul_zero, add_zero]

/-- A map with the line fixed and support in a square gives an isotopy with the same. -/
theorem alexander_eq_self_of_fixed {ψ : ℂ → ℂ} {R : ℝ}
    (h : ∀ z : ℂ, z.im = 0 ∨ R ≤ |z.re| ∨ R ≤ |z.im| → ψ z = z) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {z : ℂ} (hz : z.im = 0 ∨ R ≤ |z.re| ∨ R ≤ |z.im|) : alexander ψ τ z = z := by
  rcases eq_or_lt_of_le hτ.2 with rfl | h1
  · exact alexander_one ψ z
  refine alexander_eq_self (h _ ?_)
  have hs : (1 : ℝ) ≤ (1 - τ)⁻¹ := (one_le_inv₀ (by linarith)).2 (by linarith [hτ.1])
  have key : ∀ x : ℝ, R ≤ |x| → R ≤ |(1 - τ)⁻¹ * x| := fun x hx => by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (1 - τ)⁻¹)]
    exact hx.trans (le_mul_of_one_le_left (abs_nonneg x) hs)
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  rcases hz with e | e | e
  exacts [Or.inl (by rw [e, mul_zero]), Or.inr (Or.inl (key _ e)), Or.inr (Or.inr (key _ e))]

/-- Inverse maps give inverse isotopies. -/
theorem alexander_alexander {ψ ψ' : ℂ → ℂ} (h : ∀ z, ψ' (ψ z) = z) (τ : ℝ) (z : ℂ) :
    alexander ψ' τ (alexander ψ τ z) = z := by
  rcases eq_or_ne τ 1 with rfl | hτ
  · simp [alexander_one]
  have hs : (1 - τ) ≠ 0 := sub_ne_zero.2 (Ne.symm hτ)
  have key : ∀ (g : ℂ → ℂ) (w : ℂ), alexander g τ w = (1 - τ) • g ((1 - τ)⁻¹ • w) := fun g w => by
    rw [alexander, smul_sub, smul_inv_smul₀ hs, add_sub_cancel]
  rw [key, key, inv_smul_smul₀ hs, h, smul_inv_smul₀ hs]

/-- **Alexander's isotopy is continuous up to time one.** -/
theorem continuous_alexander {ψ : ℂ → ℂ} (hψ : Continuous ψ) {R : ℝ}
    (hout : ∀ z : ℂ, R ≤ ‖z‖ → ψ z = z) :
    Continuous fun p : ℝ × ℂ => alexander ψ p.1 p.2 := by
  have hD : Continuous fun z => ψ z - z := hψ.sub continuous_id
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hD.continuousOn
  have hbd : ∀ z, ‖ψ z - z‖ ≤ max B 0 := fun z => by
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · exact (hB z hz).trans (le_max_left _ _)
    · rw [hout z (le_of_lt (by simpa using hz)), sub_self, norm_zero]
      exact le_max_right _ _
  refine continuous_iff_continuousAt.2 fun ⟨τ₀, z₀⟩ => ?_
  rcases eq_or_ne τ₀ 1 with rfl | hτ
  · rw [ContinuousAt, alexander_one]
    have h1 : Tendsto (fun p : ℝ × ℂ => p.2) (𝓝 (1, z₀)) (𝓝 z₀) := continuous_snd.tendsto _
    have h2 : Tendsto (fun p : ℝ × ℂ => (1 - p.1) • (ψ ((1 - p.1)⁻¹ • p.2) - (1 - p.1)⁻¹ • p.2))
        (𝓝 (1, z₀)) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun p : ℝ × ℂ => |1 - p.1| * max B 0) (fun p => ?_) ?_
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hbd _) (abs_nonneg _)
      · have : Continuous fun p : ℝ × ℂ => |1 - p.1| * max B 0 := by fun_prop
        simpa using this.tendsto (1, z₀)
    simpa [alexander] using h1.add h2
  · have hs : (1 - τ₀) ≠ 0 := sub_ne_zero.2 (Ne.symm hτ)
    have hk : ContinuousAt (fun p : ℝ × ℂ => (1 - p.1)⁻¹ • p.2) (τ₀, z₀) :=
      ((continuousAt_const.sub continuousAt_fst).inv₀ hs).smul continuousAt_snd
    exact continuousAt_snd.add
      ((continuousAt_const.sub continuousAt_fst).smul ((hψ.continuousAt.comp hk).sub hk))

end FloerTheory.BorderedUniqueness
