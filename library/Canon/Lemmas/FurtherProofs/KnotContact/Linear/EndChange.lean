/-
Changes of the coordinates at the ends of the half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndBounds
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# Changes of coordinates at the ends

An automorphism of the half plane carries ends to ends.  In the coordinates of strips it tends
exponentially to a translation of the strip, or to the exchange of its ends and a translation.  Such
a change of coordinates keeps bounds on all derivatives, and exponential decay.

## Main definitions

* `KnotContact.flipStrip`: the exchange of the ends of the strip.
* `KnotContact.IsStripChange σ b φ`: the changes of coordinates at the end `σ`.

## Main results

* `KnotContact.IsStripChange.isEndBounded_comp`, `KnotContact.IsStripChange.isExpDecaying_comp`
* `KnotContact.exists_isStripChange`: maps of the half plane in the coordinates of strips.
-/

open Set
open scoped ContDiff
open Complex (I)
open FloerAnalysis (HasUniformDerivBounds)

noncomputable section

namespace KnotContact

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {σ R : ℝ} {b : Bool} {φ : ℂ → ℂ}
  {f : ℂ → F}

/-- The exchange of the ends of the strip, or the identity. -/
def flipStrip (b : Bool) (w : ℂ) : ℂ :=
  bif b then Real.pi * I - w else w

/-- The angle after the exchange of the ends of the strip. -/
def flipAngle (b : Bool) (θ : ℝ) : ℝ :=
  bif b then Real.pi - θ else θ

theorem flipAngle_im (b : Bool) (w : ℂ) : flipAngle b w.im = (flipStrip b w).im := by
  cases b <;> simp [flipAngle, flipStrip]

theorem mapsTo_flipAngle (b : Bool) : MapsTo (flipAngle b) (Icc 0 Real.pi) (Icc 0 Real.pi) :=
  fun θ hθ => by
    cases b
    exacts [hθ, ⟨sub_nonneg.2 hθ.2, sub_le_self _ hθ.1⟩]

theorem contDiff_flipAngle (b : Bool) : ContDiff ℝ ∞ (flipAngle b) := by
  cases b
  exacts [contDiff_id, contDiff_const.sub contDiff_id]

/-- The end to which the end `σ` goes. -/
def flipSign (b : Bool) (σ : ℝ) : ℝ :=
  bif b then -σ else σ

theorem flipSign_eq (b : Bool) (hσ : σ = 1 ∨ σ = -1) : flipSign b σ = 1 ∨ flipSign b σ = -1 := by
  cases b <;> rcases hσ with rfl | rfl <;> simp [flipSign]

theorem flipStrip_mem (b : Bool) {w : ℂ} (hw : w ∈ endStrip) : flipStrip b w ∈ endStrip := by
  obtain ⟨h1, h2⟩ := hw
  cases b
  · exact ⟨h1, h2⟩
  · constructor <;> simp [flipStrip] <;> linarith

theorem contDiff_flipStrip (b : Bool) : ContDiff ℝ ∞ (flipStrip b) := by
  cases b
  exacts [contDiff_id, contDiff_const.sub contDiff_id]

theorem hasFDerivAt_flipStrip (b : Bool) (w : ℂ) :
    HasFDerivAt (flipStrip b) (flipSign b 1 • ContinuousLinearMap.id ℝ ℂ) w := by
  cases b
  · exact (hasFDerivAt_id w).congr_fderiv (by ext; simp [flipSign])
  · exact ((hasFDerivAt_id w).const_sub _).congr_fderiv (by ext; simp [flipSign])

theorem flipSign_mul_re (b : Bool) (σ : ℝ) (w : ℂ) :
    flipSign b σ * (flipStrip b w).re = σ * w.re := by
  cases b <;> simp [flipSign, flipStrip]

/-- The map `φ` is a change of coordinates at the end `σ` of the strip: it tends exponentially to a
translation, after the exchange of the ends if `b` is true. -/
structure IsStripChange (σ : ℝ) (b : Bool) (φ : ℂ → ℂ) : Prop where
  /-- The strip goes to itself. -/
  mapsTo : ∃ R, MapsTo φ (stripTail σ R) endStrip
  /-- The map is smooth. -/
  contDiffOn : ∃ R, ContDiffOn ℝ ∞ φ (stripTail σ R)
  /-- It tends to a translation. -/
  limit : ∃ γ : ℝ, IsExpDecaying σ fun w => φ w - flipStrip b w - γ

theorem IsEndBounded.exists_contDiffOn (hf : IsEndBounded σ f) :
    ∃ R, ContDiffOn ℝ ∞ f {w ∈ endStrip | R ≤ σ * w.re} := by
  obtain ⟨R, hR⟩ := hf
  exact ⟨R + 1, (hR.1 ()).mono fun w hw => ⟨hw.1, (lt_add_one R).trans_le hw.2⟩⟩

theorem isEndBounded_const (σ : ℝ) (c : F) : IsEndBounded σ fun _ => c :=
  ⟨0, .of_const fun _ => le_rfl⟩

namespace IsStripChange

/-- The difference from the limit is bounded with all derivatives. -/
theorem isEndBounded_sub (h : IsStripChange σ b φ) (hσ : σ = 1 ∨ σ = -1) :
    IsEndBounded σ fun w => φ w - flipStrip b w := by
  obtain ⟨R, hR⟩ := h.contDiffOn
  obtain ⟨γ, hγ⟩ := h.limit
  simpa using (hγ.isEndBounded hσ ((hR.sub (contDiff_flipStrip b).contDiffOn).sub
    contDiffOn_const)).add (isEndBounded_const σ (γ : ℂ))

/-- Far out points go far out. -/
theorem exists_bound (h : IsStripChange σ b φ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ B R : ℝ, ∀ w ∈ stripTail σ R, φ w ∈ endStrip ∧
      |flipSign b σ * (φ w).re - σ * w.re| ≤ B := by
  obtain ⟨R₁, h₁⟩ := h.isEndBounded_sub hσ
  obtain ⟨R₂, h₂⟩ := h.mapsTo
  obtain ⟨B, -, hB⟩ := h₁.exists_norm_le
  refine ⟨B, max R₁ R₂, fun w hw => ⟨h₂ (stripTail_subset (le_max_right _ _) hw), ?_⟩⟩
  refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans
    (hB () w (stripTail_subset (le_max_left _ _) hw)))
  rw [Complex.sub_re, ← flipSign_mul_re b σ w, ← mul_sub, abs_mul]
  rcases flipSign_eq b hσ with h | h <;> simp [h]

/-- The derivative is bounded with all derivatives. -/
theorem hasUniformDerivBounds_fderivWithin (h : IsStripChange σ b φ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ R, ContDiffOn ℝ ∞ φ (stripTail σ R) ∧ HasUniformDerivBounds ⊤
      (fun _ : Unit => fderivWithin ℝ φ (stripTail σ R)) (stripTail σ R) := by
  obtain ⟨R₁, h₁⟩ := h.isEndBounded_sub hσ
  obtain ⟨R₂, h₂⟩ := h.contDiffOn
  have hs := uniqueDiffOn_stripTail σ (max R₁ R₂)
  have hφ := h₂.mono (stripTail_subset (le_max_right R₁ R₂))
  have hb := h₁.mono (stripTail_subset (le_max_left R₁ R₂)) hs (uniqueDiffOn_stripTail _ _)
  refine ⟨_, hφ, ((hb.fderivWithin hs le_top).add (HasUniformDerivBounds.of_const
    (c := fun _ => flipSign b 1 • ContinuousLinearMap.id ℝ ℂ) fun _ => le_rfl) hs).congr
      fun _ w hw => ?_⟩
  have h3 := (hφ w hw).differentiableWithinAt (by simp)
  exact eq_add_of_sub_eq ((h3.hasFDerivWithinAt.sub
    (hasFDerivAt_flipStrip b w).hasFDerivWithinAt).fderivWithin (hs w hw)).symm

/-- **Bounds on all derivatives** do not depend on the coordinate. -/
theorem isEndBounded_comp (h : IsStripChange σ b φ) (hσ : σ = 1 ∨ σ = -1)
    (hf : IsEndBounded (flipSign b σ) f) : IsEndBounded σ fun w => f (φ w) := by
  obtain ⟨B, R₀, hB⟩ := h.exists_bound hσ
  obtain ⟨R₁, h₁, h₁'⟩ := h.hasUniformDerivBounds_fderivWithin hσ
  obtain ⟨R₂, h₂⟩ := hf
  set N := max (max R₀ R₁) (R₂ + B)
  have hs := uniqueDiffOn_stripTail σ N
  have ht := uniqueDiffOn_stripTail (flipSign b σ) R₂
  have hN : stripTail σ N ⊆ stripTail σ R₁ :=
    stripTail_subset ((le_max_right R₀ R₁).trans (le_max_left _ _))
  have hm : MapsTo φ (stripTail σ N) (stripTail (flipSign b σ) R₂) := fun w hw => by
    obtain ⟨h3, h4⟩ := hB w (stripTail_subset ((le_max_left _ _).trans (le_max_left _ _)) hw)
    have h5 : R₂ + B < σ * w.re := (le_max_right _ _).trans_lt hw.2
    exact ⟨h3, show R₂ < flipSign b σ * (φ w).re by linarith [(abs_le.1 h4).1]⟩
  refine ⟨N, fun _ => (h₂.1 ()).comp (h₁.mono hN) hm, fun k hk => ?_⟩
  obtain ⟨C, -, hC⟩ := h₂.exists_forall_le k le_top
  obtain ⟨D, hD1, hD⟩ := h₁'.exists_forall_le k le_top
  refine ⟨k.factorial * C * D ^ k, fun _ w hw => norm_iteratedFDerivWithin_comp_le (h₂.1 ())
    (h₁.mono hN) (by exact_mod_cast le_top) ht hs hm hw (fun j hj => hC j hj () _ (hm hw))
      fun j hj₁ hj => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj₁
  rw [iteratedFDerivWithin_stripTail φ _ hw, ← iteratedFDerivWithin_stripTail φ _ (hN hw),
    ← norm_iteratedFDerivWithin_fderivWithin (uniqueDiffOn_stripTail _ _) (hN hw)]
  exact (hD j (by omega) () w (hN hw)).trans (le_self_pow₀ hD1 (by omega))

/-- **Exponential decay** does not depend on the coordinate. -/
theorem isExpDecaying_comp (h : IsStripChange σ b φ) (hσ : σ = 1 ∨ σ = -1)
    (hf : IsExpDecaying (flipSign b σ) f) (hfs : ContDiffOn ℝ ∞ f (stripTail (flipSign b σ) R)) :
    IsExpDecaying σ fun w => f (φ w) := by
  obtain ⟨B, R₀, hB⟩ := h.exists_bound hσ
  obtain ⟨δ, hδ, C, N, hC⟩ := hf 0
  refine (h.isEndBounded_comp hσ (hf.isEndBounded (flipSign_eq b hσ) hfs)).isExpDecaying hσ hδ
    (M := |C| * Real.exp (δ * B)) (N := max (R₀ + 1) (N + B)) fun w hw hN => ?_
  obtain ⟨h1, h2⟩ := hB w ⟨hw, show R₀ < σ * w.re by linarith [(le_max_left _ _).trans hN]⟩
  have h3 := (abs_le.1 h2).1
  have h4 := hC (φ w) h1 (by linarith [(le_max_right _ _).trans hN])
  rw [norm_iteratedFDerivWithin_zero] at h4
  rw [mul_assoc, ← Real.exp_add]
  exact h4.trans (mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
    (abs_nonneg C))

end IsStripChange

/-- The exponential that is small at an end decays there. -/
theorem isExpDecaying_cexp (hσ : σ = 1 ∨ σ = -1) :
    IsExpDecaying σ fun w => Complex.exp (-σ * w) := by
  refine fun n => ⟨1, one_pos, 1, 0, fun w hw _ => ?_⟩
  have h : ContDiff ℂ n fun v : ℂ => Complex.exp (-σ * v) := by fun_prop
  rw [iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_endStrip
    (h.restrict_scalars ℝ).contDiffAt hw, ← (h.contDiffAt (x := w)).restrictScalars_iteratedFDeriv
    (𝕜 := ℝ), Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_cexp_const_mul]
  rcases hσ with rfl | rfl <;> simp [Complex.norm_exp]

/-- Points near the strip with exponentials in the half plane lie in it. -/
theorem mem_endStrip_of_exp {w : ℂ} (h : Complex.exp w ∈ upperHalf) (h₁ : -Real.pi < w.im)
    (h₂ : w.im < 2 * Real.pi) : w ∈ endStrip := by
  rw [upperHalf, mem_ofPred_eq, Complex.exp_im] at h
  have hs := nonneg_of_mul_nonneg_right h (Real.exp_pos _)
  refine ⟨?_, ?_⟩ <;> by_contra! hc
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt hc h₁).not_ge hs
  · have := Real.sin_neg_of_neg_of_neg_pi_lt (x := w.im - 2 * Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_two_pi] at this
    exact this.not_ge hs

/-- **Maps of the half plane** in the coordinates of strips. -/
theorem exists_isStripChange (hσ : σ = 1 ∨ σ = -1) (b : Bool) {N M : ℂ → ℂ} {m : ℝ} (hm : 0 < m)
    (hM : AnalyticAt ℂ M 0) (h0 : M 0 = m) (hN : ∀ w ∈ stripTail σ R, N w ∈ upperHalf ∧
      N w = Complex.exp (flipStrip b w) * M (Complex.exp (-σ * w))) :
    ∃ φ, IsStripChange σ b φ ∧ ∃ R, ∀ w ∈ stripTail σ R, Complex.exp (φ w) = N w := by
  set L : ℂ → ℂ := fun v => Complex.log (M v)
  have hL : AnalyticAt ℂ L 0 := hM.clog (by rw [h0]; exact .inl hm)
  obtain ⟨r, hr, hrM⟩ := Metric.eventually_nhds_iff_ball.1 (hL.eventually_analyticAt.and
    ((Complex.continuous_re.continuousAt.comp hM.continuousAt).eventually_const_lt
      (show 0 < (M 0).re by rwa [h0, Complex.ofReal_re])))
  set R' := max R (-Real.log r)
  have hball : ∀ w ∈ stripTail σ R', Complex.exp (-σ * w) ∈ Metric.ball (0 : ℂ) r := fun w hw => by
    rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.lt_log_iff_exp_lt hr]
    have h1 : -Real.log r < σ * w.re := (le_max_right _ _).trans_lt hw.2
    simp
    linarith
  have hc : ∀ v ∈ Metric.ball (0 : ℂ) r, ContDiffAt ℝ ∞ L v := fun v hv =>
    (hrM v hv).1.contDiffAt.restrict_scalars ℝ
  have he : ContDiff ℝ ∞ fun w : ℂ => Complex.exp (-σ * w) :=
    Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hd := (isExpDecaying_cexp hσ).comp_sub hσ (R := R') he.contDiffOn
    (G := fun q => L q.2) (Ω := {q | q.2 ∈ Metric.ball (0 : ℂ) r})
    (Metric.isOpen_ball.preimage continuous_snd)
    (fun q hq => ((hc _ hq).comp q contDiffAt_snd).contDiffWithinAt)
    fun θ _ => Metric.mem_ball_self hr
  have hexp : ∀ w ∈ stripTail σ R',
      Complex.exp (flipStrip b w + L (Complex.exp (-σ * w))) = N w := fun w hw => by
    have h1 : 0 < (M (Complex.exp (-σ * w))).re := (hrM _ (hball w hw)).2
    rw [(hN w (stripTail_subset (le_max_left _ _) hw)).2, Complex.exp_add, Complex.exp_log]
    rintro h2
    exact h1.ne' (by rw [h2, Complex.zero_re])
  refine ⟨fun w => flipStrip b w + L (Complex.exp (-σ * w)), ⟨⟨R', fun w hw => ?_⟩, ⟨R', ?_⟩,
    Real.log m, ?_⟩, R', hexp⟩
  · have h1 : |(L (Complex.exp (-σ * w))).im| < Real.pi / 2 := by
      rw [Complex.log_im]
      exact Complex.abs_arg_lt_pi_div_two_iff.2 (.inl (hrM _ (hball w hw)).2)
    rw [abs_lt] at h1
    have h2 := flipStrip_mem b hw.1
    refine mem_endStrip_of_exp ?_ ?_ ?_
    · rw [hexp w hw]
      exact (hN w (stripTail_subset (le_max_left _ _) hw)).1
    · rw [Complex.add_im]
      linarith [h2.1, Real.pi_pos]
    · rw [Complex.add_im]
      linarith [h2.2, Real.pi_pos]
  · exact (contDiff_flipStrip b).contDiffOn.add fun w hw =>
      (ContDiffAt.comp (g := L) w (hc _ (hball w hw)) he.contDiffAt).contDiffWithinAt
  · refine hd.congr (R := 0) fun w _ _ => ?_
    simp only [L, h0, Complex.ofReal_log hm.le]
    ring

end KnotContact

end
