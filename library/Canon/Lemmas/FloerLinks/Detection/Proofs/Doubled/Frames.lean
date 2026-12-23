/-
Frames for the comparison with a cut along two copies of a sheet.
-/
import Canon.Lemmas.FloerLinks.Detection.Doubled.Slope
import Canon.Lemmas.FloerLinks.Detection.Proofs.Doubled.Product
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.CutAlgebra
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.Frames

/-!
# Frames between two copies of a sheet

Between two copies of a sheet let `u` be crossed inside the piece, where it is not positive, by
vectors that keep the height and move to the middle, and near the edge by vectors that raise the
height without lowering `u`.  Near the edge let the suture function be constant and bounded away
from zero, or grow along a tangent that keeps `u`, the height and the imaginary part.  If it is
small against the slope, then for small widths of the cut the comparison of `u` with the cut has
frames at all zeros of the suture function of the cut.

## Main results

* `FloerLinks.Detection.window_derivs`: differentials between the copies.
* `FloerLinks.Detection.exists_width_of_window`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {δ : ℝ}

/-- The gauge at least at the imaginary parts within a bound is that at the bound. -/
theorem doubledGauge_le_of_abs_le (hδ : 0 < δ) (hδ₁ : δ ^ 2 ≤ 1) {c f : ℝ} (hf : |f| ≤ c)
    (hc : c < δ) : doubledGauge δ c ≤ doubledGauge δ f := by
  obtain ⟨a, ⟨ha, hac⟩, e⟩ : ∃ a, (0 ≤ a ∧ a ≤ c) ∧ doubledGauge δ a = doubledGauge δ f := by
    rcases le_total 0 f with h | h
    · exact ⟨f, ⟨h, le_of_abs_le hf⟩, rfl⟩
    · exact ⟨-f, ⟨neg_nonneg.2 h, (neg_le_abs f).trans hf⟩, doubledGauge_neg δ f⟩
  rw [← e]
  rcases hac.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (doubledGauge_lt hδ hδ₁ ha h hc.le).le

/-- The slope within a bound is at most that at the bound. -/
theorem abs_doubledSlope_le (hδ₁ : δ ^ 2 ≤ 1) {c f : ℝ} (hf : |f| ≤ c) (hc : c < δ) :
    |doubledSlope δ f| ≤ doubledSlope δ c := by
  obtain ⟨a, ⟨ha, hac⟩, e⟩ : ∃ a, (0 ≤ a ∧ a ≤ c) ∧ |doubledSlope δ a| = |doubledSlope δ f| := by
    rcases le_total 0 f with h | h
    · exact ⟨f, ⟨h, le_of_abs_le hf⟩, rfl⟩
    · exact ⟨-f, ⟨neg_nonneg.2 h, (neg_le_abs f).trans hf⟩, by rw [doubledSlope_neg, abs_neg]⟩
  rw [← e, abs_of_nonneg (doubledSlope_nonneg hδ₁ ha (hac.trans_lt hc))]
  rcases ha.eq_or_lt with rfl | h
  · simpa [doubledSlope] using doubledSlope_nonneg hδ₁ hac hc
  have hm := mul_doubledSlope_le hδ₁ ha hac hc
  refine le_of_mul_le_mul_left (hm.trans ?_) (h.trans_le hac)
  exact mul_le_mul_of_nonneg_right hac (doubledSlope_nonneg hδ₁ (ha.trans hac) hc)

/-- The differentials of the cut along the copies at a point inside the piece between them. -/
theorem window_derivs (hφ : P.IsSheet φ) (hψ : P.IsSheet (doubledMap δ ∘ φ)) (hδ : 0 < δ)
    (hδ₁ : δ ^ 2 ≤ 1) (ε : ℝ) {x : N} (hx : x ∈ doubledWindow P φ δ) (hH : 0 < P.height x)
    (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (P.cutHeight (doubledMap δ ∘ φ) ε) x v =
        doubledGauge δ (φ x).im * mvfderiv (𝓡 3) P.height x v + P.height x *
          (mvfderiv (𝓡 3) (fun z => (φ z).im) x v * deriv (doubledGauge δ) (φ x).im) ∧
      (P.cutSign (doubledMap δ ∘ φ) x = 0 →
        P.sign x + P.height x * doubledSlope δ (φ x).im = 0 ∧
        mvfderiv (𝓡 3) (P.cutSign (doubledMap δ ∘ φ)) x v = doubledGauge δ (φ x).im *
          (mvfderiv (𝓡 3) P.sign x v +
            doubledSlope δ (φ x).im * mvfderiv (𝓡 3) P.height x v + P.height x *
            (mvfderiv (𝓡 3) (fun z => (φ z).im) x v * deriv (doubledSlope δ) (φ x).im))) := by
  set f : N → ℝ := fun z => (φ z).im
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hd : |f x| < |δ| := by rw [abs_of_pos hδ]; exact hx.2.2
  obtain ⟨k, -, hU⟩ := exists_hasDerivAt_doubledGauge hδ₁ hd
  obtain ⟨l, -, hs⟩ := exists_hasDerivAt_doubledSlope hδ₁ hd
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ doubledWindow P φ δ := by
    filter_upwards [(isOpen_lt continuous_const P.continuous_height).mem_nhds hH,
      (isOpen_lt continuous_const
        (Complex.continuous_re.comp hφ.contMDiff.continuous)).mem_nhds hx.2.1,
      (isOpen_lt (Complex.continuous_im.comp hφ.contMDiff.continuous).abs
        continuous_const).mem_nhds hx.2.2] with z h₁ h₂ h₃
    exact ⟨le_of_lt (show 0 < P.height z from h₁), h₂, h₃⟩
  have hval : ∀ z ∈ doubledWindow P φ δ,
      Piece.cutGauge (doubledMap δ ∘ φ) z = doubledGauge δ (f z) ∧
        (doubledMap δ (φ z)).im = -(doubledGauge δ (f z) * doubledSlope δ (f z)) := fun z hz =>
    ⟨(cut_eq_of_mem_window hφ.norm_eq_one hδ hδ₁ (P' := P) hz).1,
      im_doubledMap hδ.ne' hδ₁ (hφ.norm_eq_one z hz.1) hz.2.1.le
        (by rw [abs_of_pos hδ]; exact hz.2.2)⟩
  have hfd := (hf x).mdifferentiableAt (n := ∞) (by simp)
  have hG : mvfderiv (𝓡 3) (Piece.cutGauge (doubledMap δ ∘ φ)) x v =
      mvfderiv (𝓡 3) f x v * deriv (doubledGauge δ) (f x) := by
    rw [← mvfderiv_comp_real hU.differentiableAt hfd]
    exact congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v)
      (Filter.EventuallyEq.mfderiv_eq (hnear.mono fun z hz => (hval z hz).1))
  have hI : mvfderiv (𝓡 3) (fun z => ((doubledMap δ ∘ φ) z).im) x v = mvfderiv (𝓡 3) f x v *
      -(deriv (doubledGauge δ) (f x) * doubledSlope δ (f x) +
        doubledGauge δ (f x) * deriv (doubledSlope δ) (f x)) := by
    have hp := (hU.mul hs).neg
    rw [show -(deriv (doubledGauge δ) (f x) * doubledSlope δ (f x) +
        doubledGauge δ (f x) * deriv (doubledSlope δ) (f x)) =
        deriv (-(doubledGauge δ * doubledSlope δ)) (f x) by
      rw [hp.deriv, hU.deriv, hs.deriv],
      ← mvfderiv_comp_real hp.differentiableAt hfd]
    exact congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v)
      (Filter.EventuallyEq.mfderiv_eq (hnear.mono fun z hz => (hval z hz).2))
  obtain ⟨hw, hS⟩ := cut_deriv hψ ε x v
  obtain ⟨hGx, hSx⟩ := cut_eq_of_mem_window hφ.norm_eq_one hδ hδ₁ (P' := P) hx
  refine ⟨by rw [hw, hG, hGx], fun h0 => ?_⟩
  have hU0 := (doubledGauge_bounds hδ hδ₁ hx.2.2).1
  have h1 : P.sign x + P.height x * doubledSlope δ (f x) = 0 :=
    (mul_eq_zero.1 (hSx.symm.trans h0)).resolve_left hU0.ne'
  refine ⟨h1, ?_⟩
  rw [hS, hG, hI, hGx, show ((doubledMap δ ∘ φ) x).im = _ from (hval x hx).2]
  linear_combination (mvfderiv (𝓡 3) f x v * deriv (doubledGauge δ) (f x)) * h1

/-- Two vectors with signs as between the copies give, in combination, a tangent of `u` that
raises the suture function and makes with their sum a positive pair. -/
theorem exists_combination_pos {uX uZ p q R K f : ℝ} (huX : 0 ≤ uX) (huZ : 0 ≤ uZ) (hp : 0 < p)
    (hq : 0 < q) (hR : 0 < R) (hK : 0 < K) (hf : f ≠ 0) :
    ∃ a b : ℝ, a * uX + b * uZ = 0 ∧ 0 < a * (K / f) + b * (-R / f) ∧
      0 < (q + p) * (a * (K / f) + b * (-R / f)) - (a * q + b * p) * (K / f + -R / f) := by
  obtain ⟨α, β, hα, hβ, hsum, hzero⟩ : ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
      α * uZ = β * uX := by
    rcases (add_nonneg huX huZ).eq_or_lt with h | h
    · obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg huX huZ).1 h.symm
      exact ⟨1, 1, zero_le_one, zero_le_one, by norm_num, by rw [h₁, h₂]⟩
    · exact ⟨uX, uZ, huX, huZ, h, by ring⟩
  refine ⟨f * β, -(f * α), by linear_combination -f * hzero, ?_, ?_⟩
  · have : f * β * (K / f) + -(f * α) * (-R / f) = β * K + α * R := by field_simp
    rw [this]
    rcases hα.eq_or_lt with rfl | h
    · rw [zero_add] at hsum
      nlinarith
    · nlinarith [mul_nonneg hβ hK.le, mul_pos h hR]
  · have : (q + p) * (f * β * (K / f) + -(f * α) * (-R / f)) -
        (f * β * q + -(f * α) * p) * (K / f + -R / f) = (α + β) * (p * K + q * R) := by
      field_simp
      ring
    rw [this]
    positivity

/-- **Frames between the copies.**  For small widths, at the points between the copies and
between `u` and the cut a vector raises both, and at the zeros of the suture function there are
frames. -/
theorem exists_width_of_window {u : N → ℝ} {c₀ c η ρ : ℝ} (hφ : P.IsSheet φ)
    (hψ : P.IsSheet (doubledMap δ ∘ φ)) (hδ : 0 < δ) (hδ₁ : δ ^ 2 ≤ 1) (hc₀ : 0 < c₀)
    (hc : 0 ≤ c) (hcδ : c < δ) (hη : 0 < η) (hρ : 0 < ρ)
    (hzero : ∀ x, u x = 0 → 0 ≤ P.height x ∧ x ∈ doubledWindow P φ δ)
    (hpos : ∀ x ∈ doubledWindow P φ δ, 0 < u x → |(φ x).im| ≤ c)
    (hband : ∀ x ∈ doubledWindow P φ δ, u x ≤ 0 → 0 < P.height x →
      c₀ ≤ |(φ x).im| ∧ ∃ Z, 0 ≤ mvfderiv (𝓡 3) u x Z ∧ mvfderiv (𝓡 3) P.height x Z = 0 ∧
        (φ x).im * mvfderiv (𝓡 3) (fun z => (φ z).im) x Z < 0)
    (hnear : ∀ x ∈ doubledWindow P φ δ, P.height x < η →
      ∃ X, 0 ≤ mvfderiv (𝓡 3) u x X ∧ 0 < mvfderiv (𝓡 3) P.height x X ∧
        0 < doubledGauge δ (φ x).im * mvfderiv (𝓡 3) P.height x X + P.height x *
          (mvfderiv (𝓡 3) (fun z => (φ z).im) x X * deriv (doubledGauge δ) (φ x).im) ∧
        (c₀ ≤ |(φ x).im| → 0 < (φ x).im *
          (doubledSlope δ (φ x).im * mvfderiv (𝓡 3) P.height x X + P.height x *
            (mvfderiv (𝓡 3) (fun z => (φ z).im) x X * deriv (doubledSlope δ) (φ x).im))))
    (hsign : ∀ x ∈ doubledWindow P φ δ, P.height x < η →
      (mvfderiv (𝓡 3) P.sign x = 0 ∧ ρ ≤ |P.sign x|) ∨
      ∃ X W, 0 ≤ mvfderiv (𝓡 3) u x X ∧ 0 < mvfderiv (𝓡 3) P.height x X ∧
        mvfderiv (𝓡 3) (fun z => (φ z).im) x X = 0 ∧ mvfderiv (𝓡 3) u x W = 0 ∧
        mvfderiv (𝓡 3) P.height x W = 0 ∧ mvfderiv (𝓡 3) (fun z => (φ z).im) x W = 0 ∧
        0 < mvfderiv (𝓡 3) P.sign x W)
    (hsmall : ∀ x ∈ doubledWindow P φ δ, c₀ ≤ |(φ x).im| →
      |P.sign x| < η * |doubledSlope δ (φ x).im|) :
    ∃ ε₁ > (0 : ℝ), ∀ ε ≤ ε₁,
      (∀ x ∈ doubledWindow P φ δ, 0 < P.height x →
        u x * P.cutHeight (doubledMap δ ∘ φ) ε x ≤ 0 →
        ∃ v, 0 ≤ mvfderiv (𝓡 3) u x v ∧
          0 < mvfderiv (𝓡 3) (P.cutHeight (doubledMap δ ∘ φ) ε) x v) ∧
      ∀ x, P.cutSign (doubledMap δ ∘ φ) x = 0 →
        (u x = 0 ∨ (x ∈ doubledWindow P φ δ ∧ 0 < P.height x ∧
          u x * P.cutHeight (doubledMap δ ∘ φ) ε x ≤ 0)) →
        HasFrame P (doubledMap δ ∘ φ) ε u (fun _ => ⊤) x := by
  set f : N → ℝ := fun z => (φ z).im
  set s₁ := doubledSlope δ c
  set U₁ := doubledGauge δ c
  have hU₁ : 0 < U₁ := (doubledGauge_bounds hδ hδ₁ (by rwa [abs_of_nonneg hc])).1
  have hs₁ : 0 ≤ s₁ := doubledSlope_nonneg hδ₁ hc hcδ
  refine ⟨min (η * U₁) (ρ * U₁ / (s₁ + 1)) / 2, half_pos (lt_min (mul_pos hη hU₁) (by positivity)),
    fun ε hε => ?_⟩
  have hsignk : ∀ x ∈ doubledWindow P φ δ, ∃ k l : ℝ, 0 < k ∧ 0 < l ∧
      deriv (doubledGauge δ) (f x) = -(k * f x) ∧ deriv (doubledSlope δ) (f x) = l := fun x hx => by
    have hd : |f x| < |δ| := by rw [abs_of_pos hδ]; exact hx.2.2
    obtain ⟨k, hk, hU⟩ := exists_hasDerivAt_doubledGauge hδ₁ hd
    obtain ⟨l, hl, hs⟩ := exists_hasDerivAt_doubledSlope hδ₁ hd
    exact ⟨k, l, hk, hl, hU.deriv, hs.deriv⟩
  -- inside `u` and below the cut the height is tiny
  have htiny : ∀ x ∈ doubledWindow P φ δ, 0 < u x →
      u x * P.cutHeight (doubledMap δ ∘ φ) ε x ≤ 0 →
      |f x| ≤ c ∧ P.height x < η ∧ (|doubledSlope δ (f x)| * P.height x < ρ) := fun x hx hu hm => by
    have hfc := hpos x hx hu
    have hw : P.cutHeight (doubledMap δ ∘ φ) ε x ≤ 0 :=
      not_lt.1 fun h => hm.not_gt (mul_pos hu h)
    rw [Piece.cutHeight, sub_nonpos, (cut_eq_of_mem_window hφ.norm_eq_one hδ hδ₁ (P' := P) hx).1]
      at hw
    have hle := (mul_le_mul_of_nonneg_right (doubledGauge_le_of_abs_le hδ hδ₁ hfc hcδ) hx.1).trans
      (hw.trans hε)
    have h₁ : U₁ * P.height x ≤ η * U₁ / 2 := by
      linarith [min_le_left (η * U₁) (ρ * U₁ / (s₁ + 1))]
    have h₂ : (s₁ + 1) * (U₁ * P.height x) ≤ ρ * U₁ / 2 := by
      have h := hle.trans (div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le)
      have hs : 0 < s₁ + 1 := by linarith
      rw [div_div, le_div_iff₀ (mul_pos hs two_pos)] at h
      linarith
    refine ⟨hfc, ?_, ?_⟩
    · by_contra! h
      linarith [mul_le_mul_of_nonneg_left h hU₁.le, mul_pos hη hU₁]
    have habs := mul_le_mul_of_nonneg_right (abs_doubledSlope_le hδ₁ hfc hcδ) hx.1
    by_contra! h
    have := mul_le_mul_of_nonneg_left (h.trans habs) hU₁.le
    linarith [mul_nonneg hU₁.le hx.1, mul_pos hρ hU₁]
  refine ⟨fun x hx hH hm => ?_, fun x hs hzone => ?_⟩
  · rcases le_or_gt (u x) 0 with hle | hgt
    · obtain ⟨hc₀f, Z, hZu, hZH, hZf⟩ := hband x hx hle hH
      obtain ⟨k, -, hk, -, hU', -⟩ := hsignk x hx
      refine ⟨Z, hZu, ?_⟩
      rw [(window_derivs hφ hψ hδ hδ₁ ε hx hH Z).1, hU', hZH, mul_zero, zero_add]
      refine mul_pos hH ?_
      rw [show mvfderiv (𝓡 3) f x Z * -(k * f x) = k * -(f x * mvfderiv (𝓡 3) f x Z) by ring]
      exact mul_pos hk (neg_pos.2 hZf)
    · obtain ⟨X, hXu, -, hXw, -⟩ := hnear x hx (htiny x hx hgt hm).2.1
      exact ⟨X, hXu, by rwa [(window_derivs hφ hψ hδ hδ₁ ε hx hH X).1]⟩
  · have hxW : x ∈ doubledWindow P φ δ := hzone.elim (fun h => (hzero x h).2) fun h => h.1
    obtain ⟨hGx, hSx⟩ := cut_eq_of_mem_window hφ.norm_eq_one hδ hδ₁ (P' := P) hxW
    have hU0 := (doubledGauge_bounds hδ hδ₁ hxW.2.2).1
    have hsig : P.sign x + P.height x * doubledSlope δ (f x) = 0 :=
      (mul_eq_zero.1 (hSx.symm.trans hs)).resolve_left hU0.ne'
    -- at a zero on the band the height is small, and elsewhere tiny
    have hlow : u x ≤ 0 → 0 < P.height x → P.height x < η := fun hle hH => by
      obtain ⟨hc₀f, -⟩ := hband x hxW hle hH
      have h := hsmall x hxW hc₀f
      rw [show P.sign x = -(P.height x * doubledSlope δ (f x)) by linarith [hsig], abs_neg,
        abs_mul, abs_of_pos hH] at h
      exact lt_of_mul_lt_mul_right h (abs_nonneg _)
    rcases hxW.1.eq_or_lt with hH | hH
    · -- on the edge the suture function itself vanishes
      have hT : P.sign x = 0 := by rw [← hH, zero_mul, add_zero] at hsig; exact hsig
      rcases hsign x hxW (hH ▸ hη) with ⟨-, h⟩ | ⟨X, W, -, -, -, hWu, hWH, -, hWT⟩
      · rw [hT, abs_zero] at h
        exact absurd h hρ.not_ge
      refine .inr ⟨W, trivial, hWu, ?_, fun h => absurd hH.symm h.ne'⟩
      rw [show P.cutSign (doubledMap δ ∘ φ) x = 0 from hs, zero_mul, sub_zero,
        (cut_deriv hψ ε x W).2, hT, hWH, ← hH, hGx]
      simpa using mul_pos hU0 (mul_pos hU0 hWT)
    have hcase : u x ≤ 0 ∨ (0 < u x ∧ u x * P.cutHeight (doubledMap δ ∘ φ) ε x ≤ 0) :=
      (le_or_gt (u x) 0).imp id fun h => ⟨h, (hzone.resolve_left h.ne').2.2⟩
    have hη' : P.height x < η :=
      hcase.elim (fun h => hlow h hH) fun h => (htiny x hxW h.1 h.2).2.1
    rcases hsign x hxW hη' with ⟨hdT, hρT⟩ | ⟨X, W, hXu, hXH, hXf, hWu, hWH, hWf, hWT⟩
    swap
    · have hd := fun v => window_derivs hφ hψ hδ hδ₁ ε hxW hH v
      have hWS : 0 < mvfderiv (𝓡 3) (P.cutSign (doubledMap δ ∘ φ)) x W := by
        rw [((hd W).2 hs).2, hWH, hWf]
        simpa using mul_pos hU0 hWT
      refine .inr ⟨W, trivial, hWu, ?_, fun _ _ => ⟨X, hXu, ?_⟩⟩
      · rw [show P.cutSign (doubledMap δ ∘ φ) x = 0 from hs, zero_mul, sub_zero, hGx]
        exact mul_pos hU0 hWS
      · rw [(hd X).1, (hd W).1, hWH, hWf, hXf]
        simpa using mul_pos (mul_pos hU0 hXH) hWS
    -- where the suture function is constant the point is in the band
    have hle : u x ≤ 0 := hcase.resolve_right fun h => by
      have := (htiny x hxW h.1 h.2).2.2
      rw [show P.sign x = -(P.height x * doubledSlope δ (f x)) by linarith [hsig], abs_neg,
        abs_mul, abs_of_pos hH, mul_comm] at hρT
      linarith
    obtain ⟨hc₀f, Z, hZu, hZH, hZf⟩ := hband x hxW hle hH
    obtain ⟨X, hXu, hXH, hXw, hXσ⟩ := hnear x hxW hη'
    obtain ⟨k, l, hk, hl, hU', hs'⟩ := hsignk x hxW
    have hf0 : f x ≠ 0 := fun h => by
      rw [show (φ x).im = 0 from h, abs_zero] at hc₀f
      linarith
    set p := P.height x * (mvfderiv (𝓡 3) f x Z * deriv (doubledGauge δ) (f x))
    set q := doubledGauge δ (f x) * mvfderiv (𝓡 3) P.height x X +
      P.height x * (mvfderiv (𝓡 3) f x X * deriv (doubledGauge δ) (f x))
    set R := -(f x * (P.height x * (mvfderiv (𝓡 3) f x Z * deriv (doubledSlope δ) (f x))))
    set K := f x * (doubledSlope δ (f x) * mvfderiv (𝓡 3) P.height x X +
      P.height x * (mvfderiv (𝓡 3) f x X * deriv (doubledSlope δ) (f x)))
    have hp : 0 < p := by
      simp only [p, hU']
      rw [show mvfderiv (𝓡 3) f x Z * -(k * f x) = k * -(f x * mvfderiv (𝓡 3) f x Z) by ring]
      exact mul_pos hH (mul_pos hk (neg_pos.2 hZf))
    have hR : 0 < R := by
      simp only [R, hs']
      rw [show -(f x * (P.height x * (mvfderiv (𝓡 3) f x Z * l))) =
        P.height x * l * -(f x * mvfderiv (𝓡 3) f x Z) by ring]
      exact mul_pos (mul_pos hH hl) (neg_pos.2 hZf)
    obtain ⟨a, b, hab, hσ, hdet⟩ := exists_combination_pos hXu hZu hp
      (show 0 < q from hXw) hR (show 0 < K from hXσ hc₀f) hf0
    have hd := fun v => window_derivs hφ hψ hδ hδ₁ ε hxW hH v
    have hdT' : ∀ v, mvfderiv (𝓡 3) P.sign x v = 0 := fun v => by rw [hdT]; rfl
    set U := doubledGauge δ (f x)
    have hwX : mvfderiv (𝓡 3) (P.cutHeight (doubledMap δ ∘ φ) ε) x X = q := (hd X).1
    have hwZ : mvfderiv (𝓡 3) (P.cutHeight (doubledMap δ ∘ φ) ε) x Z = p := by
      rw [(hd Z).1, hZH, mul_zero, zero_add]
    have hSX : mvfderiv (𝓡 3) (P.cutSign (doubledMap δ ∘ φ)) x X = U * (K / f x) := by
      rw [((hd X).2 hs).2, hdT', zero_add, mul_div_cancel_left₀ _ hf0]
    have hSZ : mvfderiv (𝓡 3) (P.cutSign (doubledMap δ ∘ φ)) x Z = U * (-R / f x) := by
      rw [((hd Z).2 hs).2, hdT', hZH, neg_neg, mul_div_cancel_left₀ _ hf0]
      simp only [mul_zero, zero_add]
      rfl
    refine .inr ⟨a • X + b • Z, trivial, ?_, ?_, fun _ _ => ⟨X + Z, ?_, ?_⟩⟩
    · simp only [map_add, map_smul, smul_eq_mul]
      exact hab
    · rw [show P.cutSign (doubledMap δ ∘ φ) x = 0 from hs, zero_mul, sub_zero, hGx]
      simp only [map_add, map_smul, smul_eq_mul, hSX, hSZ]
      rw [show a * (U * (K / f x)) + b * (U * (-R / f x)) =
        U * (a * (K / f x) + b * (-R / f x)) by ring]
      exact mul_pos hU0 (mul_pos hU0 hσ)
    · simp only [map_add]
      linarith
    · simp only [map_add, map_smul, smul_eq_mul, hwX, hwZ, hSX, hSZ]
      rw [show (q + p) * (a * (U * (K / f x)) + b * (U * (-R / f x))) -
          (a * q + b * p) * (U * (K / f x) + U * (-R / f x)) =
        U * ((q + p) * (a * (K / f x) + b * (-R / f x)) -
          (a * q + b * p) * (K / f x + -R / f x)) by ring]
      exact mul_pos hU0 hdet

end FloerLinks.Detection

end
