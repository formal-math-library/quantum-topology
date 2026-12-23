/-
The finger of the third curve of the move of the basepoint along the second curve.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.ProductCurves
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.TwistedSmallEscape

/-!
# The finger along the second curve

In a band along the second curve, whose first coordinate is the parameter of the curve, the second
curve of the move and the meridian are segments across the band, at the parameters of their heights
in the windows.  A push of the surface supported in a box beside the core, from just above the
second curve in one window to just below the meridian in the next, moves the segment of the second
curve of the move to a finger that crosses the meridian twice and leaves the core alone.

## Main definitions

* `KnotFloer.SurgeryFormula.windowParam`: the parameter of a height in a window.
* `KnotFloer.SurgeryFormula.fingerEdge`: the pushed segment.
* `KnotFloer.SurgeryFormula.fingerBox`: the box of the push.
* `KnotFloer.SurgeryFormula.IsFingerPush`: the band and the push.

## Main results

* `KnotFloer.SurgeryFormula.IsFingerPush.apply_eq_self`: what the push fixes.
* `KnotFloer.SurgeryFormula.IsFingerPush.mem_range_pushed_iff`: the finger in the band.
* `KnotFloer.SurgeryFormula.IsFingerPush.mem_core_pushed`: its crossings with the meridian.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  HeegaardFloer
open FloerAnalysis.Isotopy (IsBand IsPositiveAt)

noncomputable section

namespace KnotFloer.SurgeryFormula

/-- The parameter of the height `θ` in the window `i` of a curve of denominator `q`. -/
def windowParam (a₀ δ₀ : ℝ) (q : ℕ) (i : ℤ) (θ : ℝ) : ℝ :=
  (a₀ + i * (2 * π) - δ₀ * θ) / q

/-- The ends of the box of the push: just above the second curve of the move in the window `i` and
just below the meridian in the next. -/
def fingerSpan (a₀ δ₀ : ℝ) (q : ℕ) (i : ℤ) (ν : ℝ) : Set ℝ :=
  Icc (windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2)) (windowParam a₀ δ₀ q (i + 1) (-(1 / 24)))

/-- The box of the push: inside the span, beside the core on the side of larger levels. -/
def fingerBox (a₀ δ₀ : ℝ) (q : ℕ) (i : ℤ) (ν : ℝ) : Set (ℝ × ℝ) :=
  Ioo (windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2)) (windowParam a₀ δ₀ q (i + 1) (-(1 / 24))) ×ˢ
    Ioo (1 / 4) (3 / 4)

/-- The place of the tip of the finger: just below the meridian in the window after `i`. -/
def fingerTip (a₀ δ₀ : ℝ) (q : ℕ) (i : ℤ) : ℝ :=
  windowParam a₀ δ₀ q (i + 1) (-(1 / 32))

/-- The pushed segment: a hump over the box that reaches the tip. -/
def fingerEdge (a₀ δ₀ : ℝ) (q : ℕ) (i : ℤ) (ν u : ℝ) : ℝ :=
  windowParam a₀ δ₀ q i (-(1 / 8) - ν) +
    (fingerTip a₀ δ₀ q i - windowParam a₀ δ₀ q i (-(1 / 8) - ν)) *
      cosineHump (1 / 4) (1 / 2) u

/-- The box lies in the strip over the span. -/
theorem fingerBox_subset {a₀ δ₀ ν : ℝ} {q : ℕ} {i : ℤ} {p : ℝ × ℝ}
    (hp : p ∈ fingerBox a₀ δ₀ q i ν) : p.1 ∈ fingerSpan a₀ δ₀ q i ν ∧ |p.2| < 1 := by
  have h := hp.2
  exact ⟨Ioo_subset_Icc_self hp.1, abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩⟩

section Places

variable {a₀ δ₀ ν : ℝ} {q : ℕ} {i : ℤ} (hq : 0 < q) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hν : 0 < ν)
  (hν' : ν < 1 / 8)

include hq hδ hδ1 hν hν'

/-- The places along the span, in their order, and its length. -/
theorem fingerSpan_order :
    windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2) < windowParam a₀ δ₀ q i (-(1 / 8) - ν) ∧
      windowParam a₀ δ₀ q i (-(1 / 8) - ν) < windowParam a₀ δ₀ q (i + 1) 0 ∧
      windowParam a₀ δ₀ q (i + 1) 0 < fingerTip a₀ δ₀ q i ∧
      fingerTip a₀ δ₀ q i < windowParam a₀ δ₀ q (i + 1) (-(1 / 24)) ∧
      windowParam a₀ δ₀ q (i + 1) (-(1 / 24)) - windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2) <
        2 * π / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hπ := Real.pi_gt_three
  simp only [fingerTip, windowParam, ← sub_div, div_lt_div_iff_of_pos_right hq', Int.cast_add,
    Int.cast_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- **The pushed segment**: it stays at the foot outside the middle of the band, rises to the tip
and meets the meridian's place at two symmetric heights, steeply. -/
theorem fingerEdge_spec :
    (∀ u, |u| < 1 → u ∉ Ioo (1 / 4 : ℝ) (3 / 4) →
      fingerEdge a₀ δ₀ q i ν u = windowParam a₀ δ₀ q i (-(1 / 8) - ν)) ∧
    (∀ u, fingerEdge a₀ δ₀ q i ν u ∈
      Icc (windowParam a₀ δ₀ q i (-(1 / 8) - ν)) (fingerTip a₀ δ₀ q i)) ∧
    fingerEdge a₀ δ₀ q i ν (1 / 2) = fingerTip a₀ δ₀ q i ∧
    ∃ u₁ ∈ Ioo (1 / 4 : ℝ) (1 / 2),
      fingerEdge a₀ δ₀ q i ν u₁ = windowParam a₀ δ₀ q (i + 1) 0 ∧
      0 < deriv (fingerEdge a₀ δ₀ q i ν) u₁ ∧ deriv (fingerEdge a₀ δ₀ q i ν) (1 - u₁) < 0 ∧
      fingerEdge a₀ δ₀ q i ν (1 - u₁) = windowParam a₀ δ₀ q (i + 1) 0 ∧
      (∀ u ∈ Icc (-1) (1 / 2 : ℝ), u ≠ u₁ →
        0 < (u - u₁) * (fingerEdge a₀ δ₀ q i ν u - windowParam a₀ δ₀ q (i + 1) 0)) ∧
      ∀ u, |u| < 1 → fingerEdge a₀ δ₀ q i ν u = windowParam a₀ δ₀ q (i + 1) 0 →
        u = u₁ ∨ u = 1 - u₁ := by
  obtain ⟨-, h12, h23, -, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  set A := windowParam a₀ δ₀ q i (-(1 / 8) - ν)
  set B := windowParam a₀ δ₀ q (i + 1) 0
  set P := fingerTip a₀ δ₀ q i - A with hP
  have hP0 : 0 < P := by rw [hP]; linarith
  have hπ := Real.pi_gt_three
  set H := cosineHump (1 / 4) (1 / 2)
  have hH := (cosineHump_spec (1 / 4) (1 / 2)).2.2
  have hzero : ∀ u, |u| < 1 → u ∉ Ioo (1 / 4 : ℝ) (3 / 4) → H u = 0 := fun u hu hn => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hu
    refine cosineHump_eq_zero (by norm_num) ?_ (abs_le.2 ⟨by linarith, by linarith⟩)
    rcases not_and_or.1 hn with h | h <;> simp only [not_lt] at h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hsym : ∀ u, H (1 - u) = H u := fun u => by
    simp only [H, cosineHump]
    rw [show 1 - u - 1 / 2 = -(u - 1 / 2) by ring, Real.cos_neg]
  have hv : (B - A) / P ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) hP0, (div_lt_one hP0).2 (by rw [hP]; linarith)⟩
  obtain ⟨u₁, hu₁, hu₁v, hd, hsign⟩ := exists_cosineHump_eq (w := 1 / 4) (p := 1 / 2) (by norm_num)
    (by linarith) hv
  have hedge : ∀ u, fingerEdge a₀ δ₀ q i ν u = A + P * H u := fun u => rfl
  have hmeet : A + P * ((B - A) / P) = B := by rw [mul_div_cancel₀ _ hP0.ne']; ring
  have hderiv : ∀ u, deriv (fingerEdge a₀ δ₀ q i ν) u = P * deriv H u := fun u =>
    (((((cosineHump_spec (1 / 4) (1 / 2)).1.differentiable (by simp)) u).hasDerivAt.const_mul
      P).const_add A).deriv
  have hsignB : ∀ u ∈ Icc (-1) (1 / 2 : ℝ), u ≠ u₁ →
      0 < (u - u₁) * (fingerEdge a₀ δ₀ q i ν u - B) := fun u hu hne => by
    have := hsign u (by linarith [hu.1]) hu.2 hne
    rw [hedge, show (u - u₁) * (A + P * H u - B) = P * ((u - u₁) * (H u - (B - A) / P)) by
      field_simp; ring]
    exact mul_pos hP0 this
  refine ⟨fun u hu hn => by rw [hedge, hzero u hu hn, mul_zero, add_zero], fun u => ?_, ?_,
    u₁, ⟨by linarith [hu₁.1], hu₁.2⟩, ?_, ?_, ?_, ?_, hsignB, fun u hu he => ?_⟩
  · rw [hedge, mem_Icc]
    constructor <;> nlinarith [(hH u).1, (hH u).2]
  · rw [hedge, show H (1 / 2) = 1 from cosineHump_self (by norm_num) (by linarith)]
    simp [hP]
  · rw [hedge, show H u₁ = (B - A) / P from hu₁v, hmeet]
  · rw [hderiv]
    exact mul_pos hP0 hd
  · rw [hderiv]
    exact mul_neg_of_pos_of_neg hP0 ((deriv_cosineHump_sign (by linarith)).2
      ⟨by linarith [hu₁.2], by linarith [hu₁.1]⟩)
  · rw [hedge, hsym, show H u₁ = (B - A) / P from hu₁v, hmeet]
  obtain ⟨h1, h2⟩ := abs_lt.1 hu
  rcases le_or_gt u (1 / 2) with h | h
  · refine Or.inl (by_contra fun hne => ?_)
    have := hsignB u ⟨h1.le, h⟩ hne
    rw [he, sub_self, mul_zero] at this
    exact lt_irrefl _ this
  · refine Or.inr (by_contra fun hne => ?_)
    have := hsignB (1 - u) ⟨by linarith, by linarith⟩ fun e => hne (by linarith)
    rw [hedge, hsym, ← hedge, he, sub_self, mul_zero] at this
    exact lt_irrefl _ this

end Places

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}

/-- *A finger push* at the window `i`: a positive band along the curve off the middle halves of the
tunnels, in whose span the second curve of the move and the meridian are segments across and which
misses `Z` there, and a push supported in the box that carries the segment to the finger. -/
structure IsFingerPush (F : WindingFrame S (t + 1)) (a₀ δ₀ : ℝ) (q : ℕ) (i : ℤ) (κ ν : ℝ)
    (δ : Circle → S) (Z : Set S) (G : ℝ × ℝ → S) (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) : Prop where
  isBand : IsBand G
  isPositiveAt : IsPositiveAt G 0
  apply_zero : ∀ y, δ (Circle.exp y) = G (y, 0)
  tunnels : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ∉ halfBands F
  misses : ∀ p : ℝ × ℝ, p.1 ∈ fingerSpan a₀ δ₀ q i ν → |p.2| < 1 → G p ∉ Z
  low_iff : ∀ p : ℝ × ℝ, p.1 ∈ fingerSpan a₀ δ₀ q i ν → |p.2| < 1 →
    (G p ∈ range (graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) ↔
      p.1 = windowParam a₀ δ₀ q i (-(1 / 8) - ν))
  core_iff : ∀ p : ℝ × ℝ, p.1 ∈ fingerSpan a₀ δ₀ q i ν → |p.2| < 1 →
    (G p ∈ range (F.core F.μ) ↔ p.1 = windowParam a₀ δ₀ q (i + 1) 0)
  between_iff : ∀ p : ℝ × ℝ, p.1 ∈ fingerSpan a₀ δ₀ q i ν → |p.2| < 1 →
    ((∃ s θ, θ ∈ Ioo (lowHeight κ ν F.s₀ s) 0 ∧ G p = F.band F.μ (s, θ)) ↔
      p.1 ∉ Icc (windowParam a₀ δ₀ q i (-(1 / 8) - ν)) (windowParam a₀ δ₀ q (i + 1) 0))
  det_pos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det
  fixes : ∀ x, x ∉ G '' fingerBox a₀ δ₀ q i ν → e x = x
  apply_edge : ∀ u : ℝ, |u| < 1 →
    e (G (windowParam a₀ δ₀ q i (-(1 / 8) - ν), u)) = G (fingerEdge a₀ δ₀ q i ν u, u)

namespace IsFingerPush

variable {F : WindingFrame S (t + 1)} {a₀ δ₀ κ ν : ℝ} {q : ℕ} {i : ℤ} {δ : Circle → S} {Z : Set S}
  {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
  (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e)

include P

/-- **The push fixes** the curve, the middle halves of the tunnels and what the band misses. -/
theorem apply_eq_self {x : S} (hx : x ∈ range δ ∪ halfBands F ∪ Z) : e x = x := by
  refine P.fixes x fun ⟨p, hp, hpx⟩ => ?_
  obtain ⟨h1, h2⟩ := fingerBox_subset hp
  subst hpx
  rcases hx with (hx | hx) | hx
  · obtain ⟨u, hu⟩ := hx
    obtain ⟨y, rfl⟩ := Circle.exp_surjective u
    rw [P.apply_zero] at hu
    have := (P.isBand.injective (y, 0) p (by simp) h2 hu).1
    simp only at this
    linarith [hp.2.1]
  · exact P.tunnels p h2 hx
  · exact P.misses p h1 h2 hx

/-- The push fixes the translates. -/
theorem apply_eq_self_family {x : S} (hx : x ∈ circleSet (fractionalFamily F δ)) : e x = x := by
  obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hx
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [fractionalFamily_self]
    exact P.apply_eq_self (Or.inl (Or.inl ⟨u, rfl⟩))
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [fractionalFamily_exp δ hj]
    exact P.apply_eq_self (Or.inl (Or.inr (band_mem_halfBands hj
      ((translateHeight_spec.2.2 s).trans (by norm_num)))))

/-- The push fixes the waves, so it carries a family of waves to one. -/
theorem comp_waveFamily {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 2) (γ : Circle → S) :
    (fun j => ⇑e ∘ waveFamily F v γ j) = waveFamily F v (⇑e ∘ γ) := by
  funext j
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [waveFamily_self, waveFamily_self]
  · funext u
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [comp_apply, waveFamily_exp _ _ hj, waveFamily_exp _ _ hj]
    exact P.apply_eq_self (Or.inl (Or.inr (band_mem_halfBands hj
      ((Isotopy.abs_wave_le v s).trans hv))))

/-- The pushed second curve misses the tunnels. -/
theorem missesTunnels_pushed (hb : ∀ s, |lowHeight κ ν F.s₀ s| < 1) :
    MissesTunnels F (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) := by
  intro j hj p hp u h
  have hfix : e (F.band j p) = F.band j p :=
    P.apply_eq_self (Or.inl (Or.inr (band_mem_halfBands hj hp)))
  exact missesTunnels_graphCircle hb j hj p hp u (e.injective (hfix.trans h))

/-- The push keeps the box. -/
theorem mem_box_iff {x : S} :
    e x ∈ G '' fingerBox a₀ δ₀ q i ν ↔ x ∈ G '' fingerBox a₀ δ₀ q i ν := by
  refine ⟨fun h => by_contra fun hn => hn (by rwa [P.fixes x hn] at h), fun h => ?_⟩
  by_contra hn
  exact hn (by rwa [show e x = x from e.injective (P.fixes _ hn)])

variable (hq : 0 < q) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hν : 0 < ν) (hν' : ν < 1 / 8)

include hq hδ hδ1 hν hν'

/-- Points of the span are read once. -/
theorem eq_of_span {p p' : ℝ × ℝ} (hp : p.1 ∈ fingerSpan a₀ δ₀ q i ν) (h : |p.2| < 1)
    (hp' : p'.1 ∈ fingerSpan a₀ δ₀ q i ν) (h' : |p'.2| < 1) (he : G p = G p') : p = p' := by
  obtain ⟨-, -, -, -, hlen⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  have hq1 : 2 * π / q ≤ 2 * π := div_le_self Real.two_pi_pos.le (by exact_mod_cast hq)
  exact P.isBand.eq_of_abs_lt h h' he (abs_lt.2
    ⟨by linarith [hp.1, hp.2, hp'.1, hp'.2], by linarith [hp.1, hp.2, hp'.1, hp'.2]⟩)

/-- **The finger in the band**: over the span the pushed curve is the pushed segment. -/
theorem mem_range_pushed_iff {p : ℝ × ℝ} (hp : p.1 ∈ fingerSpan a₀ δ₀ q i ν) (hp' : |p.2| < 1) :
    G p ∈ range (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) ↔
      p.1 = fingerEdge a₀ δ₀ q i ν p.2 := by
  obtain ⟨h01, -, -, -, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨hout, hmem, -⟩ := fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  have hA : windowParam a₀ δ₀ q i (-(1 / 8) - ν) ∈ fingerSpan a₀ δ₀ q i ν := by
    obtain ⟨-, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
    exact ⟨h01.le, by linarith⟩
  rw [range_comp]
  constructor
  · rintro ⟨x, hx, hex⟩
    by_cases hbox : x ∈ G '' fingerBox a₀ δ₀ q i ν
    · obtain ⟨p', hp₁, rfl⟩ := hbox
      obtain ⟨h1, h2⟩ := fingerBox_subset hp₁
      have e' : p'.1 = windowParam a₀ δ₀ q i (-(1 / 8) - ν) := (P.low_iff p' h1 h2).1 hx
      rw [show p' = (windowParam a₀ δ₀ q i (-(1 / 8) - ν), p'.2) from Prod.ext e' rfl,
        P.apply_edge _ h2] at hex
      have hs : fingerEdge a₀ δ₀ q i ν p'.2 ∈ fingerSpan a₀ δ₀ q i ν := by
        obtain ⟨-, -, -, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
        exact ⟨h01.le.trans (hmem _).1, by linarith [(hmem p'.2).2]⟩
      have := P.eq_of_span hq hδ hδ1 hν hν' (p := (fingerEdge a₀ δ₀ q i ν p'.2, p'.2)) hs h2 hp
        hp' hex
      rw [← this]
    · rw [P.fixes x hbox] at hex
      subst hex
      have e' : p.1 = windowParam a₀ δ₀ q i (-(1 / 8) - ν) := (P.low_iff p hp hp').1 hx
      rw [hout _ hp' fun hu => hbox (mem_image_of_mem G ⟨⟨?_, ?_⟩, hu⟩), e']
      · rw [e']; exact h01
      · rw [e']
        obtain ⟨-, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
        linarith
  · intro he
    exact ⟨G (windowParam a₀ δ₀ q i (-(1 / 8) - ν), p.2), (P.low_iff (_, p.2) hA hp').2 rfl,
      by rw [P.apply_edge _ hp', ← he]⟩

/-- **The crossings of the finger with the meridian** are the two places of the segment. -/
theorem mem_core_pushed (hneg : ∀ s, lowHeight κ ν F.s₀ s ≠ 0)
    (hb : ∀ s, |lowHeight κ ν F.s₀ s| < 1) {x : S} (hx : x ∈ range (F.core F.μ))
    (hx' : x ∈ range (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) :
    ∃ u, |u| < 1 ∧ fingerEdge a₀ δ₀ q i ν u = windowParam a₀ δ₀ q (i + 1) 0 ∧
      x = G (windowParam a₀ δ₀ q (i + 1) 0, u) := by
  obtain ⟨w, hw⟩ := hx'
  by_cases hbox : x ∈ G '' fingerBox a₀ δ₀ q i ν
  · obtain ⟨p, hp, rfl⟩ := hbox
    obtain ⟨h1, h2⟩ := fingerBox_subset hp
    have e1 : p.1 = windowParam a₀ δ₀ q (i + 1) 0 := (P.core_iff p h1 h2).1 hx
    have e2 := (P.mem_range_pushed_iff hq hδ hδ1 hν hν' h1 h2).1 ⟨w, hw⟩
    exact ⟨p.2, h2, e2.symm.trans e1, by rw [← e1]⟩
  · obtain ⟨v, hv⟩ := hx
    obtain ⟨s, rfl⟩ := Circle.exp_surjective w
    obtain ⟨r, rfl⟩ := Circle.exp_surjective v
    simp only [comp_apply] at hw
    have hlow : F.core F.μ (Circle.exp r) =
        graphCircle (F.band F.μ) (lowHeight κ ν F.s₀) (Circle.exp s) :=
      hv.trans (e.injective ((P.fixes x hbox).trans hw.symm))
    obtain ⟨⟨-, -⟩, -, hper⟩ := moveHeight_spec κ ν F.s₀
    rw [F.core_exp, graphCircle,
      Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hper)] at hlow
    exact absurd ((F.isBand F.μ).injective (r, 0) (s, lowHeight κ ν F.s₀ s) (by norm_num) (hb s)
      hlow).1.symm (hneg s)

end IsFingerPush

end KnotFloer.SurgeryFormula

end
