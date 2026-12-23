/-
Winding numbers below a line with zeros.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.BaseWinding

/-!
# Winding numbers below a line with zeros

A periodic function is given on a strip below the real line, and vanishes at the multiples of the
period only. Its angle below the line grows by one integer along the period, which is known from the
angle along the line between two zeros and from the half turn around a zero.

## Main definitions

* `lowerPoint a`: the plane folded onto the lower side of the real line.

## Main results

* `IsAngleOn.add_two_pi_of_lower`: the growth of the angle below the real line.
-/

open Set Filter Kuperberg
open scoped Topology Real ComplexConjugate

namespace FurtherProofs.KuperbergFramed

/-- The plane folded along the real line onto its lower side, and cut off at the height `-a`. -/
noncomputable def lowerPoint (a : ℝ) (z : ℂ) : ℂ := ⟨z.re, -min |z.im| a⟩

theorem continuous_lowerPoint (a : ℝ) : Continuous (lowerPoint a) :=
  Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk
    ((Complex.continuous_im.abs.min continuous_const).neg))

theorem lowerPoint_im_mem {a : ℝ} (ha : 0 ≤ a) (z : ℂ) : (lowerPoint a z).im ∈ Icc (-a) 0 :=
  ⟨neg_le_neg (min_le_right _ _), neg_nonpos.2 (le_min (abs_nonneg _) ha)⟩

theorem lowerPoint_ofReal {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : lowerPoint a x = x :=
  Complex.ext rfl (by simp [lowerPoint, ha])

theorem lowerPoint_conj {a : ℝ} {z : ℂ} (h1 : -a ≤ z.im) (h2 : z.im ≤ 0) :
    lowerPoint a (conj z) = z :=
  Complex.ext (Complex.conj_re z) (by
    rw [lowerPoint, Complex.conj_im, abs_neg, abs_of_nonpos h2, min_eq_left (by linarith), neg_neg])

theorem lowerPoint_eq_self {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : (lowerPoint a z).im = 0) :
    lowerPoint a z = z := by
  have h1 : min |z.im| a = 0 := neg_eq_zero.1 hz
  have h2 : |z.im| = 0 := (min_eq_iff.1 h1).elim (fun h => h.1) fun h => absurd h.1 ha.ne'
  exact Complex.ext rfl (hz.trans (abs_eq_zero.1 h2).symm)

theorem norm_lowerPoint_le {a : ℝ} (ha : 0 ≤ a) (z : ℂ) : ‖lowerPoint a z‖ ≤ ‖z‖ := by
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
  refine Real.sqrt_le_sqrt ?_
  have h1 : 0 ≤ min |z.im| a := le_min (abs_nonneg _) ha
  have h2 : min |z.im| a * min |z.im| a ≤ z.im * z.im := by
    rw [← abs_mul_abs_self z.im]
    exact mul_self_le_mul_self h1 (min_le_left _ _)
  change z.re * z.re + -min |z.im| a * -min |z.im| a ≤ _
  linarith

/-- **The angle below the real line** grows by the angle between two zeros less half a turn. -/
theorem IsAngleOn.add_two_pi_of_lower {n Z : ℂ → ℂ} {a : ℝ} (ha : a < 0)
    (hn : ∀ z : ℂ, z.im ∈ Ioc a 0 → ContinuousAt n z)
    (h0 : ∀ z : ℂ, z.im ∈ Ioc a 0 → n z = 0 → ∃ k : ℤ, z = (2 * π * k : ℝ))
    (hper : ∀ z : ℂ, z.im ∈ Ioc a 0 → n (z + (2 * π : ℝ)) = n z) {ψ : ℝ → ℝ}
    (hψ : IsAngleOn (fun τ : ℝ => n τ) ψ (Ioo 0 (2 * π))) {ψ₀ ψ₁ : ℝ}
    (hψ₀ : Tendsto ψ (𝓝[>] 0) (𝓝 ψ₀)) (hψ₁ : Tendsto ψ (𝓝[<] (2 * π)) (𝓝 ψ₁)) {r : ℝ} (hr : 0 < r)
    (hZ : ∀ᶠ z in 𝓝 0, ContinuousAt Z z) (hZ0 : Z 0 ≠ 0) {A : ℂ → ℝ}
    (hA : IsAngleOn (fun z => n z * Z z) A {z | z ≠ 0 ∧ ‖z‖ < r ∧ z.im ≤ 0})
    (hA1 : ∀ x : ℝ, x ∈ Ioo 0 r → |A x| < 1 / 4 ∧ |A (-x) - 1 / 2| < 1 / 4) {w : ℤ}
    (hw : ψ₁ - ψ₀ = w + 1 / 2) {Ψ : ℂ → ℝ} (hΨ : IsAngleOn n Ψ {z | z.im ∈ Ioo a 0}) {z : ℂ}
    (hz : z.im ∈ Ioo a 0) : Ψ (z + (2 * π : ℝ)) = Ψ z + w := by
  have ha1 : 0 < -a / 2 := by linarith
  have ha2 := ha1.le
  let ρ := lowerPoint (-a / 2)
  have hρ : Continuous ρ := continuous_lowerPoint _
  have hρa (z : ℂ) : (ρ z).im ∈ Ioc a 0 := by
    obtain ⟨h1, h2⟩ := lowerPoint_im_mem ha2 z
    exact ⟨by linarith, h2⟩
  have hρx (x : ℝ) : ρ x = x := lowerPoint_ofReal ha2 x
  have hρ0 : ρ 0 = 0 := by simpa using hρx 0
  have hρt (z : ℂ) : ρ (z + (2 * π : ℝ)) = ρ z + (2 * π : ℝ) := by
    apply Complex.ext <;> simp [ρ, lowerPoint]
  have hzero (z : ℂ) (hz : (n ∘ ρ) z = 0) : ∃ k : ℤ, z = (2 * π * k : ℝ) := by
    obtain ⟨k, hk⟩ := h0 _ (hρa z) hz
    exact ⟨k, (lowerPoint_eq_self ha1 ((congrArg Complex.im hk).trans
      (Complex.ofReal_im _))).symm.trans hk⟩
  have hA' : IsAngleOn (fun z => (n ∘ ρ) z * (Z ∘ ρ) z) (A ∘ ρ)
      {z | z ≠ 0 ∧ ‖z‖ < r ∧ 0 ≤ z.im} := by
    exact hA.comp hρ.continuousOn fun z hz => ⟨fun h => hz.1 ((lowerPoint_eq_self ha1
      (congrArg Complex.im h)).symm.trans h), (norm_lowerPoint_le ha2 z).trans_lt hz.2.1, (hρa z).2⟩
  have hA1' (x : ℝ) (hx : x ∈ Ioo 0 r) : |(A ∘ ρ) x| < 1 / 4 ∧ |(A ∘ ρ) (-x) - 1 / 2| < 1 / 4 := by
    have h := hρx (-x)
    rw [Complex.ofReal_neg] at h
    rw [Function.comp_apply, Function.comp_apply, hρx, h]
    exact hA1 x hx
  have hZ' : ∀ᶠ z in 𝓝 0, ContinuousAt (Z ∘ ρ) z := by
    have h1 : Tendsto ρ (𝓝 0) (𝓝 0) := by simpa [hρ0] using hρ.tendsto 0
    exact (h1.eventually hZ).mono fun z hz => hz.comp hρ.continuousAt
  obtain ⟨Φ, hΦ, hΦw⟩ := exists_isAngleOn_upper (continuous_iff_continuousAt.2 fun z =>
    (hn _ (hρa z)).comp hρ.continuousAt) hzero
    (fun z => by rw [Function.comp_apply, hρt, hper _ (hρa z), Function.comp_apply])
    (hψ.congr fun x _ => by rw [Function.comp_apply, hρx]) hψ₀ hψ₁ hr hZ'
    (by rwa [Function.comp_apply, hρ0]) hA' hA1' hw
  -- comparison below the line
  have hS (c : ℝ) : Convex ℝ {z : ℂ | z.im ∈ Ioo c 0} :=
    (convex_halfSpace_im_gt c).inter (convex_halfSpace_im_lt 0)
  have hc : IsAngleOn n (Φ ∘ conj) {z : ℂ | z.im ∈ Ioo (a / 2) 0} := by
    refine (hΦ.comp (φ := conj) Complex.continuous_conj.continuousOn fun z hz => ?_).congr
      fun z hz => ?_
    · simpa using hz.2
    · have h : ρ (conj z) = z := lowerPoint_conj (by linarith [hz.1]) hz.2.le
      rw [Function.comp_apply, h]
  obtain ⟨m, hm⟩ := hc.exists_int (hΨ.mono fun z hz => ⟨by linarith [hz.1], hz.2⟩)
    (hS (a / 2)).isPreconnected
  obtain ⟨v, hv⟩ := hΨ.exists_int ((hΨ.comp (φ := fun z : ℂ => z + (2 * π : ℝ))
    (U := {z | z.im ∈ Ioo a 0}) (by fun_prop) fun z hz => by simpa using hz).congr
      fun z hz => (hper z ⟨hz.1, hz.2.le⟩).symm) (hS a).isPreconnected
  have h1 : (⟨0, a / 4⟩ : ℂ).im ∈ Ioo (a / 2) 0 := ⟨by simp; linarith, by simp; linarith⟩
  have h2 : (⟨0, a / 4⟩ : ℂ).im ∈ Ioo a 0 := ⟨by linarith [h1.1], h1.2⟩
  have h3 := hv _ h2
  rw [hm _ (by simpa using h1), hm _ h1, Function.comp_apply, Function.comp_apply, map_add,
    Complex.conj_ofReal, hΦw _ (by simp; linarith)] at h3
  rw [hv z hz]
  linarith

end FurtherProofs.KuperbergFramed
