/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.LinkingIntegral
import Canon.Lemmas.Kontsevich.FramedLimit.Bridge

/-!
# The integrals of the chords between two knots and the linking number

The sum of the integrals of the forms of all chords between the edges of two disjoint Morse knots is
half of their linking number: the linking number is the integral over the heights of the sum of
`± d(z - z') / (z - z')` over the pairs of points, divided by `2πi`.

## Main results

* `Kontsevich.FramedLimit.sum_integral_mixedChords_form`
-/

open ChordDiagram MeasureTheory Set
open scoped Manifold

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance Checks.LinkingIntegral

variable {K K' : Knot3} {M M' : Picture} {s : Fin (M.c + 1) → ℝ} {s' : Fin (M'.c + 1) → ℝ}
  {P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}

theorem height_congr {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {i : Fin n}
    (h : L i = K 0) : L.height i = K.height 0 :=
  funext fun y => congrFun (congrArg _ (congrFun h y)) 2

/-- The sign, the slope and the complex coordinate of a point of a component depend on the curve of
the component alone. -/
theorem point_congr {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {i : Fin n}
    (h : L i = K 0) (x : ℝ) : integral.sign L (i, x) = integral.sign K (0, x) ∧
      integral.slope L (i, x) = integral.slope K (0, x) ∧
      integral.planar L i x = integral.planar K 0 x := by
  have hp : integral.planar L i = integral.planar K 0 := funext fun y => by
    unfold integral.planar
    rw [h]
  refine ⟨?_, ?_, congrFun hp x⟩
  · unfold integral.sign
    rw [height_congr h]
  · unfold integral.slope
    rw [height_congr h, hp]

/-- At a height without critical points the forms of the chords add up to the sum over the pairs of
points of the two knots. -/
theorem sum_mixedChords_form (hP : M.PresentsBy K s) (hP' : M'.PresentsBy K' s') (h0 : P 0 = K 0)
    (h1 : P 1 = K' 0) {t : ℝ} (ht : ∀ x, K.height 0 x = t → deriv (K.height 0) x ≠ 0)
    (ht' : ∀ x, K'.height 0 x = t → deriv (K'.height 0) x ≠ 0) :
    ∑ q, (mixedChords K K' M M' s s').form q t =
      (4 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∑ᶠ p ∈ pairs P 0 1 t, pairForm P 0 1 p := by
  classical
  set W : Finset (Fin M.c × Fin M'.c) :=
    Finset.univ.filter fun q => M.Alive q.1 t ∧ M'.Alive q.2 t with hW
  set Φ : Fin M.c × Fin M'.c → ℝ × ℝ :=
    fun q => ((edgePoint K s q.1 t).2, (edgePoint K' s' q.2 t).2) with hΦ
  have himg : pairs P 0 1 t = Φ '' (W : Set _) := by
    ext p
    constructor
    · rintro ⟨hp1, hp2, hp3, hp4⟩
      unfold Knot.Link.height at hp3 hp4
      rw [h0] at hp3
      rw [h1] at hp4
      obtain ⟨e, he, hpe⟩ := exists_edgePoint_eq_of_deriv_ne_zero hP ht hp1 hp3
      obtain ⟨f, hf, hpf⟩ := exists_edgePoint_eq_of_deriv_ne_zero hP' ht' hp2 hp4
      exact ⟨(e, f), Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, he, hf⟩),
        Prod.ext hpe hpf⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨-, he, hf⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
      refine ⟨edgePoint_mem _ _ _ _, edgePoint_mem _ _ _ _, ?_, ?_⟩
      · unfold Knot.Link.height
        rw [h0]
        exact hP.height_edgePoint he
      · unfold Knot.Link.height
        rw [h1]
        exact hP'.height_edgePoint hf
  have hinj : InjOn Φ (W : Set _) := by
    intro q hq q' hq' h
    obtain ⟨-, ha⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
    obtain ⟨-, ha'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq')
    have hj := Prod.ext_iff.1 h
    exact Prod.ext (hP.edgePoint_injective ha.1 ha'.1 (Prod.ext rfl hj.1))
      (hP'.edgePoint_injective ha.2 ha'.2 (Prod.ext rfl hj.2))
  rw [himg, finsum_mem_image hinj, finsum_mem_coe_finset, Finset.mul_sum, hW, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : M.Alive q.1 t ∧ M'.Alive q.2 t
  · obtain ⟨h2, h3, h4⟩ := point_congr h0 (edgePoint K s q.1 t).2
    obtain ⟨h5, h6, h7⟩ := point_congr h1 (edgePoint K' s' q.2 t).2
    rw [if_pos hq]
    refine (if_pos hq).trans ?_
    unfold pairForm
    rw [h2.trans (hP.sign_edgePoint hq.1), h5.trans (hP'.sign_edgePoint hq.2),
      h3.trans (hP.slope_edgePoint hq.1), h6.trans (hP'.slope_edgePoint hq.2),
      h4.trans (hP.planar_edgePoint hq.1), h7.trans (hP'.planar_edgePoint hq.2),
      Bool.cond_eq_ite, Bool.cond_eq_ite, mul_assoc]
  · rw [if_neg hq, mixedChords_form_eq_zero hq]

/-- **The degree one of the chords between two knots.**  The sum of the integrals of the forms of
the chords between two Morse knots is half of their linking number. -/
theorem sum_integral_mixedChords_form (hP : M.PresentsBy K s) (hP' : M'.PresentsBy K' s')
    (hM : K.IsMorse) (hM' : K'.IsMorse) (P : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)
    (h0 : P 0 = K 0) (h1 : P 1 = K' 0)
    (hint : ∀ q, Integrable ((mixedChords K K' M M' s s').form q)) :
    ∑ q, ∫ t, (mixedChords K K' M M' s s').form q t = (P.linkingNumber 0 1 : ℂ) / 2 := by
  have hPM : P.IsMorse := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [height_congr h0]
      exact hM 0
    · rw [height_congr h1]
      exact hM' 0
  have hae : ∀ᵐ t : ℝ, ∑ q, (mixedChords K K' M M' s s').form q t =
      (4 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∑ᶠ p ∈ pairs P 0 1 t, pairForm P 0 1 p := by
    filter_upwards [ae_isRegularLevel hM 0, ae_isRegularLevel hM' 0] with t ht ht'
    exact sum_mixedChords_form hP hP' h0 h1 (fun x hx => (ht x hx).2 0 x hx)
      fun x hx => (ht' x hx).2 0 x hx
  rw [← integral_finsetSum _ fun q _ => hint q, integral_congr_ae hae, integral_const_mul,
    linkingNumber_eq_integral hPM (by decide)]
  have := Complex.I_ne_zero
  have := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  ring

end Kontsevich.FramedLimit

end
