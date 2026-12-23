/-
Corner angles in the symmetric square of the plane: a cap of the unit disk and a fixed point.
-/
import Canon.Lemmas.HeegaardFloer.VietaDiagonal

/-!
# Corners with different angles in the symmetric square of the plane

At a point of the two tori of a symmetric square the corner angle is the sum, over the two
points of the pair, of the angles between the curves of the two families there.  This file
computes an example in which the two summands behave differently: the line `Im w = 1 / 2` and
the unit circle without the point `-i` bound a cap of the unit disk with the corners
`capLeft = exp (5πi/6)` and `capRight = exp (πi/6)`, where the angle from the line to the circle
is `π / 3` and `2π / 3`; the line `Im w = 2` and the line `Re w = 2` meet at `2 + 2i` at a right
angle.  From the pair `{capLeft, 2 + 2i}` to the pair `{capRight, 2 + 2i}` every Whitney disk
has Maslov index one: the boundary arcs contribute `4π / 3` and the corners `2π / 3`, all of it
at the point of the pair on the first line.  The two lines are taken in both orders, so that
this point is the first or the second of the pair.

## Main results

* `HeegaardFloer.VietaModel.isCornerAngle_vieta_iff_of`: the corner angle at a point of the
  symmetric square from the tangent lines at the two points of the pair.
* `HeegaardFloer.VietaModel.hasMaslovIndex_capLines_iff_one_of_isWhitneyDisk`,
  `HeegaardFloer.VietaModel.hasMaslovIndex_capLinesSwap_iff_one_of_isWhitneyDisk`: the Maslov index.
* `HeegaardFloer.VietaModel.isWhitneyDisk_pairDisk_capDisk`,
  `HeegaardFloer.VietaModel.isWhitneyDisk_pairDisk_capDisk_swap`: a Whitney disk.
-/

noncomputable section

namespace HeegaardFloer
namespace VietaModel

open scoped Manifold ContDiff Real Topology
open Complex Metric ModelDisk PlaneModel

/-! ### Corner angles in the symmetric square -/

/-- At a point of the first of two curves away from the closure of the second, the tangent
vectors of the union of the two curves are those of the first. -/
theorem isTangentVector_iUnion_iff_zero {b : Fin 2 → Set ℂ} {p τ : ℂ} (hp : p ∈ b 0)
    (h : p ∉ closure (b 1)) : IsTangentVector (⋃ j, b j) p τ ↔ IsTangentVector (b 0) p τ := by
  constructor
  · intro ht
    have hsub : (⋃ j, b j) ⊆ b 0 ∪ b 1 := Set.iUnion_subset fun j => by
      fin_cases j
      · exact Set.subset_union_left
      · exact Set.subset_union_right
    exact isTangentVector_of_union (isTangentVector_mono hsub ht) hp h
  · exact isTangentVector_mono (Set.subset_iUnion b 0)

/-- At a point of the second of two curves away from the closure of the first, the tangent
vectors of the union of the two curves are those of the second. -/
theorem isTangentVector_iUnion_iff_one {b : Fin 2 → Set ℂ} {p τ : ℂ} (hp : p ∈ b 1)
    (h : p ∉ closure (b 0)) : IsTangentVector (⋃ j, b j) p τ ↔ IsTangentVector (b 1) p τ := by
  constructor
  · intro ht
    have hsub : (⋃ j, b j) ⊆ b 1 ∪ b 0 := Set.iUnion_subset fun j => by
      fin_cases j
      · exact Set.subset_union_right
      · exact Set.subset_union_left
    exact isTangentVector_of_union (isTangentVector_mono hsub ht) hp h
  · exact isTangentVector_mono (Set.subset_iUnion b 1)

/-- The corner angle at the image of a pair `p` of points on the curves of the first family,
when `p` is the only such pair with this image, the tangent lines of these curves at the two
points are spanned by `va 0`, `va 1` and those of the curves of the second family by `vb 0`,
`vb 1`: the sum of the two angles from `va k` to `vb k`. -/
theorem isCornerAngle_vieta_iff_of {a b : Fin 2 → Set ℂ} {p va vb : Fin 2 → ℂ}
    (hp : ∀ k, p k ∈ a k)
    (huniq : ∀ p' : Fin 2 → ℂ, (∀ k, p' k ∈ a k) → vieta p' = vieta p → p' = p)
    (hta : ∀ k τ, IsTangentVector (a k) (p k) τ ↔ ∃ r : ℝ, τ = r * va k)
    (htb : ∀ k τ, IsTangentVector (⋃ j, b j) (p k) τ ↔ ∃ r : ℝ, τ = r * vb k)
    (hne : ∀ k, (vb k / va k).im ≠ 0) {Θ : ℝ} :
    IsCornerAngle vieta a b (vieta p) Θ ↔ Θ = ∑ k, lineAngle (va k) (vb k) := by
  constructor
  · rintro ⟨p', ta, tb, hq, hk, rfl⟩
    obtain rfl := huniq p' (fun k => (hk k).1) hq
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨-, hta', hta0, htb', htb0⟩ := hk k
    obtain ⟨r, hr⟩ := (hta k _).1 hta'
    obtain ⟨s, hs⟩ := (htb k _).1 htb'
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact hta0 (by rw [hr]; simp)
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact htb0 (by rw [hs]; simp)
    rw [hr, hs, lineAngle_real_mul (hne k) hr0 hs0]
  · rintro rfl
    have hva : ∀ k, va k ≠ 0 := fun k h0 => hne k (by rw [h0, div_zero, zero_im])
    have hvb : ∀ k, vb k ≠ 0 := fun k h0 => hne k (by rw [h0, zero_div, zero_im])
    exact ⟨p, va, vb, rfl, fun k => ⟨hp k, (hta k _).2 ⟨1, by simp⟩, hva k,
      (htb k _).2 ⟨1, by simp⟩, hvb k⟩, rfl⟩

/-- A pair of points on two different horizontal lines is determined by its sum and its
product. -/
theorem eq_of_vieta_eq_of_mem_horizontal {c₀ c₁ : ℝ} (h : c₀ ≠ c₁) {p p' : Fin 2 → ℂ}
    (hp : ∀ k, p k ∈ (![{w : ℂ | w.im = c₀}, {w : ℂ | w.im = c₁}] : Fin 2 → Set ℂ) k)
    (hp' : ∀ k, p' k ∈ (![{w : ℂ | w.im = c₀}, {w : ℂ | w.im = c₁}] : Fin 2 → Set ℂ) k)
    (hv : vieta p' = vieta p) : p' = p := by
  rcases eq_or_eq_of_vieta_eq hv with ⟨h0, h1⟩ | ⟨h0, -⟩
  · funext k
    fin_cases k
    · exact h0
    · exact h1
  · exfalso
    have e0 : (p' 0).im = c₀ := hp' 0
    have e1 : (p 1).im = c₁ := hp 1
    rw [h0, e1] at e0
    exact h e0.symm

/-- The torus of two curves does not depend on their order. -/
theorem torus_vieta_swap (A A' : Set ℂ) : torus.model vieta ![A', A] = torus.model vieta ![A, A'] := by
  have key : ∀ B B' : Set ℂ, torus.model vieta ![B', B] ⊆ torus.model vieta ![B, B'] := by
    rintro B B' x ⟨P, hP, rfl⟩
    exact ⟨![P 1, P 0], fun k => by
      fin_cases k
      · exact hP 1
      · exact hP 0, vieta_swap _ _⟩
  exact Set.Subset.antisymm (key A A') (key A' A)

/-! ### A cap of the unit disk and a fixed point -/

/-- The function `angleβ` is an angle function of the torus of the vertical line and the
circle. -/
theorem isTorusAngle_betaCurves : IsTorusAngle betaCurves angleβ := by
  intro P hP
  obtain ⟨h0, h1⟩ := forall_mem_beta_iff.1 hP
  refine ⟨continuousAt_angleβ hP, fun τ hτ => ?_, ![I, I * P 1], fun k => ?_,
    ‖disc (vieta P)‖, norm_pos_iff.2 (slitPlane_ne_zero (disc_mem_slitPlane hP)), ?_⟩
  · obtain ⟨r₀, hr₀⟩ := (isTangentVector_vertical_iff_exists (c := 2) h0).1 (hτ 0)
    obtain ⟨r₁, hr₁⟩ := (isTangentVector_puncturedCircle_iff h1 _).1 (hτ 1)
    refine ⟨(r₀ * r₁) ^ 2 * ‖disc (vieta P)‖, by positivity, ?_⟩
    rw [hr₀, hr₁]
    exact sq_eq_beta hP r₀ r₁
  · fin_cases k
    · exact (isTangentVector_vertical_iff_exists (c := 2) h0).2 ⟨1, by simp⟩
    · exact (isTangentVector_puncturedCircle_iff h1 _).2 ⟨1, by simp⟩
  · have := sq_eq_beta hP 1 1
    simpa using this

/-- The line `Im w = 1 / 2`, which cuts the cap from the unit disk, and the line `Im w = 2`. -/
abbrev capLines : Fin 2 → Set ℂ :=
  ![{w : ℂ | w.im = 1 / 2}, {w : ℂ | w.im = 2}]

/-- The same two lines in the other order. -/
abbrev capLinesSwap : Fin 2 → Set ℂ :=
  ![{w : ℂ | w.im = 2}, {w : ℂ | w.im = 1 / 2}]

/-- The real part of a corner of the cap is less than `2`. -/
theorem re_cap_lt_two {e : ℂ} (he : e = capLeft ∨ e = capRight) : e.re < 2 := by
  have h := Real.cos_le_one (π / 6)
  have h' := Real.neg_one_le_cos (π / 6)
  rcases he with rfl | rfl
  · rw [re_capLeft]
    linarith
  · rw [re_capRight]
    linarith

/-- The real part of a corner of the cap is not zero. -/
theorem re_cap_ne_zero {e : ℂ} (he : e = capLeft ∨ e = capRight) : e.re ≠ 0 := by
  have h : 0 < Real.cos (π / 6) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rcases he with rfl | rfl
  · rw [re_capLeft]
    linarith
  · rw [re_capRight]
    exact h.ne'

/-- The imaginary part of a corner of the cap is `1 / 2`. -/
theorem im_cap {e : ℂ} (he : e = capLeft ∨ e = capRight) : e.im = 1 / 2 := by
  rcases he with rfl | rfl
  · exact im_capLeft
  · exact im_capRight

/-- The corners of the cap lie on the circle. -/
theorem cap_mem {e : ℂ} (he : e = capLeft ∨ e = capRight) :
    e ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} := by
  rcases he with rfl | rfl
  · exact capLeft_mem
  · exact capRight_mem

/-- The corners of the cap are away from the vertical line. -/
theorem cap_notMem_closure_vertical {e : ℂ} (he : e = capLeft ∨ e = capRight) :
    e ∉ closure {w : ℂ | w.re = 2} := by
  have hc : IsClosed {w : ℂ | w.re = 2} := isClosed_eq Complex.continuous_re continuous_const
  rw [hc.closure_eq]
  exact (re_cap_lt_two he).ne

/-- At the right corner of the cap the angle from the line to the circle is `2π / 3`. -/
theorem lineAngle_one_I_mul_capRight : lineAngle 1 (I * capRight) = 2 * π / 3 := by
  have e : I * capRight = Complex.exp ((2 * π / 3 : ℝ) * I) * 1 := by
    rw [capRight, I_mul_exp, mul_one, show π / 6 + π / 2 = 2 * π / 3 by ring]
  rw [e, lineAngle_exp_mul one_ne_zero (by positivity) (by linarith [Real.pi_pos])]

/-- At the left corner of the cap the angle from the line to the circle is `π / 3`. -/
theorem lineAngle_one_I_mul_capLeft : lineAngle 1 (I * capLeft) = π / 3 := by
  have e : I * capLeft = ((-1 : ℝ) : ℂ) * (Complex.exp ((π / 3 : ℝ) * I) * 1) := by
    rw [capLeft, I_mul_exp, mul_one, show 5 * π / 6 + π / 2 = π / 3 + π by ring]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hsin : 0 < Real.sin (π / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have him : (Complex.exp ((π / 3 : ℝ) * I) * 1 / 1).im ≠ 0 := by
    rw [mul_one, div_one, Complex.exp_ofReal_mul_I_im]
    exact hsin.ne'
  have e2 := lineAngle_real_mul him one_ne_zero (show (-1 : ℝ) ≠ 0 by norm_num)
  rw [ofReal_one, one_mul] at e2
  rw [e, e2, lineAngle_exp_mul one_ne_zero (by positivity) (by linarith [Real.pi_pos])]

/-- The corner angle at the pair `{e, 2 + 2i}`, for `e` a corner of the cap and the line of the
cap first: the angle at `e` plus a right angle. -/
theorem isCornerAngle_capLines_iff {e : ℂ} (he : e = capLeft ∨ e = capRight) {Θ : ℝ} :
    IsCornerAngle vieta capLines betaCurves (vieta ![e, 2 + 2 * I]) Θ ↔
      Θ = lineAngle 1 (I * e) + π / 2 := by
  have hp : ∀ k, (![e, 2 + 2 * I] : Fin 2 → ℂ) k ∈ capLines k := fun k => by
    fin_cases k
    · exact im_cap he
    · simp
  rw [isCornerAngle_vieta_iff_of (va := ![1, 1]) (vb := ![I * e, I]) hp
    (fun p' hp' hv => eq_of_vieta_eq_of_mem_horizontal (by norm_num) hp hp' hv)
    (fun k τ => ?_) (fun k τ => ?_) (fun k => ?_), Fin.sum_univ_two]
  · change Θ = lineAngle 1 (I * e) + lineAngle 1 I ↔ _
    rw [lineAngle_one_I]
  · fin_cases k
    · simpa using isTangentVector_horizontal_iff_exists (c := 1 / 2) (τ := τ) (im_cap he)
    · simpa using isTangentVector_horizontal_iff_exists (c := 2) (p := 2 + 2 * I) (τ := τ)
        (by simp)
  · fin_cases k
    · exact (isTangentVector_iUnion_iff_one (b := betaCurves) (cap_mem he)
        (cap_notMem_closure_vertical he)).trans (isTangentVector_puncturedCircle_iff (cap_mem he) τ)
    · exact (isTangentVector_iUnion_iff_zero (b := betaCurves) (p := 2 + 2 * I) (by simp)
        notMem_closure_puncturedCircle).trans
          (isTangentVector_vertical_iff_exists (c := 2) (by simp))
  · fin_cases k
    · change (I * e / 1).im ≠ 0
      simpa using re_cap_ne_zero he
    · change (I / 1 : ℂ).im ≠ 0
      simp

/-- The corner angle at the pair `{2 + 2i, e}`, for `e` a corner of the cap and the line of the
cap second: a right angle plus the angle at `e`. -/
theorem isCornerAngle_capLinesSwap_iff {e : ℂ} (he : e = capLeft ∨ e = capRight) {Θ : ℝ} :
    IsCornerAngle vieta capLinesSwap betaCurves (vieta ![2 + 2 * I, e]) Θ ↔
      Θ = π / 2 + lineAngle 1 (I * e) := by
  have hp : ∀ k, (![2 + 2 * I, e] : Fin 2 → ℂ) k ∈ capLinesSwap k := fun k => by
    fin_cases k
    · simp
    · exact im_cap he
  rw [isCornerAngle_vieta_iff_of (va := ![1, 1]) (vb := ![I, I * e]) hp
    (fun p' hp' hv => eq_of_vieta_eq_of_mem_horizontal (by norm_num) hp hp' hv)
    (fun k τ => ?_) (fun k τ => ?_) (fun k => ?_), Fin.sum_univ_two]
  · change Θ = lineAngle 1 I + lineAngle 1 (I * e) ↔ _
    rw [lineAngle_one_I]
  · fin_cases k
    · simpa using isTangentVector_horizontal_iff_exists (c := 2) (p := 2 + 2 * I) (τ := τ)
        (by simp)
    · simpa using isTangentVector_horizontal_iff_exists (c := 1 / 2) (τ := τ) (im_cap he)
  · fin_cases k
    · exact (isTangentVector_iUnion_iff_zero (b := betaCurves) (p := 2 + 2 * I) (by simp)
        notMem_closure_puncturedCircle).trans
          (isTangentVector_vertical_iff_exists (c := 2) (by simp))
    · exact (isTangentVector_iUnion_iff_one (b := betaCurves) (cap_mem he)
        (cap_notMem_closure_vertical he)).trans (isTangentVector_puncturedCircle_iff (cap_mem he) τ)
  · fin_cases k
    · change (I / 1 : ℂ).im ≠ 0
      simp
    · change (I * e / 1).im ≠ 0
      simpa using re_cap_ne_zero he

/-- At the pair `{e, 2 + 2i}`, for `e` a corner of the cap, the two angle functions differ by
twice the argument of `-i e` plus `π`. -/
theorem angleβ_sub_angleα_cap {e : ℂ} (he : e = capLeft ∨ e = capRight) :
    angleβ (vieta ![e, 2 + 2 * I]) - angleα (vieta ![e, 2 + 2 * I]) = 2 * arg (-I * e) + π := by
  have hlt := re_cap_lt_two he
  have hroot : root (vieta ![e, 2 + 2 * I]) = e := by
    rw [vieta_swap]
    refine root_vieta (P := ![2 + 2 * I, e]) ?_
    change 0 < (2 + 2 * I - e).re
    simp
    linarith
  have hdisc : disc (vieta ![e, 2 + 2 * I]) = (e - (2 + 2 * I)) ^ 2 := disc_vieta _
  have him : 0 < (disc (vieta ![e, 2 + 2 * I])).im := by
    rw [hdisc, sq, mul_im]
    simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, I_re, I_im, re_ofNat, im_ofNat,
      im_cap he]
    nlinarith
  rw [angleβ, angleα, hroot, Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
  ring

/-- Every Whitney disk from `{capLeft, 2 + 2i}` to `{capRight, 2 + 2i}` has Maslov index one,
and no other Maslov index; the line of the cap is the first curve of its family. -/
theorem hasMaslovIndex_capLines_iff_one_of_isWhitneyDisk {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyDisk (torus.model vieta capLines) (torus.model vieta betaCurves)
      (vieta ![capLeft, 2 + 2 * I]) (vieta ![capRight, 2 + 2 * I]) U) {μ : ℤ} :
    HasMaslovIndex vieta capLines betaCurves (vieta ![capLeft, 2 + 2 * I])
      (vieta ![capRight, 2 + 2 * I]) U μ ↔ μ = 1 := by
  rw [hasMaslovIndex_iff_of_isTorusAngle (isTorusAngle_horizontal (by norm_num))
    isTorusAngle_betaCurves (fun Θ => isCornerAngle_capLines_iff (Or.inl rfl))
    (fun Θ => isCornerAngle_capLines_iff (Or.inr rfl)) hU, lineAngle_one_I_mul_capLeft,
    lineAngle_one_I_mul_capRight]
  have h1 := angleβ_sub_angleα_cap (Or.inl rfl)
  have h2 := angleβ_sub_angleα_cap (Or.inr rfl)
  rw [arg_neg_I_mul_capLeft] at h1
  rw [arg_neg_I_mul_capRight] at h2
  have hpi := Real.pi_pos
  constructor
  · intro h
    have h3 : π * (2 * (μ : ℝ)) = π * 2 := by linarith
    have h4 : (μ : ℝ) = 1 := by linarith [mul_left_cancel₀ hpi.ne' h3]
    exact_mod_cast h4
  · rintro rfl
    push_cast
    linarith

/-- Every Whitney disk from `{2 + 2i, capLeft}` to `{2 + 2i, capRight}` has Maslov index one,
and no other Maslov index; the line of the cap is the second curve of its family. -/
theorem hasMaslovIndex_capLinesSwap_iff_one_of_isWhitneyDisk
    {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyDisk (torus.model vieta capLinesSwap) (torus.model vieta betaCurves)
      (vieta ![2 + 2 * I, capLeft]) (vieta ![2 + 2 * I, capRight]) U) {μ : ℤ} :
    HasMaslovIndex vieta capLinesSwap betaCurves (vieta ![2 + 2 * I, capLeft])
      (vieta ![2 + 2 * I, capRight]) U μ ↔ μ = 1 := by
  rw [hasMaslovIndex_iff_of_isTorusAngle (isTorusAngle_horizontal (by norm_num))
    isTorusAngle_betaCurves (fun Θ => isCornerAngle_capLinesSwap_iff (Or.inl rfl))
    (fun Θ => isCornerAngle_capLinesSwap_iff (Or.inr rfl)) hU, lineAngle_one_I_mul_capLeft,
    lineAngle_one_I_mul_capRight, vieta_swap (2 + 2 * I) capLeft,
    vieta_swap (2 + 2 * I) capRight]
  have h1 := angleβ_sub_angleα_cap (Or.inl rfl)
  have h2 := angleβ_sub_angleα_cap (Or.inr rfl)
  rw [arg_neg_I_mul_capLeft] at h1
  rw [arg_neg_I_mul_capRight] at h2
  have hpi := Real.pi_pos
  constructor
  · intro h
    have h3 : π * (2 * (μ : ℝ)) = π * 2 := by linarith
    have h4 : (μ : ℝ) = 1 := by linarith [mul_left_cancel₀ hpi.ne' h3]
    exact_mod_cast h4
  · rintro rfl
    push_cast
    linarith

/-- The disk of the cap and the point `2 + 2i` make a Whitney disk of the symmetric square from
`{capLeft, 2 + 2i}` to `{capRight, 2 + 2i}`. -/
theorem isWhitneyDisk_pairDisk_capDisk :
    IsWhitneyDisk (torus.model vieta capLines) (torus.model vieta betaCurves) (vieta ![capLeft, 2 + 2 * I])
      (vieta ![capRight, 2 + 2 * I]) (pairDisk capDisk (2 + 2 * I)) :=
  isWhitneyDisk_pairDisk isWhitneyDisk_capDisk (A' := {w : ℂ | w.im = 2})
    (B' := {w : ℂ | w.re = 2}) (by simp) (by simp)

/-- The same disk, with the two lines in the other order. -/
theorem isWhitneyDisk_pairDisk_capDisk_swap :
    IsWhitneyDisk (torus.model vieta capLinesSwap) (torus.model vieta betaCurves)
      (vieta ![2 + 2 * I, capLeft]) (vieta ![2 + 2 * I, capRight])
      (pairDisk capDisk (2 + 2 * I)) := by
  have h := isWhitneyDisk_pairDisk_capDisk
  rwa [← torus_vieta_swap {w : ℂ | w.im = 1 / 2} {w : ℂ | w.im = 2}, vieta_swap capLeft,
    vieta_swap capRight] at h

end VietaModel

end HeegaardFloer
