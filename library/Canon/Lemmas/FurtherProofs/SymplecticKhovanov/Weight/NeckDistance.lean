/-
Distances on a neck of the strip.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Neck
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleEstimates

/-!
# Distances on a neck

The half annuli about a point of the edge of the strip are long strips.  The distance of two points
of such a long strip is at most a constant times their distance in the disc that the whole strip
gives, measured so that automorphisms of the disc keep it; the constant does not depend on the
length.

## Main definitions

* `SeidelSmith.neckPoint b ρ z`: the points of the necks at the two edges.

## Main results

* `SymplecticKhovanov.dist_stripMap_mul`: this distance in the strip.
* `SymplecticKhovanov.exists_le_dist_neckMap`: the comparison on the necks at the two edges.
* `SymplecticKhovanov.exists_norm_neckPoint_le`: the bound for maps with one pole on a neck.
* `SymplecticKhovanov.IsPoleMap.norm_le_of_two_mul_le`: their bound farther away.
-/

open Set Metric HeegaardFloer SeidelSmith
open scoped Real ComplexConjugate

noncomputable section

/-- The half annuli about the point `0` or, for `b`, about the point `1` of the edges of the strip,
as strips. -/
def SeidelSmith.neckPoint (b : Bool) (ρ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  if b then (1, 0) - ρ • neckMap z else ρ • neckMap z

namespace SymplecticKhovanov

/-- The distance of two points of the strip in the disc. -/
theorem dist_stripMap_mul {w w₀ : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) (hw₀ : w₀.re ∈ Icc (0 : ℝ) 1) :
    dist (stripMap w) (stripMap w₀) *
        ‖Complex.exp (π * Complex.I * w) - conj (Complex.exp (π * Complex.I * w₀))‖ =
      ‖1 - conj (stripMap w₀) * stripMap w‖ *
        ‖Complex.exp (π * Complex.I * w) - Complex.exp (π * Complex.I * w₀)‖ := by
  have h1 := exp_pi_I_mul_add_I_ne_zero hw.1 hw.2
  have h2 := exp_pi_I_mul_add_I_ne_zero hw₀.1 hw₀.2
  set E := Complex.exp (π * Complex.I * w)
  set F := Complex.exp (π * Complex.I * w₀)
  have hc : conj (F + Complex.I) = conj F - Complex.I := by simp [sub_eq_add_neg]
  have h3 : conj F - Complex.I ≠ 0 := hc ▸ (map_ne_zero _).2 h2
  have h4 : stripMap w - stripMap w₀ = 2 * (E - F) / ((E + Complex.I) * (F + Complex.I)) := by
    change -Complex.I * (E - Complex.I) / (E + Complex.I) -
      -Complex.I * (F - Complex.I) / (F + Complex.I) = _
    field_simp
    linear_combination (-2 * E + 2 * F) * Complex.I_mul_I
  have h5 : 1 - conj (stripMap w₀) * stripMap w =
      2 * Complex.I * (conj F - E) / ((conj F - Complex.I) * (E + Complex.I)) := by
    change 1 - conj (-Complex.I * (F - Complex.I) / (F + Complex.I)) *
      (-Complex.I * (E - Complex.I) / (E + Complex.I)) = _
    rw [map_div₀, hc]
    simp only [map_mul, map_neg, Complex.conj_I, map_sub]
    field_simp
    linear_combination ((conj F + Complex.I) * (E - Complex.I)) * Complex.I_mul_I
  rw [dist_eq_norm, h4, h5]
  simp only [norm_div, norm_mul, Complex.norm_I, ← hc, Complex.norm_conj, norm_sub_rev (conj F) E]
  ring

/-- The difference of two exponentials as a sine. -/
theorem norm_exp_sub_exp (w w₀ : ℂ) :
    ‖Complex.exp (π * Complex.I * w) - Complex.exp (π * Complex.I * w₀)‖ =
      2 * Real.exp (-(π * (w.im + w₀.im) / 2)) * ‖Complex.sin (π * (w - w₀) / 2)‖ := by
  have h1 : Complex.exp (π * Complex.I * w) - Complex.exp (π * Complex.I * w₀) =
      Complex.exp (π * Complex.I * (w + w₀) / 2) *
        (2 * Complex.sin (π * (w - w₀) / 2) * Complex.I) := by
    rw [Complex.two_sin, mul_assoc (_ - _), Complex.I_mul_I, mul_neg_one, neg_sub, mul_sub,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> ring
  have h2 : (π * Complex.I * (w + w₀) / 2).re = -(π * (w.im + w₀.im) / 2) := by
    simp
    ring
  rw [h1, norm_mul, norm_mul, norm_mul, Complex.norm_exp, h2, Complex.norm_I, Complex.norm_two]
  ring

/-- The distance of two points of the strip in the disc, by the sine. -/
theorem dist_stripMap_mul_norm_sin {w w₀ : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1)
    (hw₀ : w₀.re ∈ Icc (0 : ℝ) 1) :
    dist (stripMap w) (stripMap w₀) * ‖Complex.sin (π * (w + conj w₀) / 2)‖ =
      ‖1 - conj (stripMap w₀) * stripMap w‖ * ‖Complex.sin (π * (w - w₀) / 2)‖ := by
  have h1 := dist_stripMap_mul hw hw₀
  have h2 : conj (Complex.exp (π * Complex.I * w₀)) =
      Complex.exp (π * Complex.I * -conj w₀) := by
    rw [← Complex.exp_conj]
    simp
  rw [h2, norm_exp_sub_exp, norm_exp_sub_exp, sub_neg_eq_add, Complex.neg_im, Complex.conj_im,
    neg_neg] at h1
  refine mul_left_cancel₀ (a := 2 * Real.exp (-(π * (w.im + w₀.im) / 2))) (by positivity) ?_
  linear_combination h1

/-- The modulus of the sine. -/
theorem norm_sin_sq (u : ℂ) : ‖Complex.sin (π * u / 2)‖ ^ 2 =
    Real.sin (π / 2 * u.re) ^ 2 + Real.sinh (π / 2 * u.im) ^ 2 := by
  set x := π / 2 * u.re
  set y := π / 2 * u.im
  have h1 : (π * u / 2 : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I := by
    refine Complex.ext ?_ ?_ <;> simp [x, y] <;> ring
  rw [← Complex.normSq_eq_norm_sq, h1, Complex.sin_add_mul_I, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.normSq_add_mul_I]
  linear_combination Real.sin x ^ 2 * Real.cosh_sq y + Real.sinh y ^ 2 * Real.sin_sq_add_cos_sq x

theorem sq_le_sin_sq {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 ≤ Real.sin (π / 2 * x) ^ 2 := by
  have h1 : |π / 2 * x| = π / 2 * |x| := by rw [abs_mul, abs_of_pos (by positivity : 0 < π / 2)]
  have h2 := Real.mul_abs_le_abs_sin (x := π / 2 * x) (by
    rw [h1]
    exact mul_le_of_le_one_right (by positivity) hx)
  rw [h1, ← mul_assoc, div_mul_div_cancel₀ Real.pi_ne_zero, div_self two_ne_zero, one_mul] at h2
  exact sq_le_sq.2 h2

theorem sq_le_sinh_sq (y : ℝ) : y ^ 2 ≤ Real.sinh (π / 2 * y) ^ 2 := by
  refine sq_le_sq.2 ?_
  rw [Real.abs_sinh]
  refine le_trans ?_ (Real.self_le_sinh_iff.2 (abs_nonneg _))
  rw [abs_mul, abs_of_pos (by positivity : 0 < π / 2)]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])

/-- A lower bound for the sine. -/
theorem norm_le_norm_sin {u : ℂ} (hu : |u.re| ≤ 1) : ‖u‖ ≤ ‖Complex.sin (π * u / 2)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sin_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
  exact add_le_add (sq_le_sin_sq hu) (sq_le_sinh_sq _)

/-- The sines of two numbers with the same imaginary part. -/
theorem norm_sin_le_mul_norm_sin {u v : ℂ} (hu : |u.re| ≤ 1) (h : v.im = u.im)
    (huv : ‖v‖ ≤ 3 * ‖u‖) : ‖Complex.sin (π * v / 2)‖ ≤ 5 * ‖Complex.sin (π * u / 2)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have h1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 huv
  rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply, h] at h1
  have h2 : Real.sin (π / 2 * v.re) ^ 2 ≤ 5 / 2 * v.re ^ 2 := by
    refine (sq_le_sq.2 Real.abs_sin_le_abs).trans ?_
    rw [mul_pow]
    gcongr
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  rw [mul_pow, norm_sin_sq, norm_sin_sq, h]
  nlinarith [sq_le_sin_sq hu, sq_le_sinh_sq u.im]

/-- An upper bound for the sine. -/
theorem exists_norm_sin_le :
    ∃ L > 0, ∀ v : ℂ, ‖v‖ ≤ 2 → ‖Complex.sin (π * v / 2)‖ ≤ L * ‖v‖ := by
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) π).exists_bound_of_continuousOn
    Complex.continuous_cos.continuousOn
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (mem_closedBall_self Real.pi_pos.le))
  refine ⟨L * (π / 2) + 1, by positivity, fun v hv => ?_⟩
  have h1 : ‖(π * v / 2 : ℂ)‖ = π / 2 * ‖v‖ := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_two]
    ring
  have h2 := (convex_closedBall (0 : ℂ) π).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Complex.hasDerivAt_sin z).hasDerivWithinAt) hL (mem_closedBall_self Real.pi_pos.le)
    (mem_closedBall_zero_iff.2 (h1.trans_le (by nlinarith [Real.pi_pos])) : (π * v / 2 : ℂ) ∈ _)
  rw [Complex.sin_zero, sub_zero, sub_zero, h1] at h2
  exact h2.trans (by nlinarith [norm_nonneg v])

/-- The points of a neck, seen from one of them. -/
theorem eq_mul_exp_of_neckMap {β : ℂ} {r : ℝ} {w : ℝ × ℝ}
    (h : Complex.equivRealProdCLM β = r • neckMap w) (s : ℝ) :
    β = -Complex.I * (r * Real.exp (-(π * s)) : ℝ) *
      Complex.exp (π * Complex.I * (⟨w.1, w.2 - s⟩ : ℂ)) := by
  have h1 : r * Real.exp (-(π * s)) * Real.exp (-(π * (w.2 - s))) = r * Real.exp (-(π * w.2)) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have h2 : β.re = r * (Real.exp (-(π * w.2)) * Real.sin (π * w.1)) := congrArg Prod.fst h
  have h3 : β.im = r * -(Real.exp (-(π * w.2)) * Real.cos (π * w.1)) := congrArg Prod.snd h
  have hre (k : ℝ) (E : ℂ) : (-Complex.I * k * E).re = k * E.im := by simp
  have him (k : ℝ) (E : ℂ) : (-Complex.I * k * E).im = -(k * E.re) := by simp
  refine Complex.ext ?_ ?_
  · rw [h2, hre, im_exp_pi_I_mul, ← mul_assoc, ← mul_assoc, h1]
  · rw [h3, him, re_exp_pi_I_mul, mul_neg, ← mul_assoc, ← mul_assoc, h1]

/-- The modulus of the points of a neck. -/
theorem norm_eq_of_neckMap {β : ℂ} {r : ℝ} (hr : 0 ≤ r) {w : ℝ × ℝ}
    (h : Complex.equivRealProdCLM β = r • neckMap w) : ‖β‖ = r * Real.exp (-(π * w.2)) := by
  have h1 := congrArg norm (eq_mul_exp_of_neckMap h w.2)
  rwa [sub_self, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Complex.norm_exp, show
      (π * Complex.I * (⟨w.1, 0⟩ : ℂ)).re = 0 by simp, Real.exp_zero, mul_one] at h1

/-- **Distances on a neck.**  On the half annuli of radius at most one about the point `0` of the
edge of the strip, and about the point `1` of the other edge, the distance to a point is at most a
constant times the distance in the disc. -/
theorem exists_le_dist_neckMap {Q : Set ℝ} (hQ : IsCompact Q) (hQs : Q ⊆ Ioo 0 1) :
    ∃ c > 0, ∀ a ∈ Q, ∀ (r s : ℝ) (z : ℝ × ℝ), 0 < r → r * Real.exp (-(π * s)) < 1 →
      z.1 ∈ Icc (0 : ℝ) 1 → r * Real.exp (-(π * z.2)) ≤ 1 → ∀ β₀ β : ℂ,
      Complex.equivRealProdCLM β₀ = r • neckMap (a, s) →
      Complex.equivRealProdCLM β = r • neckMap z →
        c * min 1 (dist z (a, s)) * ‖1 - conj (stripMap β₀) * stripMap β‖ ≤
          dist (stripMap β) (stripMap β₀) ∧
        c * min 1 (dist z (a, s)) * ‖1 - conj (stripMap (1 - β₀)) * stripMap (1 - β)‖ ≤
          dist (stripMap (1 - β)) (stripMap (1 - β₀)) := by
  obtain ⟨L, hL, hsin⟩ := exists_norm_sin_le
  obtain ⟨c, hc, hdist⟩ := exists_le_dist_stripMap (hQ.image Complex.continuous_ofReal) (by
    rintro _ ⟨a, ha, rfl⟩
    exact hQs ha)
  refine ⟨c / (2 * L), by positivity, fun a ha r s z hr hs hz1 hz β₀ β hβ₀ hβ => ?_⟩
  have ha' := hQs ha
  have h₀ := eq_mul_exp_of_neckMap hβ₀ s
  have h := eq_mul_exp_of_neckMap hβ s
  set k := r * Real.exp (-(π * s))
  have hk0 : 0 < k := by positivity
  set ζ : ℂ := ⟨z.1, z.2 - s⟩
  rw [sub_self, show (⟨a, 0⟩ : ℂ) = a from rfl] at h₀
  have hn₀ : ‖β₀‖ ≤ 1 := (norm_eq_of_neckMap hr.le hβ₀).trans_le hs.le
  have hn : ‖β‖ ≤ 1 := (norm_eq_of_neckMap hr.le hβ).trans_le hz
  have hsin0 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ Real.sin (π * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
      (mul_le_of_le_one_right Real.pi_pos.le ht.2)
  have hre₀ : 0 < β₀.re := by
    rw [show β₀.re = r * (Real.exp (-(π * s)) * Real.sin (π * a)) from congrArg Prod.fst hβ₀]
    exact mul_pos hr (mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos ha'.1) (mul_lt_of_lt_one_right Real.pi_pos ha'.2)))
  have hre : 0 ≤ β.re := by
    rw [show β.re = r * (Real.exp (-(π * z.2)) * Real.sin (π * z.1)) from congrArg Prod.fst hβ]
    exact mul_nonneg hr.le (mul_nonneg (Real.exp_pos _).le (hsin0 hz1))
  -- the distance in the half plane
  set m := min 1 (dist z (a, s))
  have hm0 : 0 ≤ m := le_min zero_le_one dist_nonneg
  have hhalf : c * m * ‖β + conj β₀‖ ≤ 2 * ‖β - β₀‖ := by
    set E := Complex.exp (π * Complex.I * ζ)
    set F := Complex.exp (π * Complex.I * a)
    have h1 : dist z (a, s) ≤ dist ζ a := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, dist_eq_norm]
      exact max_le (by simpa [ζ] using Complex.abs_re_le_norm (ζ - a))
        (by simpa [ζ] using Complex.abs_im_le_norm (ζ - a))
    have h2 : c * m ≤ dist (stripMap ζ) (stripMap a) :=
      (mul_le_mul_of_nonneg_left (min_le_min_left _ h1) hc.le).trans (hdist a ⟨a, ha, rfl⟩ ζ hz1)
    have h3 : ‖1 - conj (stripMap a) * stripMap ζ‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, RCLike.norm_conj]
      linarith [mul_le_one₀ (norm_stripMap_le (w := a) ha'.1.le ha'.2.le) (norm_nonneg _)
        (norm_stripMap_le (w := ζ) hz1.1 hz1.2)]
    have h4 : ‖β - β₀‖ = k * ‖E - F‖ := by
      rw [h, h₀, ← mul_sub, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hk0.le]
    have h5 : ‖β + conj β₀‖ = k * ‖E - conj F‖ := by
      have h6 : β + conj β₀ = -Complex.I * k * (E - conj F) := by
        rw [h, h₀]
        simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
        ring
      rw [h6, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hk0.le]
    have h6 := dist_stripMap_mul (w := ζ) (w₀ := a) hz1 (Ioo_subset_Icc_self ha')
    have h7 : c * m * ‖E - conj F‖ ≤ 2 * ‖E - F‖ :=
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans
        (h6.trans_le (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))
    rw [h4, h5]
    linarith [mul_le_mul_of_nonneg_left h7 hk0.le]
  have key : ∀ N D : ℝ, 0 ≤ N → 0 ≤ D → D * ‖Complex.sin (π * (β + conj β₀) / 2)‖ =
      N * ‖Complex.sin (π * (β - β₀) / 2)‖ → c / (2 * L) * m * N ≤ D := fun N D hN hD h => by
    have h1 : 0 < ‖β + conj β₀‖ := by
      refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
      rw [Complex.add_re, Complex.conj_re]
      exact add_pos_of_nonneg_of_pos hre hre₀
    have h2 : ‖β - β₀‖ ≤ ‖Complex.sin (π * (β - β₀) / 2)‖ := norm_le_norm_sin (by
      rw [Complex.sub_re, abs_le]
      constructor <;> linarith [Complex.re_le_norm β, Complex.re_le_norm β₀])
    have h3 := hsin (β + conj β₀) ((norm_add_le _ _).trans (by
      rw [RCLike.norm_conj]
      linarith))
    have h4 : c * m * N ≤ 2 * L * D := by
      refine le_of_mul_le_mul_right ?_ h1
      calc c * m * N * ‖β + conj β₀‖ = N * (c * m * ‖β + conj β₀‖) := by ring
        _ ≤ N * (2 * ‖Complex.sin (π * (β - β₀) / 2)‖) :=
          mul_le_mul_of_nonneg_left (hhalf.trans (by linarith)) hN
        _ = 2 * (D * ‖Complex.sin (π * (β + conj β₀) / 2)‖) := by rw [h]; ring
        _ ≤ 2 * (D * (L * ‖β + conj β₀‖)) := by gcongr
        _ = _ := by ring
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
    exact h4
  constructor
  · exact key _ _ (norm_nonneg _) dist_nonneg (dist_stripMap_mul_norm_sin
      ⟨hre, (Complex.re_le_norm β).trans hn⟩ ⟨hre₀.le, (Complex.re_le_norm β₀).trans hn₀⟩)
  · have h1 := dist_stripMap_mul_norm_sin (w := 1 - β) (w₀ := 1 - β₀)
      ⟨by simpa using (Complex.re_le_norm β).trans hn, by simpa using hre⟩
      ⟨by simpa using (Complex.re_le_norm β₀).trans hn₀, by simpa using hre₀.le⟩
    refine key _ _ (norm_nonneg _) dist_nonneg ?_
    rw [show (π * (1 - β + conj (1 - β₀)) / 2 : ℂ) = π - π * (β + conj β₀) / 2 by
        rw [map_sub, map_one]; ring, Complex.sin_pi_sub,
      show (π * (1 - β - (1 - β₀)) / 2 : ℂ) = -(π * (β - β₀) / 2) by ring, Complex.sin_neg,
      norm_neg] at h1
    exact h1

/-- **Maps with one pole on a neck.**  The norm is at most a constant times the bound on the
boundary, divided by the distance from the pole; the constant does not depend on the neck. -/
theorem exists_norm_neckPoint_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {Q : Set ℝ}
    (hQ : IsCompact Q) (hQs : Q ⊆ Ioo 0 1) :
    ∃ c > 0, ∀ {R : ℝ} {a : ℂ} {g : ℂ → F}, IsPoleMap R a g → ∀ {b ρ q}, 0 < ρ → q.1 ∈ Q →
      ρ * Real.exp (-(π * q.2)) < 1 → Complex.equivRealProdCLM a = neckPoint b ρ q →
      ∀ {z w}, z.1 ∈ Icc (0 : ℝ) 1 → ρ * Real.exp (-(π * z.2)) ≤ 1 →
        Complex.equivRealProdCLM w = neckPoint b ρ z →
          min 1 (dist z q) * ‖g (stripMap w)‖ ≤ c * R := by
  obtain ⟨c, hc, h⟩ := exists_le_dist_neckMap hQ hQs
  refine ⟨c⁻¹, by positivity, fun {R a g} hg {b ρ q} hρ hq hq1 ha {z w} hz hz1 hw => ?_⟩
  have h1 : w.re ∈ Icc (0 : ℝ) 1 ∧ c * min 1 (dist z q) * ‖1 - conj (stripMap a) * stripMap w‖ ≤
      dist (stripMap w) (stripMap a) := by
    have h2 {β : ℂ} (hβ : Complex.equivRealProdCLM β = ρ • neckMap z) : β.re ∈ Icc (0 : ℝ) 1 :=
      ⟨(congrArg Prod.fst hβ).ge.trans' (mul_nonneg hρ.le (mul_nonneg (Real.exp_pos _).le
        (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hz.1)
          (mul_le_of_le_one_right Real.pi_pos.le hz.2)))),
        (Complex.re_le_norm β).trans ((norm_eq_of_neckMap hρ.le hβ).trans_le hz1)⟩
    have h3 {β : ℂ} {p : ℝ × ℝ} (h : Complex.equivRealProdCLM β = (1, 0) - p) :
        Complex.equivRealProdCLM (1 - β) = p := by
      rw [map_sub, h, show Complex.equivRealProdCLM 1 = (1, 0) from rfl, sub_sub_cancel]
    cases b
    · exact ⟨h2 hw, (h q.1 hq ρ q.2 z hρ hq1 hz hz1 a w ha hw).1⟩
    · have h4 := h2 (h3 hw)
      have h5 := (h q.1 hq ρ q.2 z hρ hq1 hz hz1 _ _ (h3 ha) (h3 hw)).2
      rw [sub_sub_cancel, sub_sub_cancel] at h5
      rw [Complex.sub_re, Complex.one_re] at h4
      exact ⟨⟨by linarith [h4.2], by linarith [h4.1]⟩, h5⟩
  obtain ⟨hre, h1⟩ := h1
  have hR : 0 ≤ R := (norm_nonneg _).trans (hg.norm_le 1 norm_one)
  have h2 := (sub_pos.2 (norm_stripMap_lt hg.re_mem.1 hg.re_mem.2)).trans_le
    (one_sub_norm_le (a := stripMap a) (norm_stripMap_le hre.1 hre.2))
  rw [inv_mul_eq_div, le_div_iff₀' hc]
  rcases eq_or_ne w a with rfl | hwa
  · rw [dist_self] at h1
    have h3 := le_of_mul_le_mul_right (h1.trans_eq (zero_mul _).symm) h2
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h3 (neg_nonpos.2 (norm_nonneg (g (stripMap w))))]
  · refine le_of_mul_le_mul_right ?_ h2
    calc _ = c * min 1 (dist z q) * ‖1 - conj (stripMap a) * stripMap w‖ * ‖g (stripMap w)‖ := by
          ring
      _ ≤ dist (stripMap w) (stripMap a) * ‖g (stripMap w)‖ := by gcongr
      _ ≤ _ := dist_eq_norm (stripMap w) _ ▸ hg.norm_stripMap_sub_mul_le hre hwa

/-- **Maps with one pole near a point of the edges** are bounded farther away from this point. -/
theorem IsPoleMap.norm_le_of_two_mul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {R : ℝ}
    {a : ℂ} {g : ℂ → F} (h : IsPoleMap R a g) {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1)
    (hwa : 2 * ‖a‖ ≤ ‖w‖ ∨ 2 * ‖1 - a‖ ≤ ‖1 - w‖) : ‖g (stripMap w)‖ ≤ 5 * R := by
  have ha := h.re_mem
  have hR : 0 ≤ R := (norm_nonneg _).trans (h.norm_le 1 norm_one)
  have hne : w ≠ a := by
    rintro rfl
    rcases hwa with h | h
    · linarith [Complex.re_le_norm w, ha.1]
    · linarith [Complex.re_le_norm (1 - w), ha.2, Complex.sub_re 1 w, Complex.one_re]
  have hre : |(w - a).re| ≤ 1 := by
    rw [Complex.sub_re, abs_le]
    constructor <;> linarith [hw.1, hw.2, ha.1, ha.2]
  have key {w a : ℂ} (h : 2 * ‖a‖ ≤ ‖w‖) : ‖w + conj a‖ ≤ 3 * ‖w - a‖ := by
    have h1 := norm_add_le w (conj a)
    rw [RCLike.norm_conj] at h1
    linarith [norm_sub_norm_le w a]
  have h1 : ‖Complex.sin (π * (w + conj a) / 2)‖ ≤ 5 * ‖Complex.sin (π * (w - a) / 2)‖ := by
    rcases hwa with h | h
    · exact norm_sin_le_mul_norm_sin hre (by simp [sub_eq_add_neg]) (key h)
    · have h2 := norm_sin_le_mul_norm_sin (u := 1 - w - (1 - a)) (v := 1 - w + conj (1 - a))
        (by rwa [sub_sub_sub_cancel_left, ← neg_sub, Complex.neg_re, abs_neg])
        (by simp [sub_eq_add_neg]) (key h)
      rwa [show (π * (1 - w + conj (1 - a)) / 2 : ℂ) = π - π * (w + conj a) / 2 by
        rw [map_sub, map_one]; ring, Complex.sin_pi_sub,
        show (π * (1 - w - (1 - a)) / 2 : ℂ) = -(π * (w - a) / 2) by ring, Complex.sin_neg,
        norm_neg] at h2
  have h2 := dist_stripMap_mul_norm_sin hw (Ioo_subset_Icc_self ha)
  have h3 : 0 < ‖Complex.sin (π * (w - a) / 2)‖ :=
    (norm_pos_iff.2 (sub_ne_zero.2 hne)).trans_le (norm_le_norm_sin hre)
  have h4 := (sub_pos.2 (norm_stripMap_lt ha.1 ha.2)).trans_le
    (one_sub_norm_le (a := stripMap a) (norm_stripMap_le hw.1 hw.2))
  have h5 : ‖1 - conj (stripMap a) * stripMap w‖ ≤ 5 * dist (stripMap w) (stripMap a) := by
    refine le_of_mul_le_mul_right ?_ h3
    rw [← h2, mul_comm (5 : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 dist_nonneg
  have h6 := h.norm_stripMap_sub_mul_le hw hne
  rw [← dist_eq_norm] at h6
  refine le_of_mul_le_mul_left (h6.trans ((mul_le_mul_of_nonneg_left h5 hR).trans_eq ?_))
    (by linarith : 0 < dist (stripMap w) (stripMap a))
  ring

end SymplecticKhovanov
