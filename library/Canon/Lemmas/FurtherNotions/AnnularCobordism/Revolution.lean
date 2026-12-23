/-
Moving surfaces of revolution.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.ZeroSetFamily
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Moving surfaces of revolution

Let `f` and `g` be smooth functions on the line that have the same signs everywhere, are negative
outside an interval, and have at their common zeros derivatives that are not zero and have the same
sign.  Then the closed surfaces of revolution `‖z‖ ^ 2 = f t` and `‖z‖ ^ 2 = g t` are isotopic.

## Main results

* `FurtherNotions.AnnularCobordism.exists_isSupportedFamily_revolution`: the isotopy.
-/

open Set Function Manifold
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

/-- **Closed surfaces of revolution whose squared radii have the same signs are isotopic.** -/
theorem exists_isSupportedFamily_revolution {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {a b R : ℝ} {O : Set (ℂ × ℝ)} (hO : IsOpen O)
    (hRO : Metric.closedBall 0 R ×ˢ Icc a b ⊆ O) (hR : 0 ≤ R)
    (hlt : ∀ t ∈ Icc a b, f t ≤ R ^ 2 ∧ g t ≤ R ^ 2)
    (hneg : ∀ t ∉ Icc a b, f t < 0 ∧ g t < 0)
    (hsign : ∀ t, 0 < f t ∧ 0 < g t ∨ f t < 0 ∧ g t < 0 ∨
      f t = 0 ∧ g t = 0 ∧ 0 < deriv f t * deriv g t) :
    ∃ Θ : ℝ → ℂ × ℝ → ℂ × ℝ, IsSupportedFamily O Θ ∧
      Θ 1 '' {q | ‖q.1‖ ^ 2 = f q.2} = {q | ‖q.1‖ ^ 2 = g q.2} := by
  have hdf : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hdg : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have hZ : IsCompact (Icc a b ∩ {t | f t = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hf.continuous continuous_const)
  have hU : IsOpen {t | 0 < deriv f t * deriv g t} :=
    isOpen_lt continuous_const (hdf.continuous.mul hdg.continuous)
  have hZU : Icc a b ∩ {t | f t = 0} ⊆ {t | 0 < deriv f t * deriv g t} := fun t ht => by
    have h0 : f t = 0 := ht.2
    rcases hsign t with h | h | h
    exacts [absurd h0 h.1.ne', absurd h0 h.1.ne, h.2.2]
  obtain ⟨χ, hχ, hχr, hχ1, L, -, hLU, hχ0⟩ := exists_contDiff_eq_one_near hZ hU hZU
  -- the convex combinations of the squared radii
  let F : ℝ → ℝ → ℝ := fun s t => (1 - s) * f t + s * g t
  let G : ℝ → ℂ × ℝ → ℝ := fun s q => ‖q.1‖ ^ 2 - F s q.2
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => G p.1 p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
    exact ((contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_snd)).sub
      (((contDiff_const.sub contDiff_fst).mul (hf.comp h1)).add (contDiff_fst.mul (hg.comp h1)))
  have hGd : ∀ s q v, fderiv ℝ (G s) q v =
      2 * inner ℝ q.1 v.1 - v.2 * ((1 - s) * deriv f q.2 + s * deriv g q.2) := fun s q v => by
    have h1 : HasDerivAt (F s) ((1 - s) * deriv f q.2 + s * deriv g q.2) q.2 :=
      ((hf.differentiable (by simp) _).hasDerivAt.const_mul _).add
        ((hg.differentiable (by simp) _).hasDerivAt.const_mul _)
    have h2 : HasFDerivAt (G s) _ q :=
      (hasFDerivAt_fst (p := q)).norm_sq.sub (h1.hasFDerivAt.comp q hasFDerivAt_snd)
    rw [h2.fderiv]
    simp
    ring
  let v : ℂ × ℝ → ℂ × ℝ := fun q => (q.1, -(χ q.2 * deriv f q.2))
  have hv : ContDiff ℝ ∞ v :=
    contDiff_fst.prodMk (((hχ.comp contDiff_snd).mul (hdf.comp contDiff_snd)).neg)
  have hfix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q, G s q = 0 →
      q ∈ Metric.closedBall (0 : ℂ) R ×ˢ Icc a b ∨ ∀ r, G r q = 0 := fun s hs q hq => by
    have hq : ‖q.1‖ ^ 2 = (1 - s) * f q.2 + s * g q.2 := sub_eq_zero.1 hq
    have hs' : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    by_cases ht : q.2 ∈ Icc a b
    · refine Or.inl ⟨mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' ?_ hR).2, ht⟩
      obtain ⟨h1, h2⟩ := hlt _ ht
      nlinarith [mul_le_mul_of_nonneg_left h1 hs', mul_le_mul_of_nonneg_left h2 hs.1]
    · obtain ⟨h1, h2⟩ := hneg _ ht
      have h3 := sq_nonneg ‖q.1‖
      rcases hs.1.eq_or_lt with rfl | h
      · linarith
      · nlinarith [mul_pos h (neg_pos.2 h2), mul_nonneg hs' (neg_pos.2 h1).le]
  have htr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ Metric.closedBall (0 : ℂ) R ×ˢ Icc a b, G s q = 0 →
      fderiv ℝ (G s) q (v q) ≠ 0 := fun s hs q hq h0 => by
    have hs' : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    have hpos : 0 < deriv f q.2 * deriv g q.2 →
        0 < deriv f q.2 * ((1 - s) * deriv f q.2 + s * deriv g q.2) := fun h => by
      have h1 : 0 < deriv f q.2 ^ 2 := by
        have : deriv f q.2 ≠ 0 := fun h2 => by simp [h2] at h
        positivity
      rcases hs.1.eq_or_lt with rfl | h2
      · linarith
      · nlinarith [mul_pos h2 h, mul_nonneg hs' h1.le]
    have hχp : 0 ≤ χ q.2 * (deriv f q.2 * ((1 - s) * deriv f q.2 + s * deriv g q.2)) := by
      by_cases hL : q.2 ∈ L
      · exact mul_nonneg (hχr _).1 (hpos (hLU hL)).le
      · rw [hχ0 _ hL, zero_mul]
    rw [hGd, real_inner_self_eq_norm_sq]
    refine ne_of_gt ?_
    rcases (norm_nonneg q.1).eq_or_lt with hz | hz
    · have h1 : (1 - s) * f q.2 + s * g q.2 = 0 := by
        have : ‖q.1‖ ^ 2 - ((1 - s) * f q.2 + s * g q.2) = 0 := h0
        rw [← hz] at this
        linarith
      have h2 : f q.2 = 0 ∧ 0 < deriv f q.2 * deriv g q.2 := by
        rcases hsign q.2 with h | h | h
        · exfalso
          rcases hs.1.eq_or_lt with rfl | h3
          · linarith
          · nlinarith [mul_pos h3 h.2, mul_nonneg hs' h.1.le]
        · exfalso
          rcases hs.1.eq_or_lt with rfl | h3
          · linarith
          · nlinarith [mul_pos h3 (neg_pos.2 h.2), mul_nonneg hs' (neg_pos.2 h.1).le]
        · exact ⟨h.1, h.2.2⟩
      have h3 : χ q.2 = 1 := hχ1.self_of_nhdsSet _ ⟨hq.2, h2.1⟩
      simp only [v, h3, ← hz]
      linarith [hpos h2.2]
    · have : 0 < ‖q.1‖ ^ 2 := by positivity
      simp only [v]
      linarith
  obtain ⟨Θ, hΘ, hΘG⟩ := exists_isSupportedFamily_zeroSet hG hO
    ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_Icc (a := a) (b := b))) hRO hfix hv htr
  refine ⟨Θ, hΘ, ?_⟩
  ext p
  obtain ⟨q, rfl⟩ := (hΘ.bijective 1).2 p
  rw [(hΘ.bijective 1).1.mem_set_image]
  have h1 := hΘG 1 ⟨zero_le_one, le_rfl⟩ q
  simp only [G, F, sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero, sub_eq_zero] at h1
  exact h1.symm

end FurtherNotions.AnnularCobordism
