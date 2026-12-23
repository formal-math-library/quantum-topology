/-
Sizes of a loop round the cap of the innermost positive strand.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Opposite.CapCurves
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Opposite.Loop
import Canon.Lemmas.Lasagna.CableBraid.Reduction.ComponentLoops

/-!
# Fitting the loop to the cap

For the innermost strand `P` directed like the component the cap lies in the upper half disc, at
real parts at most `1/2`, and touches the axis only at the place of `P` and of the new strand
directed against the component, where the parabola of the loop is negative.  So a small multiple
of the parabola runs below the cap, and above the other old strands between the two.

## Main definitions and results

* `FurtherProofs.LasagnaBraid.Opposite.innerPos`, `…innerNeg`: the innermost strands.
* `FurtherProofs.LasagnaBraid.Opposite.LoopFit`: what is asked of the sizes.
* `FurtherProofs.LasagnaBraid.Opposite.exists_loopFit`: there are such sizes.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter
open Lasagna Lasagna.Cup

noncomputable section

namespace FurtherProofs.LasagnaBraid.Opposite

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)} {l : Fin m}

/-- The innermost strand directed like the component. -/
abbrev innerPos (hp : 0 < k.1 l) : Strand k := ⟨l, Sum.inl ⟨0, hp⟩⟩

/-- The innermost strand directed against the component. -/
abbrev innerNeg (hn : 0 < k.2 l) : Strand k := ⟨l, Sum.inr ⟨0, hn⟩⟩

/-- The place of the innermost strand along the component. -/
theorem point_innerPos (hp : 0 < k.1 l) : (innerPos hp).point = ((1 / 2 : ℝ) : ℂ) := by
  simp [Strand.point, copyRadius]

/-- The place of the innermost strand against the component. -/
theorem point_innerNeg (hn : 0 < k.2 l) : (innerNeg hn).point = ((-(1 / 2) : ℝ) : ℂ) := by
  simp [Strand.point, copyRadius]

/-- The two innermost strands differ. -/
theorem innerNeg_ne_innerPos (hp : 0 < k.1 l) (hn : 0 < k.2 l) :
    innerNeg hn ≠ innerPos hp := by simp

/-- What is asked of the left end `X`, the root `ν` of the parabola, its multiple `δ₀` and the
length `δ` of the tails. -/
structure LoopFit (hp : 0 < k.1 l) (β X ν δ₀ δ : ℝ) : Prop where
  /-- The left end is in the disc. -/
  left_mem : X ∈ Ioo (-1 : ℝ) (-copyRadius (k.2 l))
  /-- The root is between the new strand and the others. -/
  root_mem : ν ∈ Ioo (-copyRadius (k.2 l)) (-(1 / 2))
  /-- The other old strands are beyond the root or beyond the right end. -/
  others : ∀ c : Strand k, c.1 = l → c ≠ innerPos hp →
    11 / 20 < c.point.re ∨ c.point.re ∈ Ioc ν (-(1 / 2))
  /-- The multiple is small. -/
  scale_mem : δ₀ ∈ Ioc (0 : ℝ) ((1 - X ^ 2) / 8)
  /-- The multiple is at most `1/2`. -/
  scale_le : δ₀ ≤ 1 / 2
  /-- The tails are short. -/
  tail_mem : δ ∈ Ioc (0 : ℝ) (β / 4)
  /-- The cap and its foot lie above the parabola, between the ends. -/
  cap : ∀ t ∈ Icc (-(5 * Real.pi / 2)) (2 * δ),
    (strandPlace (innerPos hp) t).re ∈ Ioo X (11 / 20) ∧
      δ₀ * bottomArc ν (strandPlace (innerPos hp) t).re < (strandPlace (innerPos hp) t).im ∧
      (0 ≤ t → (strandPlace (innerPos hp) t).im ≤ 0)
  /-- The return starts beyond the right end. -/
  return_re : ∀ t ∈ Icc (Real.pi - 1 / 8) (Real.pi + 1 / 8),
    11 / 20 < (strandPlace (innerPos hp) t).re

/-- Near its start the return is to the right of `11/20`. -/
theorem lt_re_return (hp : 0 < k.1 l) {t : ℝ} (ht : t ∈ Icc (Real.pi - 1 / 8) (Real.pi + 1 / 8)) :
    11 / 20 < (strandPlace (innerPos hp) t).re := by
  have hπ := Real.pi_gt_three
  rw [strandPlace_of_mem _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  have h₀ := startRadius_mem (innerPos hp)
  have h₁ := endRadius_mem (innerPos hp)
  have hd : (innerPos hp).direction = 1 := rfl
  have hc₁ : 2 / 3 ≤ endRadius (innerPos hp) := by
    have e : endRadius (innerPos hp) = copyRadius (k.1 l) := rfl
    have h1 : (1 : ℝ) ≤ (k.1 l : ℝ) := by exact_mod_cast hp
    rw [e, copyRadius, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  obtain ⟨hμ, hμ'⟩ := margin_mem h₀ h₁
  have hs : |Real.sin t| ≤ 1 / 8 := by
    rw [← abs_neg, ← Real.sin_sub_pi]
    exact Real.abs_sin_le_abs.trans (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hc : Real.cos t ≤ -(127 / 128) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := t - Real.pi)
    rw [Real.cos_sub_pi] at h
    nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 ht.1)]
  have hc' := Real.neg_one_le_cos t
  rw [strandPoint, hd]
  show 11 / 20 < -1 * (modulus _ _ t * Real.cos t)
  have hm : 16 / 25 ≤ modulus (startRadius (innerPos hp)) (endRadius (innerPos hp)) t := by
    unfold modulus
    nlinarith [abs_le.1 hs, h₀.1, h₀.2, h₁.2]
  nlinarith

/-- Over the cap the strand is in the upper half plane, left of `1/2`. -/
theorem strandPlace_cap (hp : 0 < k.1 l) {t : ℝ} (ht : t ≤ 0) (ht' : -(5 * Real.pi / 2) ≤ t) :
    (strandPlace (innerPos hp) t).re ≤ 1 / 2 ∧ 0 ≤ (strandPlace (innerPos hp) t).im ∧
      ((strandPlace (innerPos hp) t).im = 0 →
        (strandPlace (innerPos hp) t).re = 1 / 2 ∨
          (strandPlace (innerPos hp) t).re = -copyRadius (k.2 l)) := by
  have hπ := Real.pi_gt_three
  have hP : (innerPos hp).point.re = 1 / 2 := by rw [point_innerPos, Complex.ofReal_re]
  have hstart : startRadius (innerPos hp) = copyRadius (k.2 l) := rfl
  by_cases hout : t ≤ -(Real.pi / 2)
  · rw [strandPlace_of_outside _ (.inl hout), hP]
    exact ⟨le_rfl, by rw [point_innerPos, Complex.ofReal_im], fun _ => .inl rfl⟩
  rw [not_le] at hout
  have h₀ := startRadius_mem (innerPos hp)
  have h₁ := endRadius_mem (innerPos hp)
  have hR := modulus_pos h₀ h₁ t
  have hs : Real.sin t ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le ht (by linarith)
  have hc : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨hout.le, by linarith⟩
  obtain ⟨hw, hw'⟩ := weight_mem t
  refine ⟨?_, ?_, fun h => ?_⟩
  · simp only [strandPlace, place, point, Complex.add_re, Complex.smul_re, Complex.ofReal_re,
      smul_eq_mul, hP, show (innerPos hp).direction = 1 from rfl]
    nlinarith [mul_nonneg hw (mul_nonneg hR.le hc)]
  · simp only [strandPlace, place, point, Complex.add_im, Complex.smul_im, Complex.ofReal_im,
      smul_eq_mul]
    nlinarith [mul_nonneg hw (mul_nonneg hR.le (neg_nonneg.2 hs))]
  · rcases place_real h₀ h₁ h with e | e | e
    · left
      rw [strandPlace, e, Complex.ofReal_re, hP]
    · right
      subst e
      rw [strandPlace_of_mem _ ⟨by linarith, by linarith⟩, strandPoint, point_ends.1, hstart]
      simp [show (innerPos hp).direction = 1 from rfl]
    · linarith

/-- The other old strands of the component. -/
theorem others_re (hp : 0 < k.1 l) (hn : 0 < k.2 l) {c : Strand k} (hc : c.1 = l)
    (hne : c ≠ innerPos hp) :
    11 / 20 < c.point.re ∨
      c.point.re ∈ Icc (-copyRadius (k.2 l - 1)) (-(1 / 2)) := by
  subst hc
  obtain ⟨l, j | j⟩ := c
  · left
    have hj : 1 ≤ (j : ℕ) := by
      rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
      · exact absurd (by simp [Fin.ext_iff, h]) hne
      · exact h
    have h1 : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast hj
    simp only [Strand.point, Sum.elim_inl, Complex.ofReal_re, copyRadius]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  · right
    simp only [Strand.point, Sum.elim_inr, Complex.neg_re, Complex.ofReal_re, mem_Icc,
      neg_le_neg_iff]
    have h0 : (0 : ℝ) ≤ (j : ℕ) := by positivity
    refine ⟨?_, by rw [copyRadius, le_div_iff₀ (by positivity)]; linarith⟩
    rcases (show (j : ℕ) ≤ k.2 l - 1 by omega).eq_or_lt with e | e
    · rw [e]
    · exact (Strand.copyRadius_lt e).le

/-- **There is a loop that fits the cap.** -/
theorem exists_loopFit (hp : 0 < k.1 l) (hn : 0 < k.2 l) {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) (1 / 16)) :
    ∃ X ν δ₀ δ, LoopFit hp β X ν δ₀ δ := by
  set P := innerPos hp with hPdef
  have hπ := Real.pi_gt_three
  have hlt := Strand.copyRadius_lt (show k.2 l - 1 < k.2 l by omega)
  have hR : (1 / 2 : ℝ) ≤ copyRadius (k.2 l - 1) := (copyRadius_mem_Ico _).1
  set ν : ℝ := -((copyRadius (k.2 l) + copyRadius (k.2 l - 1)) / 2) with hν
  have hνmem : ν ∈ Ioo (-copyRadius (k.2 l)) (-(1 / 2)) := by constructor <;> linarith
  set J := Icc (-(5 * Real.pi / 2)) (0 : ℝ)
  have hc : Continuous fun t => strandPlace P t := (contDiff_strandPlace P).continuous
  have hre : Continuous fun t => (strandPlace P t).re := Complex.continuous_re.comp hc
  have him : Continuous fun t => (strandPlace P t).im := Complex.continuous_im.comp hc
  obtain ⟨μ, hμ, hμle⟩ := (isCompact_Icc : IsCompact J).exists_forall_le' (a := -1)
    hre.continuousOn fun t _ => by
      linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans
        (le_refl ‖strandPlace P t‖)), norm_strandPlace_lt_one P t]
  have h0 : strandPlace P 0 = ((-copyRadius (k.2 l) : ℝ) : ℂ) := by
    rw [strandPlace_of_mem _ ⟨by linarith, by linarith⟩, strandPoint, point_ends.1]
    rw [show startRadius P = copyRadius (k.2 l) from rfl, show P.direction = 1 from rfl]
    simp
  have hμ0 : μ ≤ -copyRadius (k.2 l) := by
    have := hμle 0 ⟨by linarith, le_rfl⟩
    simpa [h0] using this
  set X := (μ - 1) / 2 with hX
  have hXmem : X ∈ Ioo (-1 : ℝ) (-copyRadius (k.2 l)) := by constructor <;> linarith
  obtain ⟨δ₁, hδ₁, hbelow⟩ := exists_mul_lt_of_compact (isCompact_Icc : IsCompact J)
    (f := fun t => (strandPlace P t).im) (g := fun t => bottomArc ν (strandPlace P t).re)
    him.continuousOn ((continuous_bottomArc ν).comp hre)
    (fun t ht => (strandPlace_cap hp ht.2 ht.1).2.1) fun t ht e => by
      rcases (strandPlace_cap hp ht.2 ht.1).2.2 e with e' | e' <;> rw [bottomArc, e']
      · nlinarith [hνmem.2]
      · exact mul_neg_of_neg_of_pos (by linarith [hνmem.1, hνmem.2]) (by linarith [hνmem.1])
  set δ₀ := min δ₁ ((1 - X ^ 2) / 8) with hδ₀
  have hX2 : X ^ 2 < 1 := by
    nlinarith [hXmem.1, hXmem.2, (copyRadius_mem_Ico (k.2 l)).1]
  have hδ₀pos : 0 < δ₀ := lt_min hδ₁ (by linarith)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), (strandPlace P t).re ∈ Ioo X (11 / 20) ∧
      δ₀ * bottomArc ν (strandPlace P t).re < (strandPlace P t).im := by
    refine Filter.Eventually.and (hre.continuousAt.eventually_mem (Ioo_mem_nhds ?_ ?_))
      (((continuous_const.mul ((continuous_bottomArc ν).comp hre)).continuousAt).eventually_lt
        him.continuousAt (hbelow δ₀ ⟨hδ₀pos, min_le_left _ _⟩ 0 ⟨by linarith, le_rfl⟩))
    · rw [h0, Complex.ofReal_re]; exact hXmem.2
    · rw [h0, Complex.ofReal_re]
      linarith [(copyRadius_mem_Ico (k.2 l)).1]
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  refine ⟨X, ν, δ₀, min (e / 4) (β / 4), ⟨hXmem, hνmem, fun c hc hne => ?_,
    ⟨hδ₀pos, min_le_right _ _⟩, (min_le_right _ _).trans (by nlinarith [sq_nonneg X]),
    ⟨lt_min (by linarith) (by linarith [hβ.1]), min_le_right _ _⟩, fun t ht => ?_,
    fun t ht => lt_re_return hp ht⟩⟩
  · rcases others_re hp hn hc hne with h | h
    · exact .inl h
    · exact .inr ⟨by linarith [h.1], h.2⟩
  · rcases le_or_gt t 0 with h | h
    · obtain ⟨g1, g2, -⟩ := strandPlace_cap hp h ht.1
      refine ⟨⟨by linarith [hμle t ⟨ht.1, h⟩], by linarith⟩,
        hbelow δ₀ ⟨hδ₀pos, min_le_left _ _⟩ t ⟨ht.1, h⟩, fun h' => ?_⟩
      rw [le_antisymm h h', h0, Complex.ofReal_im]
    · have ht2 : t ≤ 1 / 32 := by linarith [ht.2, min_le_right (e / 4) (β / 4), hβ.2]
      obtain ⟨g1, g2⟩ := hball (y := t) (by
        rw [Real.dist_0_eq_abs, abs_of_pos h]
        linarith [ht.2, min_le_left (e / 4) (β / 4)])
      refine ⟨g1, g2, fun _ => ?_⟩
      rw [strandPlace_of_mem _ ⟨by linarith, by linarith⟩]
      exact (im_point_neg (startRadius_mem P) (endRadius_mem P)
        (Real.sin_pos_of_pos_of_lt_pi h (by linarith))).le

end FurtherProofs.LasagnaBraid.Opposite

end
