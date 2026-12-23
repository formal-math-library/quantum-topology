/-
Unit functions on the product of a circle and the region between two strands.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.StrandRegion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SliceHomotopy

/-!
# Unit functions off two strands

The region off two strands contracts to two circles with one common point.  So a function on its
product with a circle whose values are unit quaternions is a product of functions which factor
through tori, and it is homotopic to one.

## Main results

* `FurtherProofs.PropertyP.exists_isSliceHomotopy_strand`
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Module Manifold Complex

noncomputable section

namespace FurtherProofs.PropertyP

section Plane

variable {c : ℝ} {z : ℂ}

/-- The direction from the upper strand, which is constant in the lower half plane. -/
private def turn (z : ℂ) : ℂ := Real.smoothTransition (2 * z.im) * z - I

private theorem turn_of_nonpos (h : z.im ≤ 0) : turn z = -I := by
  rw [turn, Real.smoothTransition.zero_of_nonpos (by linarith), ofReal_zero, zero_mul, zero_sub]

private theorem turn_of_ge (h : 1 / 2 ≤ z.im) : turn z = z - I := by
  rw [turn, Real.smoothTransition.one_of_one_le (by linarith), ofReal_one, one_mul]

private theorem contDiff_turn : ContDiff ℝ ∞ turn :=
  ((ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul imCLM.contDiff))).mul contDiff_id).sub contDiff_const

private theorem inner_turn_nonneg (z : ℂ) : 0 ≤ inner ℝ (turn z) (z - I) := by
  rcases le_or_gt (1 / 2) z.im with h | h
  · rw [turn_of_ge h]
    exact real_inner_self_nonneg
  · have h1 := Real.smoothTransition.nonneg (2 * z.im)
    have h2 := Real.smoothTransition.le_one (2 * z.im)
    rw [turn, Complex.inner]
    simp only [map_sub, map_mul, conj_ofReal, conj_I, mul_re, sub_re, conj_re, ofReal_re, sub_im,
      mul_im, ofReal_im, conj_im, I_re, I_im, neg_re, neg_im]
    nlinarith [mul_nonneg h1 (sq_nonneg z.re), mul_nonneg h1 (sub_nonneg.2 h.le)]

private theorem turn_ne_zero (hz : z ≠ I) : turn z ≠ 0 := fun h => by
  rcases le_or_gt (1 / 2) z.im with h1 | h1
  · exact hz (sub_eq_zero.1 ((turn_of_ge h1).symm.trans h))
  · have h2 := congrArg im h
    have h3 := Real.smoothTransition.nonneg (2 * z.im)
    have h4 := Real.smoothTransition.le_one (2 * z.im)
    simp only [turn, sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, I_im, zero_im] at h2
    nlinarith

/-- The path from a point over the upper half plane to the circle around the upper strand. -/
private theorem strandProfile_path_pos (hc : 0 < c) (hc' : c ≤ 1 / 16) (hz : 0 < strandProfile c z)
    (h : 0 ≤ z.im) {w : ℂ} (hw : w = turn z / ‖turn z‖) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < strandProfile c ((1 - s) * (w + I) + s * z) := by
  obtain ⟨h1, h2, h3⟩ := lt_of_strandProfile_pos hc hc' hz
  have hcc : (16 : ℝ) ≤ c⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hc]
    linarith
  have ht : ‖turn z‖ ≠ 0 :=
    norm_ne_zero_iff.2 (turn_ne_zero (ne_I_of_strandProfile_nonneg hc hc' hz.le).1)
  have hw1 : ‖w‖ = 1 := by rw [hw, norm_div, norm_real, norm_norm, div_self ht]
  have hs' : ‖(1 - s : ℂ)‖ = 1 - s := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith [hs.2])]
  refine strandProfile_pos hc ?_ ?_ ?_
  · have h4 : ‖(1 - s) * (w + I) + s * z‖ ≤ (1 - s) * 2 + s * ‖z‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hs', norm_real, Real.norm_of_nonneg hs.1]
      have h5 := norm_add_le w I
      rw [hw1, norm_I] at h5
      nlinarith [hs.2]
    have h5 := norm_nonneg ((1 - s) * (w + I) + s * z)
    have h6 := norm_nonneg z
    rcases le_total ‖z‖ 2 with h7 | h7
    · have h8 : ‖(1 - s) * (w + I) + s * z‖ ≤ 2 := h4.trans (by nlinarith [hs.1])
      nlinarith
    · have h8 : ‖(1 - s) * (w + I) + s * z‖ ≤ ‖z‖ := h4.trans (by nlinarith [hs.2])
      nlinarith
  · rw [show (1 - s) * (w + I) + s * z - I = (1 - s) * w + s * (z - I) by ring]
    rcases le_or_gt (1 / 2) z.im with h4 | h4
    · rw [turn_of_ge h4] at hw ht
      have h5 : (1 - s) * w + s * (z - I) = ((1 - s) / ‖z - I‖ + s : ℝ) * (z - I) := by
        rw [hw]
        push_cast
        ring
      have h6 : 0 < ‖z - I‖ := (norm_nonneg _).lt_of_ne' ht
      have h7 : ‖(1 - s) * w + s * (z - I)‖ = (1 - s) + s * ‖z - I‖ := by
        rw [h5, norm_mul, norm_real, Real.norm_of_nonneg (add_nonneg (div_nonneg
          (sub_nonneg.2 hs.2) h6.le) hs.1), add_mul, div_mul_cancel₀ _ ht]
      rw [h7]
      rcases le_total ‖z - I‖ 1 with h8 | h8
      · have h9 : ‖z - I‖ ≤ (1 - s) + s * ‖z - I‖ := by nlinarith [hs.2]
        nlinarith
      · have h9 : 1 ≤ (1 - s) + s * ‖z - I‖ := by nlinarith [hs.1]
        nlinarith
    · have h5 : 0 ≤ inner ℝ w (z - I) := by
        rw [hw, show turn z / ‖turn z‖ = (‖turn z‖⁻¹ : ℝ) • turn z by
          rw [real_smul, ofReal_inv, div_eq_inv_mul], inner_smul_left]
        exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (inner_turn_nonneg z)
      have h6 : 1 / 4 ≤ ‖z - I‖ ^ 2 := by
        have h7 := abs_im_le_norm (z - I)
        rw [sub_im, I_im, abs_of_neg (by linarith)] at h7
        nlinarith
      have h7 : ‖(1 - s) * w + s * (z - I)‖ ^ 2 =
          (1 - s) ^ 2 + 2 * ((1 - s) * s * inner ℝ w (z - I)) + s ^ 2 * ‖z - I‖ ^ 2 := by
        rw [show (1 - s) * w + s * (z - I) = (1 - s : ℝ) • w + s • (z - I) by
          simp only [real_smul, ofReal_sub, ofReal_one], norm_add_sq_real, norm_smul, norm_smul,
          hw1, inner_smul_left, inner_smul_right, mul_one, mul_pow, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, sq_abs]
        simp only [conj_trivial]
        ring
      rw [h7]
      have h8 := mul_nonneg (mul_nonneg (sub_nonneg.2 hs.2) hs.1) h5
      nlinarith [sq_nonneg (5 * s - 4), mul_le_mul_of_nonneg_left h6 (sq_nonneg s)]
  · have h4 : 1 ≤ ((1 - s) * (w + I) + s * z + I).im := by
      have h5 := (abs_le.1 (abs_im_le_norm w)).1
      rw [hw1] at h5
      simp only [add_im, mul_im, sub_re, one_re, ofReal_re, sub_im, one_im, ofReal_im, I_im]
      nlinarith [hs.1, hs.2]
    have h5 := h4.trans ((le_abs_self _).trans (abs_im_le_norm _))
    nlinarith

/-- The circle around the upper strand is in the region. -/
private theorem strandProfile_add_I_pos (hc : 0 < c) (hc' : c ≤ 1 / 16) (w : Circle) :
    0 < strandProfile c (w + I) := by
  have h1 : (16 : ℝ) ≤ c⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hc]
    linarith
  have h2 := norm_add_le (w : ℂ) I
  have h3 := norm_le_add_norm_add (2 * I) (w : ℂ)
  rw [Circle.norm_coe, norm_I] at h2
  rw [norm_mul, norm_I, Circle.norm_coe, Complex.norm_two, mul_one] at h3
  have h4 := norm_nonneg (w + I : ℂ)
  refine strandProfile_pos hc (by nlinarith) ?_ ?_
  · rw [add_sub_cancel_right, Circle.norm_coe]
    linarith
  · rw [show (w + I + I : ℂ) = 2 * I + w by ring]
    nlinarith

end Plane

section Homotopy

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {G : Type*} [Group G] [MulAction G N]
  {H K : ℝ × N → ℍ[ℝ]}

theorem IsSliceHomotopy.mul (h : IsSliceHomotopy J G H) (h' : IsSliceHomotopy J G K) :
    IsSliceHomotopy J G fun q => H q * K q where
  contMDiff := contDiff_mul.comp_contMDiff (h.contMDiff.prodMk_space h'.contMDiff)
  norm_eq q := by rw [norm_mul, h.norm_eq, h'.norm_eq, one_mul]
  smul_eq g t y := by rw [h.smul_eq, h'.smul_eq]
  apply_zero y := by rw [h.apply_zero, h'.apply_zero, one_mul]

theorem IsSliceHomotopy.star (h : IsSliceHomotopy J G H) :
    IsSliceHomotopy J G fun q => star (H q) where
  contMDiff := by
    have : StarModule ℝ ℍ[ℝ] := ⟨fun s a => by rw [star_trivial s]; exact Quaternion.star_smul s a⟩
    exact (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.comp_contMDiff h.contMDiff
  norm_eq q := by rw [norm_star, h.norm_eq]
  smul_eq g t y := by rw [h.smul_eq]
  apply_zero y := by rw [h.apply_zero, star_one]

/-- The direction of a complex function without zeros is a smooth map to the circle. -/
theorem exists_circle_direction [IsManifold J ∞ N] {g : N → ℂ} (hg : ContMDiff J 𝓘(ℝ, ℂ) ∞ g)
    (h0 : ∀ y, g y ≠ 0) :
    ∃ w : N → Circle, ContMDiff J (𝓡 1) ∞ w ∧ ∀ y, (w y : ℂ) = g y / ‖g y‖ := by
  have h1 y : (‖g y‖⁻¹ : ℝ) • g y ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 y))])
  have h2 : ContMDiff J 𝓘(ℝ, ℂ) ∞ fun y => (‖g y‖⁻¹ : ℝ) • g y := fun y =>
    (((contDiffAt_norm ℝ (h0 y)).inv (norm_ne_zero_iff.2 (h0 y))).smul
      contDiffAt_id).comp_contMDiffAt (hg y)
  have := finrank_real_complex_fact'
  exact ⟨fun y => ⟨_, h1 y⟩, h2.codRestrict_sphere h1, fun y => by
    show (‖g y‖⁻¹ : ℝ) • g y = _
    rw [real_smul, ofReal_inv, div_eq_inv_mul]⟩

/-- **Unit functions off two strands** are homotopic to one. -/
theorem exists_isSliceHomotopy_strand [IsManifold J ∞ N] {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 16)
    {v : Circle × (ℝ × ℂ) → ℍ[ℝ]} (hv : ∀ p : Circle × (ℝ × ℂ), 0 < strandHeight c p.2 →
      ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℍ[ℝ]) ∞ v p)
    (hv1 : ∀ p : Circle × (ℝ × ℂ), 0 < strandHeight c p.2 → ‖v p‖ = 1)
    {p : N → Circle × (ℝ × ℂ)} (hp : ContMDiff J ((𝓡 1).prod 𝓘(ℝ, ℝ × ℂ)) ∞ p)
    (hp' : ∀ y, 0 < strandHeight c (p y).2) (hpG : ∀ (g : G) y, p (g • y) = p y) :
    ∃ H : ℝ × N → ℍ[ℝ], IsSliceHomotopy J G H ∧ ∀ y, H (1, y) = v (p y) := by
  have hx : ContMDiff J 𝓘(ℝ) ∞ fun y => (p y).2.1 := contDiff_fst.comp_contMDiff hp.snd
  have hz : ContMDiff J 𝓘(ℝ, ℂ) ∞ fun y => (p y).2.2 := contDiff_snd.comp_contMDiff hp.snd
  have hpos y : 0 < strandProfile c (p y).2.2 := by
    have h1 : 0 < strandProfile c (p y).2.2 - (p y).2.1 ^ 2 := hp' y
    linarith [sq_nonneg (p y).2.1]
  obtain ⟨w, hw, hw'⟩ := exists_circle_direction (g := fun y => turn (p y).2.2)
    (contDiff_turn.comp_contMDiff hz) fun y =>
      turn_ne_zero (ne_I_of_strandProfile_nonneg hc hc' (hpos y).le).1
  obtain ⟨u, hu, hu'⟩ := exists_circle_direction (g := fun y => turn (-(p y).2.2))
    (contDiff_turn.comp_contMDiff (contDiff_neg.comp_contMDiff hz)) fun y =>
      turn_ne_zero (ne_I_of_strandProfile_nonneg hc hc' (by
        rw [strandProfile_neg]
        exact (hpos y).le)).1
  -- the functions on tori
  have key {ε : ℂ} (hε : ∀ k : Circle, 0 < strandProfile c (ε * (k + I))) {k : N → Circle}
      (hk : ContMDiff J (𝓡 1) ∞ k) (hkG : ∀ (g : G) y, k (g • y) = k y) :
      ∃ H : ℝ × N → ℍ[ℝ], IsSliceHomotopy J G H ∧
        ∀ y, H (1, y) = v ((p y).1, (0, ε * (k y + I))) := by
    have h1 (s : Circle × Circle) : 0 < strandHeight c ((0, ε * (s.2 + I)) : ℝ × ℂ) := by
      rw [strandHeight, zero_pow two_ne_zero, sub_zero]
      exact hε s.2
    have h2 : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun s : Circle × Circle => ε * (s.2 + I) :=
      (contDiff_const.mul (contDiff_id.add contDiff_const)).comp_contMDiff
        (g := fun z : ℂ => ε * (z + I)) (contMDiff_circle_coe.comp contMDiff_snd)
    have h3 : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun s : Circle × Circle => v (s.1, (0, ε * (s.2 + I))) := fun s =>
      ContMDiffAt.comp (g := v)
        (f := fun s : Circle × Circle => (s.1, ((0, ε * (s.2 + I)) : ℝ × ℂ))) s (hv _ (h1 s))
        (contMDiff_fst.prodMk (contMDiff_const.prodMk_space h2) s)
    refine exists_isSliceHomotopy (p := fun y => ((p y).1, k y)) ?_ h3 (fun s => hv1 _ (h1 s))
      (hp.fst.prodMk hk) fun g y => by simp only [hpG, hkG]
    rw [finrank_prod, finrank_euclideanSpace_fin]
  have hwG (g : G) y : w (g • y) = w y := Circle.ext (by rw [hw', hw', hpG])
  have huG (g : G) y : u (g • y) = u y := Circle.ext (by rw [hu', hu', hpG])
  obtain ⟨H₁, hH₁, hH₁'⟩ := key (ε := 1) (fun k => by
    rw [one_mul]
    exact strandProfile_add_I_pos hc hc' k) hw hwG
  obtain ⟨H₂, hH₂, hH₂'⟩ := key (ε := 0) (fun k => by
    rw [zero_mul]
    refine strandProfile_pos hc ?_ ?_ ?_ <;> simp [hc] <;> linarith) hw hwG
  obtain ⟨H₃, hH₃, hH₃'⟩ := key (ε := -1) (fun k => by
    rw [neg_one_mul, strandProfile_neg]
    exact strandProfile_add_I_pos hc hc' k) hu huG
  -- the path to the two circles
  let S : ℝ → ℝ := Real.smoothTransition
  let Z : ℝ × N → ℂ := fun q => (1 - S (2 * q.1)) * (w q.2 - u q.2) + S (2 * q.1) * (p q.2).2.2
  let P : ℝ × N → Circle × (ℝ × ℂ) := fun q =>
    ((p q.2).1, (S (2 * q.1 - 1) * (p q.2).2.1, Z q))
  have hZ (q : ℝ × N) : 0 < strandProfile c (Z q) := by
    have h1 : S (2 * q.1) ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    rcases le_total 0 (p q.2).2.2.im with h | h
    · have h2 := strandProfile_path_pos hc hc' (hpos q.2) h (hw' q.2) h1
      have h3 : (u q.2 : ℂ) = -I := by
        rw [hu', turn_of_nonpos (by simpa using h), norm_neg, norm_I, ofReal_one, div_one]
      show 0 < strandProfile c ((1 - S (2 * q.1)) * (w q.2 - u q.2) + _)
      rwa [h3, sub_neg_eq_add]
    · have h2 := strandProfile_path_pos hc hc' (z := -(p q.2).2.2) (by
        rw [strandProfile_neg]
        exact hpos q.2) (by simpa using h) (hu' q.2) h1
      have h3 : (w q.2 : ℂ) = -I := by
        rw [hw', turn_of_nonpos h, norm_neg, norm_I, ofReal_one, div_one]
      rw [← strandProfile_neg] at h2
      show 0 < strandProfile c ((1 - S (2 * q.1)) * (w q.2 - u q.2) + _)
      rw [h3]
      convert h2 using 2
      ring
  have hP (q : ℝ × N) : 0 < strandHeight c (P q).2 := by
    show 0 < strandProfile c (Z q) - (S (2 * q.1 - 1) * (p q.2).2.1) ^ 2
    rcases le_total q.1 (1 / 2) with h | h
    · have h1 : S (2 * q.1 - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [h1, zero_mul, zero_pow two_ne_zero, sub_zero]
      exact hZ q
    · have h1 : S (2 * q.1) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have h2 : Z q = (p q.2).2.2 := by
        simp only [Z, h1, ofReal_one, sub_self, zero_mul, zero_add, one_mul]
      have h3 : 0 < strandProfile c (p q.2).2.2 - (p q.2).2.1 ^ 2 := hp' q.2
      have h4 : S (2 * q.1 - 1) ^ 2 ≤ 1 :=
        pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
      rw [h2, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg (p q.2).2.1)]
  have hPs : ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q => v (P q) := fun q => by
    have h1 : ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ) ∞ fun q : ℝ × N => S (2 * q.1) :=
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).comp_contMDiff
        (g := fun t => S (2 * t)) contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ) ∞ fun q : ℝ × N => S (2 * q.1 - 1) :=
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
        contDiff_const)).comp_contMDiff (g := fun t => S (2 * t - 1)) contMDiff_fst
    have h3 : ContDiff ℝ ∞ fun r : ℝ × ℂ × ℂ × ℂ => (1 - r.1) * (r.2.1 - r.2.2.1) + r.1 * r.2.2.2 :=
      have h := ofRealCLM.contDiff.comp (contDiff_fst (𝕜 := ℝ) (n := ∞) (E := ℝ) (F := ℂ × ℂ × ℂ))
      ((contDiff_const.sub h).mul (contDiff_snd.fst.sub contDiff_snd.snd.fst)).add
        (h.mul contDiff_snd.snd.snd)
    have h4 : ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ, ℂ) ∞ Z := h3.comp_contMDiff (h1.prodMk_space
      ((contMDiff_circle_coe.comp (hw.comp contMDiff_snd)).prodMk_space
        ((contMDiff_circle_coe.comp (hu.comp contMDiff_snd)).prodMk_space (hz.comp contMDiff_snd))))
    exact (hv _ (hP q)).comp q (((hp.fst.comp contMDiff_snd).prodMk
      ((h2.mul (hx.comp contMDiff_snd)).prodMk_space h4)) q)
  have hP1 y : P (1, y) = p y := by
    have h1 : S (2 * 1) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have h2 : S (2 * 1 - 1) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [P, Z, h1, h2, ofReal_one, sub_self, zero_mul, zero_add, one_mul]
  have hL := (hH₁.mul hH₂.star).mul hH₃
  have hP0 y : H₁ (1, y) * star (H₂ (1, y)) * H₃ (1, y) = v (P (0, y)) := by
    have h1 : S (2 * 0) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have h2 : S (2 * 0 - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have h3 : v (P (0, y)) = v ((p y).1, (0, w y - u y)) := by
      simp only [P, Z, h1, h2, ofReal_zero, sub_zero, zero_mul, add_zero, one_mul]
    have h4 : ‖v ((p y).1, (0, 0))‖ = 1 := by
      have h5 := hH₂.norm_eq (1, y)
      rwa [hH₂', zero_mul] at h5
    rw [h3, hH₁', hH₂', hH₃', one_mul, zero_mul]
    rcases le_total 0 (p y).2.2.im with h | h
    · have h5 : (u y : ℂ) = -I := by
        rw [hu', turn_of_nonpos (by simpa using h), norm_neg, norm_I, ofReal_one, div_one]
      rw [h5, neg_add_cancel, mul_zero, mul_assoc, star_mul_self_of_norm_eq_one h4, mul_one,
        sub_neg_eq_add]
    · have h5 : (w y : ℂ) = -I := by
        rw [hw', turn_of_nonpos h, norm_neg, norm_I, ofReal_one, div_one]
      rw [h5, neg_add_cancel, self_mul_star_of_norm_eq_one h4, one_mul, neg_one_mul, neg_add_rev,
        ← sub_eq_add_neg]
  have hK : IsSliceHomotopy J G fun q => v (P q) * star (H₁ (1, q.2) * star (H₂ (1, q.2)) *
      H₃ (1, q.2)) :=
    { contMDiff := contDiff_mul.comp_contMDiff (hPs.prodMk_space
        (hL.star.contMDiff.comp (contMDiff_const.prodMk contMDiff_snd)))
      norm_eq := fun q => by rw [norm_mul, hv1 _ (hP q), one_mul, hL.star.norm_eq (1, q.2)]
      smul_eq := fun g t y => by
        rw [hL.star.smul_eq g 1 y]
        simp only [P, Z, hpG, hwG, huG]
      apply_zero := fun y => by
        rw [hP0, self_mul_star_of_norm_eq_one (hv1 _ (hP _))] }
  refine ⟨_, hK.mul hL, fun y => ?_⟩
  rw [hP0, mul_assoc, star_mul_self_of_norm_eq_one (hv1 _ (hP _)), mul_one, hP1]

end Homotopy

end FurtherProofs.PropertyP
