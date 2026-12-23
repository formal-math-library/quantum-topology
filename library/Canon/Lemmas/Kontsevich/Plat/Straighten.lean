/-
The heights of a round braid are straightened.
-/
import Canon.Lemmas.Braid.ClosedBraid.Swept
import Canon.Lemmas.Kontsevich.Link.Picture

/-!
# Straightening the heights of a round braid

A family of strands `s k θ` in the plane, with small imaginary parts, is swept round a circle
of radius `R` in the plane of the first and the third coordinate of space: the strand `k` is at
the angle `θ` at the point `((R + Im s) sin θ, Re s, -(R + Im s) cos θ)`. The third coordinate is
the height. This file shows that the link swept in this way is isotopic to the link in which the
heights no longer depend on the strands: the strand `k` is at the angle `θ` at the point
`((R + Im s) sin θ, Re s, -R cos θ)`. The isotopy moves the heights along the segment between
the two, `-(R + (1 - u) Im s) cos θ` at the time `u`.

## Main results

* `Kontsevich.Plat.sin_eq_and_cos_eq_of_mul_eq`: two angles whose sines and whose cosines are in
  ratios on the same side of `1` are equal up to full turns.
* `Kontsevich.Plat.exists_isotopicB_straighten`: the round link of a family of strands is
  isotopic to the link with the straightened heights.
-/

open scoped Manifold ContDiff

namespace Kontsevich.Plat

variable {n : ℕ}

/-- If the sines of two angles are in the ratio `a' / a` and their cosines in the ratio `b' / b`,
all four numbers being positive and the two ratios on the same side of `1`, then the two angles
have the same sine and the same cosine. -/
theorem sin_eq_and_cos_eq_of_mul_eq {a a' b b' θ θ' : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (hb : 0 < b) (hb' : 0 < b') (hab : a ≤ a' ∧ b ≤ b' ∨ a' ≤ a ∧ b' ≤ b)
    (hsin : a * Real.sin θ = a' * Real.sin θ') (hcos : b * Real.cos θ = b' * Real.cos θ') :
    Real.sin θ = Real.sin θ' ∧ Real.cos θ = Real.cos θ' := by
  -- the smaller factor has the larger square
  have key : ∀ {p q x y : ℝ}, 0 < p → p ≤ q → p * x = q * y → y ^ 2 ≤ x ^ 2 := by
    intro p q x y hp hpq h
    have hq : 0 < q := hp.trans_le hpq
    have e : q ^ 2 * y ^ 2 = p ^ 2 * x ^ 2 := by rw [← mul_pow, ← mul_pow, h]
    have h1 : q ^ 2 * y ^ 2 ≤ q ^ 2 * x ^ 2 := by
      rw [e]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hpq 2) (sq_nonneg _)
    exact le_of_mul_le_mul_left h1 (by positivity)
  -- equal squares and a positive ratio give equal numbers
  have fin : ∀ {p q x y : ℝ}, 0 < p → 0 < q → p * x = q * y → x ^ 2 = y ^ 2 → x = y := by
    intro p q x y hp hq h hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h1 | h1
    · exact h1
    · have h2 : (p + q) * y = 0 := by
        rw [h1] at h
        linarith
      have h3 : y = 0 := by
        rcases mul_eq_zero.1 h2 with h4 | h4
        · linarith
        · exact h4
      rw [h1, h3, neg_zero]
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq θ'
  have hsq : Real.sin θ ^ 2 = Real.sin θ' ^ 2 ∧ Real.cos θ ^ 2 = Real.cos θ' ^ 2 := by
    rcases hab with ⟨h, h'⟩ | ⟨h, h'⟩
    · have h3 := key ha h hsin
      have h4 := key hb h' hcos
      constructor <;> linarith
    · have h3 := key ha' h hsin.symm
      have h4 := key hb' h' hcos.symm
      constructor <;> linarith
  exact ⟨fin ha ha' hsin hsq.1, fin hb hb' hcos hsq.2⟩

/-- **The heights are straightened.** Let `s` be a smooth family of `n` strands in the plane, the
strand `k` after a full turn being the strand `σ k`, at pairwise different points at every
angle, with imaginary parts at most `1 / 2` in absolute value that vanish at the angles `0` and
`π`. Let `L` be the link that the strands sweep round a circle of radius `R > 1 / 2`: the strand
`k` is at the angle `θ` at the point `((R + Im s) sin θ, Re s, -(R + Im s) cos θ)`. Then `L` is
isotopic to the link in which the third coordinate is `-R cos θ` on every strand. -/
theorem exists_isotopicB_straighten (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ → ℂ)
    (hs : ∀ k, ContDiff ℝ ∞ (s k)) (hσ : ∀ k θ, s k (θ + 2 * Real.pi) = s (σ k) θ)
    (hinj : ∀ θ, Function.Injective fun k => s k θ) (him : ∀ k θ, |(s k θ).im| ≤ 1 / 2)
    (htip : ∀ k θ, Real.sin θ = 0 → (s k θ).im = 0) {R : ℝ} (hR : 1 / 2 < R) {m : ℕ}
    (f : Fin m → Fin n) (hf : ∀ k : Fin n, ∃! c : Fin m, σ.SameCycle (f c) k) (L : Link3 m)
    (hL : ∀ c t, L c t =
      !₂[(R + (s (f c) (Function.minimalPeriod σ (f c) * t)).im) *
          Real.sin (Function.minimalPeriod σ (f c) * t),
        (s (f c) (Function.minimalPeriod σ (f c) * t)).re,
        -((R + (s (f c) (Function.minimalPeriod σ (f c) * t)).im) *
          Real.cos (Function.minimalPeriod σ (f c) * t))]) :
    ∃ L' : Link3 m, L.IsotopicB L' ∧ ∀ c t, L' c t =
      !₂[(R + (s (f c) (Function.minimalPeriod σ (f c) * t)).im) *
          Real.sin (Function.minimalPeriod σ (f c) * t),
        (s (f c) (Function.minimalPeriod σ (f c) * t)).re,
        -(R * Real.cos (Function.minimalPeriod σ (f c) * t))] := by
  -- the three coordinates of the family
  set X : ℝ → Fin n → ℝ → ℝ := fun _ k θ => (R + (s k θ).im) * Real.sin θ with hXdef
  set Y : ℝ → Fin n → ℝ → ℝ := fun _ k θ => (s k θ).re with hYdef
  set Z : ℝ → Fin n → ℝ → ℝ := fun u k θ => -((R + (1 - u) * (s k θ).im) * Real.cos θ)
    with hZdef
  have hpos : ∀ k θ, 0 < R + (s k θ).im := fun k θ => by
    have := abs_le.1 (him k θ)
    linarith
  have hpos' : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k θ, 0 < R + (1 - u) * (s k θ).im := by
    intro u hu k θ
    have h1 := abs_le.1 (him k θ)
    have h2 : |(1 - u) * (s k θ).im| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
      nlinarith [him k θ, abs_nonneg (s k θ).im, hu.1, hu.2]
    have := abs_le.1 h2
    linarith
  have him' : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => (s k p.2).im := fun k =>
    Complex.imCLM.contDiff.comp ((hs k).comp contDiff_snd)
  have hX : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => X p.1 k p.2 := fun k =>
    (contDiff_const.add (him' k)).mul (Real.contDiff_sin.comp contDiff_snd)
  have hY : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Y p.1 k p.2 := fun k =>
    Complex.reCLM.contDiff.comp ((hs k).comp contDiff_snd)
  have hZ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 k p.2 := fun k =>
    ((contDiff_const.add ((contDiff_const.sub contDiff_fst).mul (him' k))).mul
      (Real.contDiff_cos.comp contDiff_snd)).neg
  have hρ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k θ, X u k (θ + 2 * Real.pi) = X u (σ k) θ ∧
      Y u k (θ + 2 * Real.pi) = Y u (σ k) θ ∧ Z u k (θ + 2 * Real.pi) = Z u (σ k) θ := by
    intro u _ k θ
    simp only [hXdef, hYdef, hZdef, hσ, Real.sin_add_two_pi, Real.cos_add_two_pi, and_self]
  have hinj' : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k l θ θ', X u k θ = X u l θ' → Y u k θ = Y u l θ' →
      Z u k θ = Z u l θ' → ∃ j : ℤ, θ = θ' + j * (2 * Real.pi) ∧ (σ ^ j) k = l := by
    intro u hu k l θ θ' h1 h2 h3
    simp only [hXdef, hYdef, hZdef] at h1 h2 h3
    have hab : R + (s k θ).im ≤ R + (s l θ').im ∧
          R + (1 - u) * (s k θ).im ≤ R + (1 - u) * (s l θ').im ∨
        R + (s l θ').im ≤ R + (s k θ).im ∧
          R + (1 - u) * (s l θ').im ≤ R + (1 - u) * (s k θ).im := by
      have hu' : (0 : ℝ) ≤ 1 - u := by linarith [hu.2]
      rcases le_total (s k θ).im (s l θ').im with h | h
      · exact Or.inl ⟨by linarith, by linarith [mul_le_mul_of_nonneg_left h hu']⟩
      · exact Or.inr ⟨by linarith, by linarith [mul_le_mul_of_nonneg_left h hu']⟩
    obtain ⟨hsin, hcos⟩ := sin_eq_and_cos_eq_of_mul_eq (hpos k θ) (hpos l θ') (hpos' u hu k θ)
      (hpos' u hu l θ') hab h1 (neg_injective h3)
    have hIm : (s k θ).im = (s l θ').im := by
      by_cases h0 : Real.sin θ = 0
      · rw [htip k θ h0, htip l θ' (hsin ▸ h0)]
      · rw [← hsin] at h1
        linarith [mul_right_cancel₀ h0 h1]
    have hs' : s k θ = s l θ' := Complex.ext h2 hIm
    obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
    refine ⟨j, by linarith, hinj θ' ?_⟩
    have h4 := Braid.ClosedBraid.apply_add_int_mul_two_pi σ
      (fun k θ => Complex.equivRealProd (s k θ)) (fun k θ => by rw [hσ]) j k θ'
    have h5 : θ' + (j : ℝ) * (2 * Real.pi) = θ := by linarith
    rw [h5] at h4
    exact (Complex.equivRealProd.injective h4).symm.trans hs'
  have himm : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ k θ,
      deriv (X u k) θ ≠ 0 ∨ deriv (Y u k) θ ≠ 0 ∨ deriv (Z u k) θ ≠ 0 := by
    intro u hu k θ
    have hy : HasDerivAt (fun θ => (s k θ).im) (deriv (s k) θ).im θ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ
        (((hs k).differentiable (by simp)) θ).hasDerivAt
    have hX' : HasDerivAt (X u k)
        ((deriv (s k) θ).im * Real.sin θ + (R + (s k θ).im) * Real.cos θ) θ :=
      (hy.const_add R).mul (Real.hasDerivAt_sin θ)
    have hZ' : HasDerivAt (Z u k)
        (-((1 - u) * (deriv (s k) θ).im * Real.cos θ +
          (R + (1 - u) * (s k θ).im) * -Real.sin θ)) θ :=
      (((hy.const_mul (1 - u)).const_add R).mul (Real.hasDerivAt_cos θ)).neg
    rw [hX'.deriv, hZ'.deriv]
    by_contra hcon
    push Not at hcon
    obtain ⟨e1, -, e2⟩ := hcon
    have hsc := Real.sin_sq_add_cos_sq θ
    have key : (1 - u) * (R + (s k θ).im) + u * R * Real.sin θ ^ 2 = 0 := by
      linear_combination ((1 - u) * Real.cos θ) * e1 + Real.sin θ * e2 -
        ((1 - u) * (R + (s k θ).im)) * hsc
    have h1 : 0 ≤ (1 - u) * (R + (s k θ).im) := mul_nonneg (by linarith [hu.2]) (hpos k θ).le
    have h2 : 0 ≤ u * R * Real.sin θ ^ 2 :=
      mul_nonneg (mul_nonneg hu.1 (by linarith)) (sq_nonneg _)
    have h3 : (1 - u) * (R + (s k θ).im) = 0 := by linarith
    have h4 : u = 1 := by
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · exact absurd h (hpos k θ).ne'
    have h5 : Real.sin θ = 0 := by
      have : u * R * Real.sin θ ^ 2 = 0 := by linarith
      rw [h4, one_mul] at this
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
    have h6 : Real.cos θ = 0 := by
      rw [h5, mul_zero, zero_add] at e1
      rcases mul_eq_zero.1 e1 with h | h
      · exact absurd h (hpos k θ).ne'
      · exact h
    rw [h5, h6] at hsc
    norm_num at hsc
  have h01 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsec : ContDiff ℝ ∞ fun θ : ℝ => ((1 : ℝ), θ) := contDiff_const.prodMk contDiff_id
  obtain ⟨L', hL'⟩ := Braid.ClosedBraid.exists_sweptLink σ f hf (X 1) (Y 1) (Z 1)
    (fun k => (hX k).comp hsec) (fun k => (hY k).comp hsec) (fun k => (hZ k).comp hsec)
    (hρ 1 h01) (hinj' 1 h01) (himm 1 h01)
  refine ⟨L', Braid.ClosedBraid.isotopic_of_sweptFamily σ f hf X Y Z hX hY hZ hρ hinj' himm L L'
    (fun c t => ?_) hL', fun c t => ?_⟩
  · rw [hL c t]
    simp only [hXdef, hYdef, hZdef, sub_zero, one_mul]
  · rw [hL' c t]
    simp only [hXdef, hYdef, hZdef, sub_self, zero_mul, add_zero]

end Kontsevich.Plat
