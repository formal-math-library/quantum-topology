/-
The strip about the cocore of a screw does not return to itself.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Crossings
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.ScrewTurn

/-!
# The strip about the cocore of a screw

The cocore of a half twist joins the two strands of the screw.  It has a strip that is straight in
the tubes of both strands.  We choose the page turn so that the climbing arc of this strip does not
return to a level arc after a whole turn of the pages; hence the lower and the upper circle of the
cocore meet in one point.

## Main results

* `FurtherProofs.ContactClass.IsScrewBox.exists_pageTurn_strip`.
* `FurtherProofs.ContactClass.IsBookDiagram.range_inter_range`.
-/

open Set Function Filter Metric FarFloer.Contact HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.ContactClass

section Coordinates

variable {v r σ : ℝ}

/-- The coordinates of the strip about the cocore in the tube of a strand. -/
theorem exists_screwCoord_neg (v r σ : ℝ) : ∃ ξ : ℂ, ξ.re = -(r * Real.cos v) ∧
    ξ.im = r * Real.sin v ∧ ‖ξ‖ = |r| ∧
      screwCoord σ (v, -(r : ℂ)) = (v + 2 * (1 - ξ).arg, σ * strandPoint ξ) := by
  refine ⟨Complex.exp (-(v * Complex.I)) * -(r : ℂ), ?_, ?_, ?_, rfl⟩
  · rw [← Complex.ofReal_neg, Complex.re_mul_ofReal, ← neg_mul, ← Complex.ofReal_neg,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  · rw [← Complex.ofReal_neg, Complex.im_mul_ofReal, ← neg_mul, ← Complex.ofReal_neg,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  · rw [norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul, norm_neg,
      Complex.norm_real, Real.norm_eq_abs]

/-- The latitude of the cocore in the tube of a strand. -/
theorem latitude_screwCoord_neg (hσ : σ = 1 ∨ σ = -1) (hv : |v| < π / 2) (hr : 0 ≤ r) :
    latitude (screwCoord σ (v, -(r : ℂ))).2 = σ * ((1 - r ^ 2) / (1 + r ^ 2)) := by
  obtain ⟨ξ, hre, -, hn, he⟩ := exists_screwCoord_neg v r σ
  have hc := Real.cos_pos_of_mem_Ioo (abs_lt.1 hv)
  have h1 : ξ ≠ 1 := fun h => by
    rw [h, Complex.one_re] at hre
    nlinarith
  have h2 := latitude_strandPoint h1
  rw [hn, abs_of_nonneg hr] at h2
  rw [he, ← h2]
  rcases hσ with rfl | rfl
  · simp
  · simp [latitude_neg]

/-- The strip is close to the segment between the strands. -/
theorem norm_sq_screwCoord_neg (hσ : σ = 1 ∨ σ = -1) (hv : |v| < π / 2) (hr : 0 ≤ r) :
    ‖(screwCoord σ (v, -(r : ℂ))).2 ^ 2 - 1‖ < 2 := by
  obtain ⟨ξ, hre, him, hn, he⟩ := exists_screwCoord_neg v r σ
  have hc := Real.cos_pos_of_mem_Ioo (abs_lt.1 hv)
  have h1 : ‖1 - ξ‖ ^ 2 = 1 + 2 * (r * Real.cos v) + r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hre, him]
    nlinarith [Real.sin_sq_add_cos_sq v]
  have h2 : 0 < ‖1 - ξ‖ ^ 2 := by
    rw [h1]
    positivity
  have h3 : 1 - ξ ≠ 0 := fun h => by simp [h] at h2
  have hσ2 : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> simp
  have h4 : (σ * strandPoint ξ) ^ 2 - 1 = 4 * ξ / (1 - ξ) ^ 2 := by
    rw [mul_pow, hσ2, one_mul, strandPoint]
    field_simp
    ring
  rw [he, h4, norm_div, norm_mul, norm_pow, hn, abs_of_nonneg hr, div_lt_iff₀ h2, h1]
  have h5 : ‖(4 : ℂ)‖ = 4 := by simp
  rw [h5]
  rcases hr.eq_or_lt with rfl | hr
  · norm_num
  · nlinarith [sq_nonneg (r - 1), mul_pos hr hc]

/-- The time of a point of the strip is small. -/
theorem abs_fst_screwCoord_neg (hv : |v| < π / 2) (hr : 0 ≤ r) :
    |(screwCoord σ (v, -(r : ℂ))).1| ≤ 5 * |v| := by
  obtain ⟨ξ, hre, him, hn, he⟩ := exists_screwCoord_neg v r σ
  have hc := Real.cos_pos_of_mem_Ioo (abs_lt.1 hv)
  have hp := Real.pi_pos
  have h1 : 0 < (1 - ξ).re := by
    rw [Complex.sub_re, Complex.one_re, hre]
    nlinarith
  have h2 : r ≤ ‖1 - ξ‖ := by
    refine (sq_le_sq₀ hr (norm_nonneg _)).1 ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hre, him]
    nlinarith [Real.sin_sq_add_cos_sq v, mul_nonneg hr hc.le]
  have h3 : 0 < ‖1 - ξ‖ := norm_pos_iff.2 fun h => by simp [h] at h1
  have h4 : |Real.sin (1 - ξ).arg| ≤ |v| := by
    rw [Complex.sin_arg, abs_div, abs_norm, div_le_iff₀ h3, Complex.sub_im, Complex.one_im, him,
      zero_sub, abs_neg, abs_mul, abs_of_nonneg hr, mul_comm]
    exact mul_le_mul (Real.abs_sin_le_abs) h2 hr (abs_nonneg _)
  have h5 := (Real.mul_abs_le_abs_sin (Complex.abs_arg_le_pi_div_two_iff.2 h1.le)).trans h4
  have h6 : |(1 - ξ).arg| ≤ 2 * |v| := by
    have h7 : |(1 - ξ).arg| = π / 2 * (2 / π * |(1 - ξ).arg|) := by field_simp
    rw [h7]
    exact mul_le_mul (by linarith [Real.pi_le_four]) h5 (by positivity) (by norm_num)
  rw [he]
  calc |v + 2 * (1 - ξ).arg| ≤ |v| + |2 * (1 - ξ).arg| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_two]
      linarith

/-- The strip about the cocore is in the screw, and where its latitude is high it is near the end of
the strip and its height is that of the strip. -/
theorem screwCoord_neg_spec {k e s : ℝ} {r : ℝ → ℝ} (hk : 0 ≤ k) (he : e ∈ Ioc (0 : ℝ) (1 / 3))
    (hr : AntitoneOn r (Icc (1 / 2) 1)) (hr0 : ∀ s ∈ Icc (1 / 2 : ℝ) 1, r s ∈ Icc (0 : ℝ) 1)
    (hrk : 1 - k ≤ (1 + k) * r (3 / 4) ^ 2) (hσ : σ = 1 ∨ σ = -1) (hv : |v| ≤ e)
    (hs : s ∈ Icc (1 / 2 : ℝ) 1) :
    ‖(screwCoord σ (v, -(r s : ℂ))).2 ^ 2 - 1‖ < 2 ∧ |(screwCoord σ (v, -(r s : ℂ))).1| ≤ 5 * e ∧
      (|latitude (screwCoord σ (v, -(r s : ℂ))).2| ≤ k ∨ 3 / 4 ≤ s ∧
        k < σ * latitude (screwCoord σ (v, -(r s : ℂ))).2 ∧
        strandHeight k (screwCoord σ (v, -(r s : ℂ))) = v) := by
  obtain ⟨h0, h1⟩ := hr0 s hs
  have hv2 : |v| < π / 2 := by linarith [he.2, Real.two_le_pi]
  refine ⟨norm_sq_screwCoord_neg hσ hv2 h0, (abs_fst_screwCoord_neg hv2 h0).trans (by linarith), ?_⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hlat : 0 ≤ (1 - r s ^ 2) / (1 + r s ^ 2) := div_nonneg (by nlinarith) (by positivity)
  rw [latitude_screwCoord_neg hσ hv2 h0, abs_mul, hσa, one_mul, abs_of_nonneg hlat, ← mul_assoc,
    hσ2, one_mul]
  refine (le_or_gt _ _).imp id fun h => ⟨?_, h, ?_⟩
  · by_contra! h2
    have h3 := hr hs ⟨by norm_num, by norm_num⟩ h2.le
    have h4 := (hr0 (3 / 4) ⟨by norm_num, by norm_num⟩).1
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith
  · have hn : ‖-(r s : ℂ)‖ = r s := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    refine strandHeight_screwCoord hσ hk v ?_ (by rwa [hn])
    rw [hn]
    refine h1.lt_of_ne fun h1 => ?_
    rw [h1] at h
    norm_num at h
    linarith

end Coordinates

/-- The climbing arc is above the level arc in the last quarter of the strip. -/
theorem stripHeight_lt_climb {c s : ℝ} (hc : |c| < 1 / 4) (hs : s ∈ Icc (3 / 4 : ℝ) 1) :
    stripHeight c < climb s := by
  have hp := Real.pi_pos
  have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (x := π - π / 4) (y := π * s) (by linarith)
    (mul_le_of_le_one_right hp.le hs.2) (by nlinarith [hs.1])
  rw [Real.cos_pi_sub, Real.cos_pi_div_four] at h1
  have h2 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt] <;> norm_num
  exact strictMono_stripHeight (by linarith [(abs_lt.1 hc).2])

/-- The climbing arc is below the level arc in the first quarter of the strip. -/
theorem climb_lt_stripHeight {c s : ℝ} (hc : |c| < 1 / 4) (hs : s ∈ Icc (0 : ℝ) (1 / 4)) :
    climb s < stripHeight c := by
  have hp := Real.pi_pos
  have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (x := π * s) (y := π / 4)
    (mul_nonneg hp.le hs.1) (by linarith) (by nlinarith [hs.2])
  rw [Real.cos_pi_div_four] at h1
  have h2 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt] <;> norm_num
  exact strictMono_stripHeight (by linarith [(abs_lt.1 hc).1])

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {T : Knot.Tube L}

/-- **The lower and the upper circle of a strip meet in one point**, if the climbing arc does not
return to the level arc after a whole turn of the pages. -/
theorem IsBookDiagram.range_inter_range {δ c : ℝ} {d : ℕ} {F : Fin d → ℝ × ℝ → M}
    {H : ℝ → M ≃ₜ M} {H₁ H₂ : Set M} {a b : Fin d → Circle → M} {w : M}
    (h : IsBookDiagram ρ T δ (H π) c F H₁ H₂ a b w) (hH : IsContactDiagram.IsPageTurn L ρ H)
    (hadd : ∀ x, H (2 * π) x = H π (H π x)) {i : Fin d}
    (hi : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      H (2 * π) (F i (s, climb s)) ≠ F i (t, stripHeight c)) :
    range (a i) ∩ range (b i) = {F i (crossTime c, stripHeight c)} := by
  have hct : crossTime c ∈ Icc (0 : ℝ) 1 := by
    rw [← crossShift_half]
    exact (crossShift_spec h.abs_lt).2.1.le (mem_image_of_mem _ (by norm_num))
  refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 ⟨?_, ?_⟩)
  · rcases h.eq_or_exists_return hH hadd hx.1 hx.2 with ⟨-, hx⟩ | ⟨s, hs, t, ht, -, he⟩
    · exact hx
    · exact absurd he (hi s hs t ht)
  · rw [h.range_lower]
    exact Or.inl ⟨_, hct, by simp only [climb_crossTime h.abs_lt]⟩
  · rw [h.range_upper]
    exact Or.inl ⟨_, hct, rfl⟩

variable [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] {Ψ : ℝ × ℂ → M} {k a b e : ℝ}
  {f : ℝ × ℝ → M} {r : ℝ → ℝ}

/-- **The page turn of a screw with a strip about its cocore.**  There is a smooth page turn, the
rotation in the tubes, for which the climbing arc of the strip does not return to a level arc after
a whole turn. -/
theorem IsScrewBox.exists_pageTurn_strip (hΨ : IsScrewBox ρ T Ψ k a b)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x ∧ ‖ρ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x ≠ 0)
    (hρ : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ)) (hk : 15 / 17 ≤ k)
    (he : e ∈ Ioc (0 : ℝ) (1 / 3)) (ha : a < -(5 * e + 2 * (π * √(1 - k))))
    (hb : 5 * e + 2 * (π * √(1 - k)) < b) (hab : 2 * π + 10 * e + 4 * (π * √(1 - k)) < b - a)
    (hr : AntitoneOn r (Icc (1 / 2) 1))
    (hr0 : ∀ s ∈ Icc (1 / 2 : ℝ) 1, r s ∈ Icc (0 : ℝ) 1) (hrk : 1 - k ≤ (1 + k) * r (3 / 4) ^ 2)
    (hf1 : ∀ s ∈ Icc (1 / 2 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
      f (s, u) = Ψ (screwCoord 1 (e * u, -(r s : ℂ))))
    (hf0 : ∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ u ∈ Icc (-1 : ℝ) 1,
      f (s, u) = Ψ (screwCoord (-1) (-(e * u), -(r (1 - s) : ℂ)))) :
    ∃ H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => H p.1 p.2) ∧
      (∀ s t x, H (s + t) x = H s (H t x)) ∧
      IsContactDiagram.IsPageTurn L ρ (fun t => (H t).toHomeomorph) ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ u : ℝ,
        H u (T i p) = T i (p.1, (Circle.exp u : ℂ) * p.2)) ∧
      ∀ c, |c| < 1 / 4 → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
        H (2 * π) (f (s, climb s)) ≠ f (t, stripHeight c) := by
  have hp := Real.pi_pos
  have hk0 : 0 ≤ k := by linarith
  set ε := π * √(1 - k) with hε
  have hε0 : 0 ≤ ε := by positivity
  obtain ⟨a', b', ha1, ha2, hb1, hb2, hab'⟩ : ∃ a' b', a < a' ∧ a' < -(5 * e + 2 * ε) ∧
      5 * e + 2 * ε < b' ∧ b' < b ∧ 2 * π + 10 * e + 4 * ε < b' - a' := by
    obtain ⟨η, hη, hη'⟩ := exists_between (lt_min (lt_min (sub_pos.2 ha) (sub_pos.2 hb))
      (half_pos (sub_pos.2 hab)))
    obtain ⟨h1, h2⟩ := lt_min_iff.1 hη'
    obtain ⟨h3, h4⟩ := lt_min_iff.1 h1
    exact ⟨a + η, b - η, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨H, hH, hadd, hturn, htube, hret⟩ := hΨ.exists_pageTurn hsm hρ hk ha1 hb2
  refine ⟨H, hH, hadd, hturn, htube, fun c hc s hs t ht hst => ?_⟩
  -- the coordinates of the points of the strip
  have hcoord : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1, ∃ q ∈ screwRegion a' b' 2,
      f (s, u) = Ψ q ∧ |q.1| ≤ 5 * e ∧ (|latitude q.2| ≤ k ∨
        (3 / 4 ≤ s ∧ 0 < latitude q.2 ∧ strandHeight k q = e * u) ∨
        (s ≤ 1 / 4 ∧ latitude q.2 < 0 ∧ strandHeight k q = -(e * u))) := by
    intro s hs u hu
    have hu' : |e * u| ≤ e := by
      rw [abs_mul, abs_of_pos he.1]
      exact mul_le_of_le_one_right he.1.le (abs_le.2 hu)
    have hreg : ∀ q : ℝ × ℂ, ‖q.2 ^ 2 - 1‖ < 2 → |q.1| ≤ 5 * e → q ∈ screwRegion a' b' 2 :=
      fun q h2 h1 => ⟨⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩, h2⟩
    rcases le_total (1 / 2) s with h | h
    · obtain ⟨h1, h2, h3⟩ := screwCoord_neg_spec hk0 he hr hr0 hrk (σ := 1) (Or.inl rfl) hu'
        ⟨h, hs.2⟩
      refine ⟨_, hreg _ h1 h2, hf1 s ⟨h, hs.2⟩ u hu, h2,
        h3.imp id fun h3 => Or.inl ⟨h3.1, ?_, h3.2.2⟩⟩
      linarith [h3.2.1]
    · obtain ⟨h1, h2, h3⟩ := screwCoord_neg_spec hk0 he hr hr0 hrk (σ := -1) (Or.inr rfl)
        ((abs_neg _).trans_le hu') (s := 1 - s) ⟨by linarith, by linarith [hs.1]⟩
      refine ⟨_, hreg _ h1 h2, hf0 s ⟨hs.1, h⟩ u hu, h2,
        h3.imp id fun h3 => Or.inr ⟨?_, ?_, h3.2.2⟩⟩
      · linarith [h3.1]
      · linarith [h3.2.1]
  obtain ⟨q₀, hq₀, hf₀, ht₀, h₀⟩ := hcoord s (Ioo_subset_Icc_self hs) (climb s)
    (abs_le.1 ((abs_climb_lt s).le.trans (by norm_num)))
  obtain ⟨q₁, hq₁, hf₁, ht₁, h₁⟩ := hcoord t (Ioo_subset_Icc_self ht) (stripHeight c)
    (abs_le.1 ((abs_stripHeight_lt_half (by linarith)).le.trans (by norm_num)))
  rw [hf₀, hf₁] at hst
  have hh₀ := abs_le.1 (abs_strandHeight_sub_le hk0 q₀)
  have hh₁ := abs_le.1 (abs_strandHeight_sub_le hk0 q₁)
  rw [← hε] at hh₀ hh₁
  have ht₀' := abs_le.1 ht₀
  have ht₁' := abs_le.1 ht₁
  obtain ⟨hlat, hklat, hle⟩ := hret q₀ hq₀ q₁ hq₁ hst (by linarith [hh₀.1, ht₀'.1])
    (by linarith [hh₁.2, ht₁'.2]) (by linarith [hh₀.2, ht₀'.2, hh₁.1, ht₁'.1])
    (by linarith [ht₀'.1, ht₁'.2, he.2, Real.two_le_pi])
  rcases h₀ with h₀ | ⟨hs3, hl₀, hv₀⟩ | ⟨hs3, hl₀, hv₀⟩
  · exact hklat.not_ge h₀
  · rcases h₁ with h₁ | ⟨-, -, hv₁⟩ | ⟨-, hl₁, -⟩
    · exact hklat.not_ge (hlat ▸ h₁)
    · rw [hv₀, hv₁] at hle
      exact hle.not_gt (mul_lt_mul_of_pos_left (stripHeight_lt_climb hc ⟨hs3, hs.2.le⟩) he.1)
    · linarith
  · rcases h₁ with h₁ | ⟨-, hl₁, -⟩ | ⟨-, -, hv₁⟩
    · exact hklat.not_ge (hlat ▸ h₁)
    · linarith
    · rw [hv₀, hv₁] at hle
      have := mul_lt_mul_of_pos_left (climb_lt_stripHeight hc ⟨hs.1.le, hs3⟩) he.1
      linarith

end FurtherProofs.ContactClass
