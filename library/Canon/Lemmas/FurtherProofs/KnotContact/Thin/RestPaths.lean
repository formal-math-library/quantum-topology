/-
Paths of directions over strands at rest.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BoundaryAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Crossings
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.SinePasses

/-!
# Directions over strands at rest

Over strands at rest a disc of the quadric is near one point of the plane across the circle on each
arc of its boundary.  If of any three of these points the middle one is outside of the line through
the two others, then a half turn of the covector has at most one corner.

## Main results

* `KnotContact.Thin.exists_straight`: half turns of directions have at most one corner.
* `KnotContact.Thin.eventually_crossings`: the arcs on one side of a line cross its direction at
  least as often forwards as backwards.
* `KnotContact.Thin.exists_margin_of_isSineLift`: half turns of discs have at most one corner.
-/

open Real Set Filter Topology

namespace KnotContact.Thin

/-- The changes along the arcs of a boundary that closes up to full turns. -/
theorem exists_int_partialSum {k : ℕ} {a b : Fin (k + 1) → ℝ}
    (h : ∀ i : Fin k, ∃ l : ℤ, b i.castSucc - a i.succ = l * (2 * π)) (i : Fin (k + 1)) :
    ∃ l : ℤ, a i = a 0 + Fin.partialSum (fun j => b j - a j) i.castSucc + l * (2 * π) := by
  induction i using Fin.induction with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨l', hl'⟩ := h i
    refine ⟨l - l', ?_⟩
    rw [← Fin.succ_castSucc, Fin.partialSum_succ]
    push_cast
    linarith

/-- The sum of the changes of a boundary that closes up to full turns. -/
theorem exists_int_sum {k : ℕ} {a b : Fin (k + 1) → ℝ}
    (h : ∀ i : Fin k, ∃ l : ℤ, b i.castSucc - a i.succ = l * (2 * π)) :
    ∃ l : ℤ, ∑ i, (b i - a i) = b (Fin.last k) - a 0 + l * (2 * π) := by
  choose l hl using h
  refine ⟨∑ i, l i, ?_⟩
  rw [Int.cast_sum, Finset.sum_mul, ← Finset.sum_congr rfl fun i _ => hl i, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Fin.sum_univ_castSucc b, Fin.sum_univ_succ a]
  ring

variable {n : ℕ} {y : Fin n → ℂ}

/-- The angle from one direction to another. -/
private theorem im_mul_star_exp (l l' β β' : ℝ) : (l * Complex.exp (β * Complex.I) *
    star (l' * Complex.exp (β' * Complex.I))).im = l * l' * sin (β - β') := by
  rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, mul_mul_mul_comm, ← Complex.exp_add, mul_neg,
    ← sub_eq_add_neg, ← sub_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]

/-- **Half turns over strands at rest.**  Of any three of the points `y i` the middle one is outside
of the line through the two others.  Then a path of directions that makes half a turn has at most
one corner. -/
theorem exists_straight (hy : Function.Injective fun i => (y i).im)
    (hout : ∀ i j l, (y i).im < (y j).im → (y j).im < (y l).im →
      0 < ((y i - y j) * star (y l - y j)).im) :
    ∃ η > 0, ∀ {k : ℕ} (δ : ℤˣ) (c : Fin (k + 1) → Fin n) (β : Fin (k + 2) → ℝ), β 0 = 0 →
      β (Fin.last _) = δ * π → (∀ i : Fin k, ∃ l : ℝ, 0 < l ∧
        y (c i.castSucc) - y (c i.succ) = l * Complex.exp (β i.succ.castSucc * Complex.I)) →
      (∀ φ h : ℝ, η ≤ |sin φ| →
        (∀ i j, i ≠ j → η ≤ |((y i - y j) * Complex.exp (-φ * Complex.I)).im|) →
        (0 < sin φ → 0 ≤ ∑ i, if (y (c i) * Complex.exp (-φ * Complex.I)).im < h then
          ⌊(β i.succ - φ) / (2 * π)⌋ - ⌊(β i.castSucc - φ) / (2 * π)⌋ else 0) ∧
        (sin φ < 0 → (∑ i, if (y (c i) * Complex.exp (-φ * Complex.I)).im < h then 0 else
          ⌊(β i.succ - φ) / (2 * π)⌋ - ⌊(β i.castSucc - φ) / (2 * π)⌋) ≤ 0)) →
      k ≤ 1 ∧ StrictMono (fun i => δ * β i) ∧ ∀ i : Fin k, η ≤ δ * sin (β i.succ.castSucc) := by
  obtain ⟨η₁, hη₁, H⟩ := exists_strictMono_of_crossings hy fun i j l hij hjl hli h0 => by
    have h1 (z w : ℂ) : (z * star w).im = z.im * w.re - z.re * w.im := by
      simp [Complex.mul_im]
      ring
    simp only [h1, Complex.sub_re, Complex.sub_im] at hout h0
    rcases (hy.ne hij).lt_or_gt with h3 | h3 <;> rcases (hy.ne hjl).lt_or_gt with h4 | h4 <;>
      rcases (hy.ne hli).lt_or_gt with h5 | h5 <;> first
        | linarith [hout _ _ _ h3 h4] | linarith [hout _ _ _ h4 h5] | linarith [hout _ _ _ h5 h3]
        | linarith [hout _ _ _ h4 h3] | linarith [hout _ _ _ h5 h4] | linarith [hout _ _ _ h3 h5]
  obtain ⟨η, ⟨hη, hη'⟩, hη0⟩ : ∃ η, (η ≤ η₁ ∧ ∀ i j, i ≠ j → η * ‖y i - y j‖ ≤ |(y i - y j).im|) ∧
      η ∈ Ioi 0 := by
    refine (Eventually.and ?_ self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
    refine ((eventually_le_nhds hη₁).and (eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_imp_distrib_left.2 fun hij => ?_)).filter_mono nhdsWithin_le_nhds
    refine (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_).mono fun _ => le_of_lt
    simpa [sub_eq_zero] using hy.ne hij
  refine ⟨η, hη0, fun {k} δ c β h0 hπ hc hs => ?_⟩
  have H := H c β h0 hc fun φ h h1 h2 => hs φ h (hη.trans h1) fun i j hij => hη.trans (h2 i j hij)
  have hmono : StrictMono fun i => (δ : ℝ) * β i := by
    obtain rfl | rfl := Int.units_eq_one_or δ
    · simpa using H.1 (by simpa using hπ)
    · simpa using (H.2 (by simpa using hπ)).neg
  have hδ : (δ : ℝ) * δ = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hsin (x : ℝ) : sin (δ * x) = δ * sin x := by
    obtain rfl | rfl := Int.units_eq_one_or δ <;> simp
  have hmem (i : Fin k) : δ * β i.succ.castSucc ∈ Ioo 0 π := by
    have h1 := hmono (show 0 < i.succ.castSucc from Fin.castSucc_pos i.succ_pos)
    have h2 := hmono (Fin.castSucc_lt_last i.succ)
    simp only [h0, hπ, mul_zero, ← mul_assoc, hδ, one_mul] at h1 h2
    exact ⟨h1, h2⟩
  refine ⟨?_, hmono, fun i => ?_⟩
  · by_contra! hk
    obtain ⟨i, j, hij⟩ : ∃ i j : Fin k, i.succ = j.castSucc := ⟨⟨0, by omega⟩, ⟨1, hk⟩, rfl⟩
    obtain ⟨l, hl, h1⟩ := hc i
    obtain ⟨l', hl', h2⟩ := hc j
    have h3 : 0 < δ * sin (β j.succ.castSucc - β i.succ.castSucc) := by
      have h3 := hmono (show i.succ.castSucc < j.succ.castSucc by
        rw [Fin.castSucc_lt_castSucc_iff, hij]
        exact j.castSucc_lt_succ)
      rw [← hsin, mul_sub]
      exact sin_pos_of_pos_of_lt_pi (sub_pos.2 h3) (by linarith [(hmem i).1, (hmem j).2])
    have h4 (i : Fin k) := sin_pos_of_mem_Ioo (hmem i)
    simp only [hsin] at h4
    have h5 := congrArg Complex.im h1
    have h6 := congrArg Complex.im h2
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Complex.sub_im] at h5 h6
    rw [← hij] at h2 h6
    have h7 := mul_pos hl hl'
    obtain rfl | rfl := Int.units_eq_one_or δ
    · simp only [Units.val_one, Int.cast_one, one_mul] at h3 h4
      have h8 := hout (c j.succ) (c i.succ) (c i.castSucc) (by nlinarith [h4 j])
        (by nlinarith [h4 i])
      rw [← neg_sub, h2, h1, neg_mul, Complex.neg_im, im_mul_star_exp] at h8
      nlinarith
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        neg_pos] at h3 h4
      have h8 := hout (c i.castSucc) (c i.succ) (c j.succ) (by nlinarith [h4 i])
        (by nlinarith [h4 j])
      rw [← neg_sub (y (c i.succ)) (y (c j.succ)), h2, h1, star_neg, mul_neg, Complex.neg_im,
        im_mul_star_exp, ← neg_sub, sin_neg] at h8
      nlinarith
  · obtain ⟨l, hl, h1⟩ := hc i
    have h2 : 0 < δ * sin (β i.succ.castSucc) := hsin _ ▸ sin_pos_of_mem_Ioo (hmem i)
    have h3 := hη' (c i.castSucc) (c i.succ) fun h4 => by
      rw [h4, sub_self] at h1
      exact (mul_ne_zero (Complex.ofReal_ne_zero.2 hl.ne') (Complex.exp_ne_zero _)) h1.symm
    rw [h1, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hl.le, abs_mul, abs_of_pos hl,
      mul_comm, mul_le_mul_iff_right₀ hl] at h3
    rwa [← abs_of_pos h2, abs_mul, show |(δ : ℝ)| = 1 by
      obtain rfl | rfl := Int.units_eq_one_or δ <;> simp, one_mul]

/-- A gap between numbers that are apart. -/
private theorem exists_gap {H : Fin n → ℝ} {M η : ℝ} (hη : 0 < η) (hM : 0 ≤ M) (hH : ∀ i, |H i| ≤ M)
    (hsep : ∀ i j, i ≠ j → η ≤ |H i - H j|) (h : ℝ) :
    ∃ g, |g| ≤ M + η ∧ ∀ i, if H i < h then H i + η / 2 ≤ g else g + η / 2 ≤ H i := by
  rcases (Finset.univ.filter fun i => H i < h).eq_empty_or_nonempty with h0 | h0
  · refine ⟨-(M + η), by rw [abs_neg, abs_of_pos (by linarith)], fun i => ?_⟩
    have h1 : ¬H i < h := Finset.filter_eq_empty_iff.1 h0 (Finset.mem_univ i)
    rw [if_neg h1]
    linarith [(abs_le.1 (hH i)).1]
  · obtain ⟨j, hj, hj'⟩ := Finset.exists_max_image _ H h0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    have h1 := abs_le.1 (hH j)
    refine ⟨H j + η / 2, abs_le.2 ⟨by linarith, by linarith⟩, fun i => ?_⟩
    split_ifs with hi
    · linarith [hj' i hi]
    · have h2 := hsep i j fun h2 => hi (h2 ▸ hj)
      rw [abs_of_nonneg (by linarith)] at h2
      linarith

/-- The inverse of the hyperbolic sine increases by at least half of the difference. -/
private theorem arsinh_add_le {a b d : ℝ} (ha : |a| ≤ 3 / 2) (hb : |b| ≤ 3 / 2) (hd : 0 ≤ d)
    (h : a + d ≤ b) : arsinh a + d / 2 ≤ arsinh b := by
  have h1 := (convex_Icc (-(3 / 2) : ℝ) (3 / 2)).mul_sub_le_image_sub_of_le_deriv (f := arsinh)
    (C := 1 / 2) continuous_arsinh.continuousOn differentiable_arsinh.differentiableOn
    (fun x hx => by
      rw [(hasDerivAt_arsinh x).deriv, one_div]
      have h2 := interior_subset hx
      refine inv_anti₀ (by positivity) (Real.sqrt_le_iff.2 ⟨zero_le_two, ?_⟩)
      nlinarith [h2.1, h2.2]) a (abs_le.1 ha) b (abs_le.1 hb) (by linarith)
  linarith

/-- The height of a path of which the sine is taken, where its angle is known. -/
private theorem abs_im_sub_arsinh_le {x W : ℂ} {φ φ₀ ε D : ℝ} {m : ℤ} (hε : 0 ≤ ε)
    (hW : ε * ‖W‖ ≤ 1) (h : ‖x - (φ + arsinh ((1 + ε * W) * Complex.exp (-φ * Complex.I)).im *
      Complex.I)‖ ≤ D) (hx : x.re = φ₀ + 2 * π * m) :
    |x.im - arsinh (-sin φ₀ + ε * (W * Complex.exp (-φ₀ * Complex.I)).im)| ≤ 3 * D := by
  have h1 := (Complex.abs_re_le_norm _).trans h
  have h2 := (Complex.abs_im_le_norm _).trans h
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.I_re, mul_zero, add_zero] at h1
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
    Complex.I_im, mul_one, zero_add] at h2
  have h3 : Complex.exp (-φ₀ * Complex.I) = Complex.exp (-x.re * Complex.I) := by
    rw [Complex.exp_eq_exp_iff_exists_int, hx]
    exact ⟨m, by push_cast; ring⟩
  have h4 : ‖Complex.exp (-φ * Complex.I) - Complex.exp (-x.re * Complex.I)‖ ≤ D := by
    rw [show Complex.exp (-φ * Complex.I) = Complex.exp ((-x.re : ℝ) * Complex.I) *
      Complex.exp (Complex.I * (x.re - φ : ℝ)) by
        rw [← Complex.exp_add]; push_cast; ring_nf, ← Complex.ofReal_neg, ← mul_sub_one, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans h1
  have h5 : -sin φ₀ + ε * (W * Complex.exp (-φ₀ * Complex.I)).im =
      ((1 + ε * W) * Complex.exp (-x.re * Complex.I)).im := by
    rw [← h3, add_mul, one_mul, mul_assoc, Complex.add_im, Complex.im_ofReal_mul,
      ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im, sin_neg]
  have h6 := Complex.abs_im_le_norm ((1 + ε * W) *
    (Complex.exp (-φ * Complex.I) - Complex.exp (-x.re * Complex.I)))
  rw [mul_sub, Complex.sub_im, ← mul_sub, norm_mul] at h6
  have h7 : ‖(1 + ε * W : ℂ)‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_of_nonneg hε]
    linarith
  have h8 := mul_le_mul h7 h4 (norm_nonneg _) zero_le_two
  rw [h5]
  refine (abs_sub_le _ _ _).trans ((add_le_add h2 ((abs_arsinh_sub_le _ _).trans
    (h6.trans h8))).trans_eq ?_)
  ring

/-- **The arcs on one side of a line.**  The function `Z` on the half plane is the sine of a path
`Λ`, of which the arc `e i` belongs to a point near `y (c i)` in the plane across the circle.  On
the other arcs the path is real. -/
theorem eventually_crossings {η C : ℝ} (hη : 0 < η) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {Z : ℂ → ℂ} {k : ℕ} {t : Fin k → ℝ} {Λ : ℝ → ℂ} {a b : Fin (k + 1) → ℂ},
      IsSineLift Z t Λ a b → ∀ {l : ℕ} {e : Fin l → Fin (k + 1)}, Function.Injective e →
      ∀ c : Fin l → Fin n,
      (∀ i, ∀ s ∈ cutArc t (e i), ∃ (φ : ℝ) (W : ℂ), ‖W - y (c i)‖ ≤ η / 4 ∧
        ‖Λ s - (φ + arsinh ((1 + ε * W) * Complex.exp (-φ * Complex.I)).im * Complex.I)‖ ≤
          C * ε ^ 2) →
      (∀ i, |(a (e i)).im - arsinh (-sin (a (e i)).re)| ≤ C * ε ∧
        |(b (e i)).im - arsinh (-sin (b (e i)).re)| ≤ C * ε) →
      (∀ i ∉ range e, (a i).im = 0 ∧ (b i).im = 0 ∧ ∀ s ∈ cutArc t i, (Λ s).im = 0) →
      ∀ φ h : ℝ, η ≤ |sin φ| →
      (∀ i j, i ≠ j → η ≤ |((y i - y j) * Complex.exp (-φ * Complex.I)).im|) →
      (∀ i, sin ((a i).re - φ) ≠ 0 ∧ sin ((b i).re - φ) ≠ 0) →
      (0 < sin φ → 0 ≤ ∑ i, if (y (c i) * Complex.exp (-φ * Complex.I)).im < h then
        ⌊((b (e i)).re - φ) / (2 * π)⌋ - ⌊((a (e i)).re - φ) / (2 * π)⌋ else 0) ∧
      (sin φ < 0 → (∑ i, if (y (c i) * Complex.exp (-φ * Complex.I)).im < h then 0 else
        ⌊((b (e i)).re - φ) / (2 * π)⌋ - ⌊((a (e i)).re - φ) / (2 * π)⌋) ≤ 0) := by
  classical
  obtain ⟨M, hM0, hM⟩ : ∃ M ≥ 0, ∀ i, ‖y i‖ ≤ M :=
    ⟨∑ i, ‖y i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun i =>
      Finset.single_le_sum (f := fun i => ‖y i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)⟩
  have hlim (f : ℝ → ℝ) (hf : Continuous f) (h0 : f 0 = 0) {δ : ℝ} (hδ : 0 < δ) :
      ∀ᶠ ε in 𝓝[>] 0, f ε < δ :=
    nhdsWithin_le_nhds (hf.continuousAt.eventually_lt_const (by rwa [h0]))
  filter_upwards [self_mem_nhdsWithin,
    hlim (fun ε => ε * (M + η)) (by fun_prop) (by simp) one_half_pos,
    hlim (fun ε => C * ε) (by fun_prop) (by simp) (show 0 < η / 24 by positivity),
    hlim (fun ε => 2 * (ε * (M + η)) + (1 + 3 * ε) * |C| * ε) (by fun_prop) (by simp)
      (arsinh_pos_iff.2 hη)]
    with ε (hε : 0 < ε) h1 h2 h3 Z k t Λ a b hZ l e he c hΛ hab hreal φ h hφ hsep hne
  have him (φ : ℝ) (w : ℂ) : |(w * Complex.exp (-φ * Complex.I)).im| ≤ ‖w‖ := by
    refine (Complex.abs_im_le_norm _).trans_eq ?_
    rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
  set H : Fin n → ℝ := fun i => (y i * Complex.exp (-φ * Complex.I)).im with hH
  obtain ⟨g, hg, hg'⟩ := exists_gap (H := H) hη hM0 (fun i => (him φ _).trans (hM i))
    (fun i j hij => by
      rw [hH, ← Complex.sub_im, ← sub_mul]
      exact hsep i j hij) h
  have hg1 : |ε * g| ≤ ε * (M + η) := by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left hg hε.le
  set p : ℂ := φ + arsinh (-sin φ + ε * g) * Complex.I
  have hp : p.re = φ ∧ p.im = arsinh (-sin φ + ε * g) := by simp [p]
  have hW {i : Fin l} {W : ℂ} (hW : ‖W - y (c i)‖ ≤ η / 4) : ε * ‖W‖ ≤ ε * (M + η) := by
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    linarith [norm_le_norm_add_norm_sub' W (y (c i)), hM (c i)]
  have hsin {x : ℝ} {m : ℤ} (hx : x = π - p.re + 2 * π * m) : sin x = sin φ := by
    rw [hx, hp.1, mul_comm (2 * π), sin_add_int_mul_two_pi, sin_pi_sub]
  -- the passes over `p`
  have hpass : ∀ i, ∀ s ∈ cutArc t (e i), ∀ m : ℤ, (Λ s).re = p.re + 2 * π * m →
      if H (c i) < h then (Λ s).im < p.im else p.im < (Λ s).im := fun i s hs m hm => by
    obtain ⟨φ', W, hW', h5⟩ := hΛ i s hs
    have h6 := abs_le.1 (abs_im_sub_arsinh_le hε.le (by linarith [hW hW']) h5 (hp.1 ▸ hm))
    have h7 := abs_le.1 ((him φ (W - y (c i))).trans hW')
    rw [sub_mul, Complex.sub_im] at h7
    have h8 := hg' (c i)
    have h9 : |-sin φ + ε * g| ≤ 3 / 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      linarith [abs_sin_le_one φ]
    have h10 : |-sin φ + ε * (W * Complex.exp (-φ * Complex.I)).im| ≤ 3 / 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_pos hε]
      linarith [abs_sin_le_one φ, hW hW', mul_le_mul_of_nonneg_left (him φ W) hε.le]
    rw [hp.2]
    have h11 : 3 * (C * ε ^ 2) < ε * (η / 4) / 2 := by nlinarith
    split_ifs at h8 ⊢
    · have := arsinh_add_le h10 h9 (d := ε * (η / 4)) (by positivity) (by nlinarith)
      linarith
    · have := arsinh_add_le h9 h10 (d := ε * (η / 4)) (by positivity) (by nlinarith)
      linarith
  -- the passes over its mirror image
  have hmir : ∀ x : ℂ, x.im = 0 ∨ |x.im + arsinh (sin φ)| ≤ ε * (M + η) + (1 + 3 * ε) * |C| * ε →
      (0 < sin φ → x.im < -p.im) ∧ (sin φ < 0 → -p.im < x.im) := fun x hx => by
    have h4 := abs_le.1 (((abs_arsinh_sub_le (-sin φ + ε * g) (-sin φ)).trans_eq
      (by rw [add_sub_cancel_left])).trans hg1)
    rw [← hp.2, arsinh_neg, sub_neg_eq_add] at h4
    have h5 := arsinh_pos_iff.2 hη
    have h6 : 0 ≤ ε * (M + η) ∧ 0 ≤ (1 + 3 * ε) * |C| * ε := ⟨by positivity, by positivity⟩
    rw [abs_le] at hx
    refine ⟨fun h7 => ?_, fun h7 => ?_⟩
    · rw [abs_of_pos h7] at hφ
      have h8 := arsinh_le_arsinh.2 hφ
      rcases hx with hx | hx <;> linarith
    · rw [abs_of_neg h7] at hφ
      have h8 := arsinh_le_arsinh.2 hφ
      rw [arsinh_neg] at h8
      rcases hx with hx | hx <;> linarith
  have hpass' : ∀ i, ∀ s ∈ cutArc t (e i), ∀ m : ℤ, (Λ s).re = π - p.re + 2 * π * m →
      |(Λ s).im + arsinh (sin φ)| ≤ ε * (M + η) + (1 + 3 * ε) * |C| * ε := fun i s hs m hm => by
    obtain ⟨φ', W, hW', h5⟩ := hΛ i s hs
    have h6 := abs_im_sub_arsinh_le (φ₀ := π - φ) hε.le (by linarith [hW hW']) h5 (hp.1 ▸ hm)
    rw [sin_pi_sub] at h6
    have h7 := (abs_arsinh_sub_le (-sin φ + ε * (W * Complex.exp (-(π - φ : ℝ) * Complex.I)).im)
      (-sin φ)).trans_eq (by rw [add_sub_cancel_left, abs_mul, abs_of_pos hε])
    have h8 := abs_sub_le _ _ _ |>.trans (add_le_add h6 h7)
    rw [arsinh_neg, sub_neg_eq_add] at h8
    have h9 : C * ε ^ 2 ≤ |C| * ε ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ε)
    have h10 : 0 ≤ |C| * ε := by positivity
    nlinarith [hW hW', mul_le_mul_of_nonneg_left (him (π - φ : ℝ) W) hε.le]
  have hend : ∀ x : ℂ, |x.im - arsinh (-sin x.re)| ≤ C * ε → ∀ m : ℤ, x.re = π - p.re + 2 * π * m →
      |x.im + arsinh (sin φ)| ≤ ε * (M + η) + (1 + 3 * ε) * |C| * ε := fun x hx m hm => by
    rw [hsin hm, arsinh_neg, sub_neg_eq_add] at hx
    refine hx.trans ?_
    have h4 : 0 ≤ |C| * ε := by positivity
    have h5 : C * ε ≤ |C| * ε := mul_le_mul_of_nonneg_right (le_abs_self C) hε.le
    nlinarith
  have hne' : ∀ x : ℂ, sin (x.re - φ) ≠ 0 → ∀ m : ℤ, x.re ≠ p.re + 2 * π * m := fun x hx m hm => by
    refine hx (sin_eq_zero_iff.2 ⟨2 * m, ?_⟩)
    rw [hm, hp.1]
    push_cast
    ring
  have hm : ∀ s, (∀ i, s ≠ t i) → ∀ m : ℤ, (Λ s).re = π - p.re + 2 * π * m →
      (0 < sin φ → (Λ s).im < -p.im) ∧ (sin φ < 0 → -p.im < (Λ s).im) := fun s hs m hm => by
    obtain ⟨i, hi⟩ := exists_mem_cutArc hZ.strictMono hs
    by_cases h4 : i ∈ range e
    · obtain ⟨j, rfl⟩ := h4
      exact hmir _ (.inr (hpass' j s hi m hm))
    · exact hmir _ (.inl ((hreal i h4).2.2 s hi))
  have hend' : ∀ i, (∀ m : ℤ, (a i).re = π - p.re + 2 * π * m → (0 < sin φ → (a i).im < -p.im) ∧
      (sin φ < 0 → -p.im < (a i).im)) ∧ ∀ m : ℤ, (b i).re = π - p.re + 2 * π * m →
        (0 < sin φ → (b i).im < -p.im) ∧ (sin φ < 0 → -p.im < (b i).im) := fun i => by
    by_cases h4 : i ∈ range e
    · obtain ⟨j, rfl⟩ := h4
      exact ⟨fun m hm => hmir _ (.inr (hend _ (hab j).1 m hm)),
        fun m hm => hmir _ (.inr (hend _ (hab j).2 m hm))⟩
    · exact ⟨fun _ _ => hmir _ (.inl (hreal i h4).1), fun _ _ => hmir _ (.inl (hreal i h4).2.1)⟩
  have hp0 : (0 < sin φ → p.im < 0) ∧ (sin φ < 0 → 0 < p.im) := by
    simpa using hmir 0 (.inl rfl)
  constructor
  · intro h4
    obtain ⟨N, hN, -⟩ := hZ.exists_sum_floor (p := p) (fun i => decide (∃ j, e j = i ∧ H (c j) < h))
      (fun i s hs m h5 => by
        by_cases h6 : i ∈ range e
        · obtain ⟨j, rfl⟩ := h6
          simpa [he.eq_iff] using hpass j s hs m h5
        · rw [if_neg (by simpa using fun j hj => absurd ⟨j, hj⟩ h6), (hreal i h6).2.2 s hs]
          exact hp0.1 h4)
      (fun s hs m h5 => (hm s hs m h5).1 h4)
      (fun i m => ⟨hne' _ (hne i).1 m, fun hm => ((hend' i).1 m hm).1 h4⟩)
      fun i m => ⟨hne' _ (hne i).2 m, fun hm => ((hend' i).2 m hm).1 h4⟩
    rw [hp.1] at hN
    exact N.cast_nonneg.trans_eq (hN.symm.trans (Fintype.sum_of_injective e he _ _
      (fun i hi => by rw [if_neg (by simpa using fun j hj => absurd ⟨j, hj⟩ hi)])
      fun j => by simp [he.eq_iff, hH]).symm)
  · intro h4
    obtain ⟨N, hN, -⟩ := hZ.exists_sum_floor_above (p := p)
      (fun i => decide (∀ j, e j = i → H (c j) < h))
      (fun i s hs m h5 => by
        by_cases h6 : i ∈ range e
        · obtain ⟨j, rfl⟩ := h6
          simpa [he.eq_iff] using hpass j s hs m h5
        · rw [if_pos (by simpa using fun j hj => absurd ⟨j, hj⟩ h6), (hreal i h6).2.2 s hs]
          exact hp0.2 h4)
      (fun s hs m h5 => (hm s hs m h5).2 h4)
      (fun i m => ⟨hne' _ (hne i).1 m, fun hm => ((hend' i).1 m hm).2 h4⟩)
      fun i m => ⟨hne' _ (hne i).2 m, fun hm => ((hend' i).2 m hm).2 h4⟩
    rw [hp.1] at hN
    exact ((Fintype.sum_of_injective e he _ _
      (fun i hi => by rw [if_pos (by simpa using fun j hj => absurd ⟨j, hj⟩ hi)])
      fun j => by simp [he.eq_iff, hH]).trans hN).trans_le (by simp)

/-- Quotients by `2 * π` of near numbers. -/
private theorem floor_eq_of_abs_sub_lt {x x' : ℝ} (h : |x - x'| < |sin x|) :
    ⌊x / (2 * π)⌋ = ⌊x' / (2 * π)⌋ := by
  have h0 := two_pi_pos
  have h1 (l : ℤ) : |sin x| ≤ |x - 2 * π * l| := by
    rw [← sin_sub_int_mul_two_pi x l, mul_comm (l : ℝ)]
    exact abs_sin_le_abs
  have h2 := Int.floor_le (x / (2 * π))
  have h3 := Int.lt_floor_add_one (x / (2 * π))
  rw [le_div_iff₀' h0] at h2
  rw [div_lt_iff₀' h0] at h3
  have h4 := (h1 _).trans_eq (abs_of_nonneg (sub_nonneg.2 h2))
  have h5 := h1 (⌊x / (2 * π)⌋ + 1)
  push_cast at h5
  replace h5 := h5.trans_eq (abs_of_nonpos (sub_nonpos.2 h3.le))
  rw [eq_comm, Int.floor_eq_iff, le_div_iff₀' h0, div_lt_iff₀' h0]
  rw [abs_lt] at h
  constructor <;> linarith

/-- **Half turns of discs over strands at rest have at most one corner.**  The function `Z` on the
half plane is the sine of a path `Λ`, of which the arc `e i` belongs to points near `y (c i)` in the
plane across the circle; on the other arcs it is real, with ends near `0`.  The path makes about
half a turn from the small angle `ψ`, and at the corners it has the directions from one of these
points to the next one. -/
theorem exists_margin_of_isSineLift (hy : Function.Injective fun i => (y i).im)
    (hout : ∀ i j l, (y i).im < (y j).im → (y j).im < (y l).im →
      0 < ((y i - y j) * star (y l - y j)).im) :
    ∃ η > 0, ∀ C : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {Z : ℂ → ℂ} {l : ℕ} {t : Fin l → ℝ} {Λ : ℝ → ℂ} {a b : Fin (l + 1) → ℂ},
      IsSineLift Z t Λ a b → ∀ {k : ℕ} {e : Fin (k + 1) → Fin (l + 1)}, Function.Injective e →
      ∀ (c : Fin (k + 1) → Fin n) (δ : ℤˣ) (ψ : ℝ), |ψ| ≤ η →
      (∀ i, ∀ s ∈ cutArc t (e i), ∃ (φ : ℝ) (W : ℂ), ‖W - y (c i)‖ ≤ η ∧
        ‖Λ s - (φ + arsinh ((1 + ε * W) * Complex.exp (-φ * Complex.I)).im * Complex.I)‖ ≤
          C * ε ^ 2) →
      (∀ i, |(a (e i)).im - arsinh (-sin (a (e i)).re)| ≤ C * ε ∧
        |(b (e i)).im - arsinh (-sin (b (e i)).re)| ≤ C * ε) →
      (∀ i ∉ range e, ((a i).im = 0 ∧ |(a i).re| ≤ η) ∧ ((b i).im = 0 ∧ |(b i).re| ≤ η) ∧
        ∀ s ∈ cutArc t i, (Λ s).im = 0) →
      (∃ l : ℤ, (a (e 0)).re - ψ = l * (2 * π)) →
      |ψ + ∑ i, ((b (e i)).re - (a (e i)).re) - δ * π| ≤ η →
      (∀ i : Fin k, ∃ l : ℤ, (b (e i.castSucc)).re - (a (e i.succ)).re = l * (2 * π)) →
      (∀ i : Fin k, ∃ l : ℝ, 0 < l ∧
        y (c i.castSucc) - y (c i.succ) = l * Complex.exp ((a (e i.succ)).re * Complex.I)) →
      k ≤ 1 ∧ (∀ i : Fin k, 0 < δ * sin (a (e i.succ)).re) ∧
        ∀ i, 0 < δ * ((b (e i)).re - (a (e i)).re) := by
  obtain ⟨η, hη, H⟩ := exists_straight hy hout
  refine ⟨min (η / 4) 1, lt_min (by positivity) one_pos, fun C => ?_⟩
  filter_upwards [eventually_crossings (y := y) (C := C) hη]
    with ε H' Z l t Λ a b hZ k e he c δ ψ hψ hΛ hab hreal ha hsum hclose hcorner
  have H' := H' hZ he c (fun i s hs => by
    obtain ⟨φ, W, h1, h2⟩ := hΛ i s hs
    exact ⟨φ, W, h1.trans (min_le_left _ _), h2⟩) hab
      fun i hi => ⟨(hreal i hi).1.1, (hreal i hi).2.1.1, (hreal i hi).2.2⟩
  simp only [le_min_iff] at hψ hsum hreal
  -- the angle counted along the path
  set S := Fin.partialSum fun i => (b (e i)).re - (a (e i)).re with hS
  have hS1 : S (Fin.last _) = ∑ i, ((b (e i)).re - (a (e i)).re) := by
    rw [hS, Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp), List.sum_ofFn]
  rw [← hS1] at hsum
  have hper (i : Fin (k + 1)) : ∃ l : ℤ, (a (e i)).re = ψ + S i.castSucc + l * (2 * π) := by
    obtain ⟨l, hl⟩ := exists_int_partialSum (a := fun i => (a (e i)).re)
      (b := fun i => (b (e i)).re) hclose i
    obtain ⟨l', hl'⟩ := ha
    refine ⟨l + l', ?_⟩
    push_cast
    linarith
  set β : Fin (k + 2) → ℝ := fun v => if v = 0 then 0 else if v = Fin.last _ then δ * π else ψ + S v
  have h0 : β 0 = 0 := if_pos rfl
  have hπ : β (Fin.last _) = δ * π := by simp [β]
  have hβ (i : Fin k) : β i.succ.castSucc = ψ + S i.succ.castSucc := by simp [β]
  have hcorner (i : Fin k) : ∃ l : ℝ, 0 < l ∧
      y (c i.castSucc) - y (c i.succ) = l * Complex.exp (β i.succ.castSucc * Complex.I) := by
    obtain ⟨l, hl, h1⟩ := hcorner i
    obtain ⟨l', hl'⟩ := hper i.succ
    refine ⟨l, hl, h1.trans (congrArg _ (Complex.exp_eq_exp_iff_exists_int.2 ⟨l', ?_⟩))⟩
    rw [hβ, hl']
    push_cast
    ring
  obtain ⟨hk, hmono, hsin⟩ := H δ c β h0 hπ hcorner fun φ h hφ hsep => by
    have h1 (v : Fin (k + 2)) : |β v - φ - (ψ + S v - φ)| < |sin (β v - φ)| := by
      induction v using Fin.cases with
      | zero =>
        rw [h0, hS, Fin.partialSum_zero, add_zero, sub_sub_sub_cancel_right, zero_sub, zero_sub,
          sin_neg, abs_neg, abs_neg]
        linarith
      | succ v =>
        induction v using Fin.lastCases with
        | last =>
          have h1 : |sin (δ * π - φ)| = |sin φ| := by
            obtain rfl | rfl := Int.units_eq_one_or δ
            · simp
            · rw [← abs_neg, ← sin_neg]
              simp [sin_add_pi]
          rw [Fin.succ_last, hπ, h1, sub_sub_sub_cancel_right, abs_sub_comm]
          linarith
        | cast i =>
          obtain ⟨l, hl, h1⟩ := hcorner i
          rw [Fin.succ_castSucc, ← hβ, sub_self, abs_zero, abs_pos]
          intro h2
          have h3 := hsep (c i.castSucc) (c i.succ) fun h3 => by
            rw [h3, sub_self] at h1
            exact (mul_ne_zero (Complex.ofReal_ne_zero.2 hl.ne') (Complex.exp_ne_zero _)) h1.symm
          rw [h1, mul_assoc, ← Complex.exp_add, ← add_mul, ← sub_eq_add_neg, ← Complex.ofReal_sub,
            Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, h2, mul_zero, abs_zero] at h3
          exact h3.not_gt hη
    have h2 (v : Fin (k + 2)) : sin (ψ + S v - φ) ≠ 0 := fun h2 => by
      have h3 := h1 v
      have h4 := abs_sin_sub_sin_le (β v - φ) (ψ + S v - φ)
      rw [h2, sub_zero] at h4
      exact (h4.trans_lt h3).false
    have h3 (v : Fin (k + 2)) {x : ℝ} {l : ℤ} (hx : x = ψ + S v + l * (2 * π)) :
        sin (x - φ) ≠ 0 ∧ ⌊(x - φ) / (2 * π)⌋ = ⌊(β v - φ) / (2 * π)⌋ + l := by
      rw [hx, add_sub_right_comm]
      refine ⟨by rw [sin_add_int_mul_two_pi]; exact h2 v, ?_⟩
      rw [add_div, mul_div_cancel_right₀ _ two_pi_pos.ne', Int.floor_add_intCast,
        floor_eq_of_abs_sub_lt (h1 v)]
    choose l hl using hper
    have hl' (i : Fin (k + 1)) : (b (e i)).re = ψ + S i.succ + l i * (2 * π) := by
      rw [hS, Fin.partialSum_succ, ← hS]
      linarith [hl i]
    have h5 {x : ℝ} (hx : |x| ≤ η / 4) : sin (x - φ) ≠ 0 := fun h5 => by
      have h6 := abs_sin_sub_sin_le (x - φ) (-φ)
      rw [h5, sin_neg, zero_sub, neg_neg, sub_neg_eq_add, sub_add_cancel] at h6
      linarith
    have h4 := H' φ h hφ hsep fun i => by
      by_cases hi : i ∈ range e
      · obtain ⟨j, rfl⟩ := hi
        exact ⟨(h3 _ (hl j)).1, (h3 _ (hl' j)).1⟩
      · exact ⟨h5 (hreal i hi).1.2.1, h5 (hreal i hi).2.1.2.1⟩
    simpa only [(h3 _ (hl _)).2, (h3 _ (hl' _)).2, add_sub_add_right_eq_sub] using h4
  refine ⟨hk, fun i => ?_, fun i => ?_⟩
  · obtain ⟨l, hl⟩ := hper i.succ
    rw [hl, sin_add_int_mul_two_pi, ← hβ]
    exact hη.trans_le (hsin i)
  have hδ (x : ℝ) : |δ * x| = |x| ∧ δ * (δ * x) = x ∧ sin (δ * x) = δ * sin x := by
    obtain rfl | rfl := Int.units_eq_one_or δ <;> simp
  have h1 : δ * ((b (e i)).re - (a (e i)).re) =
      δ * (ψ + S i.succ) - δ * (ψ + S i.castSucc) := by
    rw [← mul_sub, hS, Fin.partialSum_succ]
    ring
  have h2 : δ * (ψ + S 0) ≤ |ψ| := by
    rw [hS, Fin.partialSum_zero, add_zero, ← (hδ ψ).1]
    exact le_abs_self _
  have h3 : π - |ψ + S (Fin.last _) - δ * π| ≤ δ * (ψ + S (Fin.last _)) := by
    have h3 := neg_abs_le (δ * (ψ + S (Fin.last _) - δ * π))
    rw [(hδ _).1, mul_sub, (hδ π).2.1] at h3
    linarith
  have h4 (j : Fin k) : δ * β j.succ.castSucc ∈ Icc η (π - η) := by
    have h4 := hmono (show 0 < j.succ.castSucc from Fin.castSucc_pos j.succ_pos)
    have h5 := hmono (Fin.castSucc_lt_last j.succ)
    simp only [h0, hπ, mul_zero, (hδ π).2.1] at h4 h5
    have h6 := hsin j
    rw [← (hδ _).2.2] at h6
    have h7 := sin_le (sub_nonneg.2 h5.le)
    rw [sin_pi_sub] at h7
    exact ⟨h6.trans (sin_le h4.le), by linarith⟩
  rw [h1, sub_pos]
  have h5 : (∃ j : Fin k, i.succ = j.succ.castSucc) ∨ i.succ = Fin.last _ :=
    (Fin.eq_castSucc_or_eq_last i).imp (fun ⟨j, hj⟩ => ⟨j, by rw [hj, Fin.succ_castSucc]⟩)
      fun hj => by rw [hj, Fin.succ_last]
  have h6 : i.castSucc = 0 ∨ ∃ j : Fin k, i.castSucc = j.succ.castSucc :=
    (Fin.eq_zero_or_eq_succ i).imp (fun hj => by rw [hj, Fin.castSucc_zero])
      fun ⟨j, hj⟩ => ⟨j, by rw [hj]⟩
  have h7 := hmono i.castSucc_lt_succ
  obtain ⟨j, hj⟩ | hj := h5 <;> obtain hi | ⟨j', hi⟩ := h6 <;> rw [hi, hj] at h7 ⊢
  · have h8 := (h4 j).1
    rw [hβ] at h8
    linarith
  · simpa only [hβ] using h7
  · linarith [pi_gt_three]
  · have h8 := (h4 j').2
    rw [hβ] at h8
    linarith

end KnotContact.Thin
