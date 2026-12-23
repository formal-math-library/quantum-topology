import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.Crossings

/-!
# The symmetric half twist

At points symmetric to zero, two neighbours on the left and their mirror images change places at
the same time.  This motion stays symmetric and represents a product of two generators.

## Main results

* `SeidelSmith.exists_symmetric_isBraidLoop`.
-/

open Set Function SymplecticKhovanov Braid UnorderedConfigurationSpace
open scoped ContDiff ComplexConjugate

namespace SeidelSmith

section Turns

variable {m : ℕ} {t : Fin m → ℝ} {τ : Fin m → Fin m} {θ : Fin m → ℝ}

/-- Each of the points `t` turns clockwise by its angle about the midpoint between itself and its
partner, which is given by `τ`. -/
private noncomputable def turnPoints (t : Fin m → ℝ) (τ : Fin m → Fin m) (θ : Fin m → ℝ)
    (k : Fin m) : ℂ :=
  (((t k + t (τ k)) / 2 + (t k - t (τ k)) / 2 * Real.cos (θ k) : ℝ) : ℂ) -
    (((t k - t (τ k)) / 2 * Real.sin (θ k) : ℝ) : ℂ) * Complex.I

private theorem turnPoints_re (k : Fin m) : (turnPoints t τ θ k).re =
    (t k + t (τ k)) / 2 + (t k - t (τ k)) / 2 * Real.cos (θ k) := by
  rw [turnPoints, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    sub_zero]

private theorem turnPoints_im (k : Fin m) : (turnPoints t τ θ k).im =
    -((t k - t (τ k)) / 2 * Real.sin (θ k)) := by
  rw [turnPoints, Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
    zero_sub]

/-- Points in different pairs keep their order. -/
private theorem turnPoints_re_lt (ht : StrictMono t) {k l : Fin m} (h1 : k < l) (h2 : k < τ l)
    (h3 : τ k < l) (h4 : τ k < τ l) : (turnPoints t τ θ k).re < (turnPoints t τ θ l).re := by
  have key : ∀ {x y c : ℝ}, -1 ≤ c → c ≤ 1 → min x y ≤ (x + y) / 2 + (x - y) / 2 * c ∧
      (x + y) / 2 + (x - y) / 2 * c ≤ max x y := by
    intro x y c h h'
    rcases le_total x y with h'' | h''
    · rw [min_eq_left h'', max_eq_right h'']
      constructor <;> nlinarith
    · rw [min_eq_right h'', max_eq_left h'']
      constructor <;> nlinarith
  rw [turnPoints_re, turnPoints_re]
  refine (key (Real.neg_one_le_cos _) (Real.cos_le_one _)).2.trans_lt
    (lt_of_lt_of_le ?_ (key (Real.neg_one_le_cos _) (Real.cos_le_one _)).1)
  exact max_lt (lt_min (ht h1) (ht h2)) (lt_min (ht h3) (ht h4))

/-- The points stay distinct. -/
private theorem turnPoints_injective (ht : StrictMono t) (hθ : ∀ k, θ (τ k) = θ k)
    (hτ : ∀ k, τ (τ k) = k) (h : ∀ k l, k < l → τ k ≠ l → k < τ l ∧ τ k < l ∧ τ k < τ l) :
    Injective (turnPoints t τ θ) := by
  have key : ∀ k l, k < l → turnPoints t τ θ k ≠ turnPoints t τ θ l := by
    intro k l hkl e
    by_cases hl : τ k = l
    · subst hl
      have h1 := congrArg Complex.re e
      have h2 := congrArg Complex.im e
      simp only [turnPoints_re, turnPoints_im, hτ, hθ] at h1 h2
      have h3 : t k - t (τ k) ≠ 0 := (sub_neg.2 (ht hkl)).ne
      have h4 : (t k - t (τ k)) * Real.cos (θ k) = 0 := by linarith
      have h5 : (t k - t (τ k)) * Real.sin (θ k) = 0 := by linarith
      have h6 := Real.sin_sq_add_cos_sq (θ k)
      rw [(mul_eq_zero.1 h4).resolve_left h3, (mul_eq_zero.1 h5).resolve_left h3] at h6
      norm_num at h6
    · obtain ⟨h1, h2, h3⟩ := h k l hkl hl
      exact (turnPoints_re_lt ht hkl h1 h2 h3).ne (congrArg Complex.re e)
  intro k l e
  rcases lt_trichotomy k l with hkl | hkl | hkl
  · exact (key k l hkl e).elim
  · exact hkl
  · exact (key l k hkl e.symm).elim

/-- The sum of the points does not change. -/
private theorem sum_turnPoints (hθ : ∀ k, θ (τ k) = θ k) (hτ : Involutive τ) :
    ∑ k, turnPoints t τ θ k = ∑ k, (t k : ℂ) := by
  have h1 : ∑ k, turnPoints t τ θ (τ k) = ∑ k, turnPoints t τ θ k :=
    Equiv.sum_comp hτ.toPerm _
  have h2 : ∀ k, turnPoints t τ θ k + turnPoints t τ θ (τ k) = (t k : ℂ) + t (τ k) := by
    intro k
    apply Complex.ext
    · simp only [Complex.add_re, turnPoints_re, hτ k, hθ, Complex.ofReal_re]
      ring
    · simp only [Complex.add_im, turnPoints_im, hτ k, hθ, Complex.ofReal_im]
      ring
  have h3 : ∑ k, (t (τ k) : ℂ) = ∑ k, (t k : ℂ) := Equiv.sum_comp hτ.toPerm fun k => (t k : ℂ)
  have h4 := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => h2 k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h3] at h4
  linear_combination h4 / 2

/-- The points depend smoothly on the angles. -/
private theorem contDiff_turnPoints : ContDiff ℝ ∞ (turnPoints t τ) := by
  refine contDiff_pi.2 fun k => ?_
  have h1 : ContDiff ℝ ∞ fun θ : Fin m → ℝ => θ k := contDiff_apply ℝ ℝ k
  exact (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp h1)))).sub
      ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (Real.contDiff_sin.comp h1))).mul contDiff_const)

private theorem turnPoints_of_zero {k : Fin m} (h : θ k = 0) : turnPoints t τ θ k = t k := by
  apply Complex.ext
  · rw [turnPoints_re, h, Real.cos_zero, Complex.ofReal_re]
    ring
  · rw [turnPoints_im, h, Real.sin_zero, Complex.ofReal_im]
    ring

private theorem turnPoints_of_pi {k : Fin m} (h : θ k = Real.pi ∨ θ k = -Real.pi) :
    turnPoints t τ θ k = t (τ k) := by
  have h1 : Real.cos (θ k) = -1 := by rcases h with h | h <;> rw [h] <;> simp
  have h2 : Real.sin (θ k) = 0 := by rcases h with h | h <;> rw [h] <;> simp
  apply Complex.ext
  · rw [turnPoints_re, h1, Complex.ofReal_re]
    ring
  · rw [turnPoints_im, h2, Complex.ofReal_im]
    ring

/-- The side on which a point passes its partner. -/
private theorem turnPoints_im_sub (ht : StrictMono t) {k l : Fin m} (hkl : k < l) (h1 : τ k = l)
    (h2 : τ l = k) (h3 : θ l = θ k) (e : (turnPoints t τ θ k).re = (turnPoints t τ θ l).re) :
    Real.sin (θ k) ≠ 0 ∧ ∃ r > 0, (turnPoints t τ θ k).im - (turnPoints t τ θ l).im =
      r * Real.sin (θ k) := by
  simp only [turnPoints_re, turnPoints_im, h1, h2, h3] at e ⊢
  have h4 := sub_pos.2 (ht hkl)
  have h5 : (t l - t k) * Real.cos (θ k) = 0 := by linarith
  refine ⟨fun h => ?_, t l - t k, h4, by ring⟩
  have h6 := Real.sin_sq_add_cos_sq (θ k)
  rw [(mul_eq_zero.1 h5).resolve_left h4.ne', h] at h6
  norm_num at h6

/-- If the points of one pair only turn, the loop is a generator or its inverse. -/
private theorem isBraidLoop_turnPoints {ϑ : ℝ → Fin m → ℝ} (ht : StrictMono t)
    (hτ : Involutive τ) (h : ∀ k l, k < l → τ k ≠ l → k < τ l ∧ τ k < l ∧ τ k < τ l)
    (hγ : IsCentredLoop (fun k => (t k : ℂ)) fun s => turnPoints t τ (ϑ s)) {i j : Fin m}
    (hij : i.val + 1 = j.val) (hi : τ i = j) (b : Bool) (hϑ : ∀ s, ϑ s j = ϑ s i)
    (hϑi : ∀ s, ϑ s i = if b then Real.pi * s else -(Real.pi * s))
    (h0 : ∀ s k, τ k ≠ k → k ≠ i → k ≠ j → ϑ s k = 0) :
    IsBraidLoop t (BraidGroup.mk m (FreeGroup.mk [(⟨i.val, by omega⟩, b)])) fun s =>
      turnPoints t τ (ϑ s) := by
  have hlt : i < j := Fin.lt_def.2 (by omega)
  have hj : τ j = i := by rw [← hi, hτ]
  refine isBraidLoop_of_crossing ht hγ hij b ?_ (fun s _ k l hkl hn => ?_) fun s hs e => ?_
  · have h1 : ϑ 1 i = Real.pi ∨ ϑ 1 i = -Real.pi := by cases b <;> simp [hϑi]
    rw [turnPoints_of_pi h1, turnPoints_of_pi (by rwa [hϑ]), hi, hj, Complex.ofReal_re,
      Complex.ofReal_re]
    exact ht hlt
  · by_cases hl : τ k = l
    · have hk : τ l = k := by rw [← hl, hτ]
      rw [turnPoints_of_zero (h0 s k ?_ ?_ ?_), turnPoints_of_zero (h0 s l ?_ ?_ ?_),
        Complex.ofReal_re, Complex.ofReal_re]
      · exact ht hkl
      · exact hk ▸ hkl.ne
      · rintro rfl
        exact hlt.not_gt (by rwa [← hi, hk])
      · rintro rfl
        exact hn ⟨by rw [← hk, hj], rfl⟩
      · exact hl ▸ hkl.ne'
      · rintro rfl
        exact hn ⟨rfl, by rw [← hl, hi]⟩
      · rintro rfl
        exact hlt.not_gt (by rwa [← hj, hl])
    · obtain ⟨h1, h2, h3⟩ := h k l hkl hl
      exact turnPoints_re_lt ht hkl h1 h2 h3
  · obtain ⟨h1, r, hr, h2⟩ := turnPoints_im_sub ht hlt hi hj (hϑ s) e
    have h3 : 0 ≤ Real.sin (Real.pi * s) := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le hs.1) (mul_le_of_le_one_right Real.pi_pos.le hs.2)
    rw [hϑi] at h1 h2
    cases b
    · simp only [Bool.false_eq_true, if_false, Real.sin_neg, mul_neg, neg_ne_zero] at h1 h2 ⊢
      linarith [mul_pos hr (h3.lt_of_ne h1.symm)]
    · simp only [if_true] at h1 h2 ⊢
      linarith [mul_pos hr (h3.lt_of_ne h1.symm)]

end Turns

/-- Distinct points among those of a tuple are all of them. -/
private theorem range_eq_of_forall_exists {m : ℕ} {μ w : Fin m → ℂ} (hw : Injective w)
    (h : ∀ k, ∃ l, w k = μ l) : range w = range μ := by
  choose σ hσ using h
  have h1 : Injective σ := fun k l hkl => hw (by rw [hσ, hσ, hkl])
  rw [show w = μ ∘ σ from funext hσ, (Finite.injective_iff_surjective.1 h1).range_comp]

/-- At points symmetric to zero the half twist of two neighbours on the left together with its
mirror image in the imaginary axis is a motion that stays symmetric. -/
theorem exists_symmetric_isBraidLoop {n : ℕ} (i : Fin (n - 1)) {t : Fin (2 * n) → ℝ}
    (ht : StrictMono t) (hs : ∀ k, t k.rev = -t k) :
    ∃ γ, IsBraidLoop t (BraidGroup.σ (n := 2 * n) ⟨i.val, by omega⟩ *
        (BraidGroup.σ (n := 2 * n) ⟨2 * n - 2 - i.val, by omega⟩)⁻¹) γ ∧
      ∀ s k, γ s k.rev = -conj (γ s k) := by
  have hi := i.isLt
  -- the partners
  have hτ : ∀ k : Fin (2 * n), ∃ l : Fin (2 * n),
      k.val = i.val ∧ l.val = i.val + 1 ∨ k.val = i.val + 1 ∧ l.val = i.val ∨
      k.val + i.val + 2 = 2 * n ∧ l.val + i.val + 1 = 2 * n ∨
      k.val + i.val + 1 = 2 * n ∧ l.val + i.val + 2 = 2 * n ∨
      l.val = k.val ∧ k.val ≠ i.val ∧ k.val ≠ i.val + 1 ∧ k.val + i.val + 2 ≠ 2 * n ∧
        k.val + i.val + 1 ≠ 2 * n := by
    intro k
    by_cases h1 : k.val = i.val
    · exact ⟨⟨i.val + 1, by omega⟩, .inl ⟨h1, rfl⟩⟩
    by_cases h2 : k.val = i.val + 1
    · exact ⟨⟨i.val, by omega⟩, .inr (.inl ⟨h2, rfl⟩)⟩
    by_cases h3 : k.val + i.val + 2 = 2 * n
    · exact ⟨⟨k.val + 1, by omega⟩, by simp only; omega⟩
    by_cases h4 : k.val + i.val + 1 = 2 * n
    · exact ⟨⟨k.val - 1, by omega⟩, by simp only; omega⟩
    exact ⟨k, by omega⟩
  choose τ hτ using hτ
  have hττ : Involutive τ := fun k => Fin.ext (by have := hτ k; have := hτ (τ k); omega)
  have hrev : ∀ k, τ k.rev = (τ k).rev := fun k => Fin.ext (by
    have := hτ k; have := hτ k.rev; simp only [Fin.val_rev] at *; omega)
  have hside : ∀ k, (τ k).val < n ↔ k.val < n := fun k => by have := hτ k; omega
  have hsep : ∀ k l, k < l → τ k ≠ l → k < τ l ∧ τ k < l ∧ τ k < τ l := fun k l hkl h => by
    have := hτ k; have := hτ l; omega
  -- the two pairs turn by independent angles
  let θ : ℝ × ℝ → Fin (2 * n) → ℝ := fun x k =>
    if k.val < n then Real.pi * x.1 else -(Real.pi * x.2)
  have hθ : ContDiff ℝ ∞ θ := contDiff_pi.2 fun k => by
    by_cases hk : k.val < n
    · simp only [θ, if_pos hk]
      exact contDiff_const.mul contDiff_fst
    · simp only [θ, if_neg hk]
      exact (contDiff_const.mul contDiff_snd).neg
  have hθτ : ∀ x k, θ x (τ k) = θ x k := fun x k => by simp only [θ, hside]
  let W : ℝ × ℝ → Fin (2 * n) → ℂ := fun x => turnPoints t τ (θ x)
  have hW : ContDiff ℝ ∞ W := contDiff_turnPoints.comp hθ
  have hWi : ∀ x, Injective (W x) := fun x => turnPoints_injective ht (hθτ x) hττ hsep
  have hsum : ∑ k, (t k : ℂ) = 0 := by
    have h1 : ∑ k : Fin (2 * n), (t k.rev : ℂ) = ∑ k, (t k : ℂ) :=
      Equiv.sum_comp Fin.revPerm fun k => (t k : ℂ)
    simp only [hs, Complex.ofReal_neg, Finset.sum_neg_distrib] at h1
    linear_combination -h1 / 2
  have hWt : ∀ {x : ℝ × ℝ}, (x.1 = 0 ∨ x.1 = 1) → (x.2 = 0 ∨ x.2 = 1) →
      ∀ k, ∃ l, W x k = t l := by
    intro x h1 h2 k
    have h3 : θ x k = 0 ∨ θ x k = Real.pi ∨ θ x k = -Real.pi := by
      simp only [θ]
      split_ifs
      · rcases h1 with h | h <;> simp [h]
      · rcases h2 with h | h <;> simp [h]
    rcases h3 with h | h
    · exact ⟨k, turnPoints_of_zero h⟩
    · exact ⟨τ k, turnPoints_of_pi h⟩
  have hloop : ∀ {f : ℝ → ℝ × ℝ}, ContDiff ℝ ∞ f → f 0 = 0 → ((f 1).1 = 0 ∨ (f 1).1 = 1) →
      ((f 1).2 = 0 ∨ (f 1).2 = 1) → IsCentredLoop (fun k => (t k : ℂ)) fun s => W (f s) :=
    fun hf h0 h1 h2 => ⟨hW.comp hf, funext fun k => turnPoints_of_zero (by simp [θ, h0]),
      range_eq_of_forall_exists (hWi _) (hWt h1 h2),
      fun s _ => ⟨hWi _, (sum_turnPoints (hθτ _) hττ).trans hsum⟩⟩
  have hL : IsCentredLoop (fun k => (t k : ℂ)) fun s => W (s, 0) :=
    hloop (contDiff_id.prodMk contDiff_const) rfl (.inr rfl) (.inl rfl)
  have hR : IsCentredLoop (fun k => (t k : ℂ)) fun s => W (0, s) :=
    hloop (contDiff_const.prodMk contDiff_id) rfl (.inl rfl) (.inr rfl)
  have hD : IsCentredLoop (fun k => (t k : ℂ)) fun s => W (s, s) :=
    hloop (contDiff_id.prodMk contDiff_id) rfl (.inr rfl) (.inr rfl)
  have hleft : ∀ (x : ℝ × ℝ) (k : Fin (2 * n)), k.val < n → θ x k = Real.pi * x.1 :=
    fun x k hk => if_pos hk
  have hright : ∀ (x : ℝ × ℝ) (k : Fin (2 * n)), ¬ k.val < n → θ x k = -(Real.pi * x.2) :=
    fun x k hk => if_neg hk
  have hBL : IsBraidLoop t (BraidGroup.σ (n := 2 * n) ⟨i.val, by omega⟩) fun s => W (s, 0) := by
    refine isBraidLoop_turnPoints ht hττ hsep hL (i := ⟨i.val, by omega⟩)
      (j := ⟨i.val + 1, by omega⟩) rfl ?_ true (fun s => ?_) (fun s => ?_) fun s k h1 h2 h3 => ?_
    · have := hτ ⟨i.val, by omega⟩
      exact Fin.ext (by simp only at this ⊢; omega)
    · rw [hleft _ _ (by simp only; omega), hleft _ _ (by simp only; omega)]
    · rw [hleft _ _ (by simp only; omega), if_pos rfl]
    · have := hτ k
      rw [hright _ _ (by simp only [ne_eq, Fin.ext_iff] at h1 h2 h3; omega), mul_zero, neg_zero]
  have hBR : IsBraidLoop t (BraidGroup.σ (n := 2 * n) ⟨2 * n - 2 - i.val, by omega⟩)⁻¹
      fun s => W (0, s) := by
    refine isBraidLoop_turnPoints ht hττ hsep hR (i := ⟨2 * n - 2 - i.val, by omega⟩)
      (j := ⟨2 * n - 1 - i.val, by omega⟩) (by simp only; omega) ?_ false (fun s => ?_)
      (fun s => ?_) fun s k h1 h2 h3 => ?_
    · have := hτ ⟨2 * n - 2 - i.val, by omega⟩
      exact Fin.ext (by simp only at this ⊢; omega)
    · rw [hright _ _ (by simp only; omega), hright _ _ (by simp only; omega)]
    · rw [hright _ _ (by simp only; omega), if_neg (by simp)]
    · have := hτ k
      rw [hleft _ _ (by simp only [ne_eq, Fin.ext_iff] at h1 h2 h3; omega), mul_zero]
  refine ⟨fun s => W (s, s), ?_, fun s k => ?_⟩
  · have ha := isConfigurationOf_real ht
    obtain ⟨γ, hγ⟩ := exists_isBraidLoop ht (by exact_mod_cast hsum)
      (BraidGroup.σ (n := 2 * n) ⟨i.val, by omega⟩ *
        (BraidGroup.σ (n := 2 * n) ⟨2 * n - 2 - i.val, by omega⟩)⁻¹)
    obtain ⟨p, hp⟩ := exists_hasTrace_loop hγ.1 ha
    obtain ⟨pL, hpL⟩ := exists_hasTrace_loop hL ha
    obtain ⟨pR, hpR⟩ := exists_hasTrace_loop hR ha
    obtain ⟨pD, hpD⟩ := exists_hasTrace_loop hD ha
    have h1 := homotopic_trans_of_isBraidLoop ht hBL hBR hγ hpL hpR hp
    refine isBraidLoop_of_homotopic hγ hD hp hpD (Path.Homotopic.trans ?_ h1.symm)
    have h2 : HasTrace (fun s => W (max 0 (2 * s - 1), min 1 (2 * s))) (pR.trans pL) := by
      intro s
      rw [Path.trans_apply]
      change IsConfigurationOf (W (max 0 (2 * (s : ℝ) - 1), min 1 (2 * s))) _
      split_ifs with h
      · rw [max_eq_left (by linarith), min_eq_right (by linarith)]
        exact hpR ⟨2 * s, _⟩
      · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
        refine isConfigurationOf_of_range_eq (hpL ⟨2 * s - 1, _⟩) (hWi _)
          (range_eq_of_forall_exists (hWi _) fun k => ?_)
        by_cases hk : k.val < n
        · exact ⟨k, by simp only [W, turnPoints, hleft _ k hk]⟩
        · refine ⟨τ k, (turnPoints_of_pi (.inr ?_)).trans (turnPoints_of_zero ?_).symm⟩
          · rw [hright _ _ hk, mul_one]
          · rw [hright _ _ (by rwa [hside]), mul_zero, neg_zero]
    refine homotopic_of_deformation hpD h2 (H := fun x => W ((1 - x.1) * x.2 +
      x.1 * max 0 (2 * x.2 - 1), (1 - x.1) * x.2 + x.1 * min 1 (2 * x.2)))
      (hW.continuous.comp (by fun_prop)) (fun _ _ _ _ => hWi _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · norm_num
  · have h1 : θ (s, s) k.rev = -θ (s, s) k := by
      by_cases hk : k.val < n
      · rw [hleft _ _ hk, hright _ _ (by rw [Fin.val_rev]; omega)]
      · rw [hright _ _ hk, hleft _ _ (by rw [Fin.val_rev]; omega), neg_neg]
    apply Complex.ext
    · simp only [W, turnPoints_re, hrev, hs, h1, Real.cos_neg, Complex.neg_re, Complex.conj_re]
      ring
    · simp only [W, turnPoints_im, hrev, hs, h1, Real.sin_neg, Complex.neg_im, Complex.conj_im]
      ring

end SeidelSmith
