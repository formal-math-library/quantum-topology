/-
The number of points of a fibre of a reflected covering of the circle.
-/
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Topology.Order.Rolle

/-!
# Reflected coverings of the circle

Let the map `F` of a compact space `Z` to the circle be a local homeomorphism, and let an
involution of `Z` cover the reflection `ζ ↦ -ζ⁻¹` of the circle and fix what lies over its fixed
points.  Then `Z` is a union of circles, each carried to the circle by a homeomorphism, and an
invariant map to the circle has degree zero on each of them.

## Main results

* `FurtherProofs.PropertyP.ncard_eq_mul_of_reflection`
-/

open Set Filter Function Topology

namespace FurtherProofs.PropertyP

/-- A local homeomorphism of the line is injective. -/
theorem injective_of_isLocalHomeomorph {f : ℝ → ℝ} (hf : IsLocalHomeomorph f) : Injective f := by
  intro x y h
  wlog hxy : x < y generalizing x y
  · rcases lt_trichotomy x y with h1 | h1 | h1
    exacts [absurd h1 hxy, h1, (this h.symm h1).symm]
  obtain ⟨c, -, hc⟩ := exists_isLocalExtr_Ioo hxy hf.continuous.continuousOn h
  have h1 := isOpenMap_iff_nhds_le.1 hf.isOpenMap c
  rcases hc with hc | hc
  · exact absurd (h1 (show {y | f c ≤ y} ∈ map f (𝓝 c) from hc)) fun h2 =>
      (frequently_lt_nhds (f c)) (mem_of_superset h2 fun y hy => not_lt.2 hy)
  · exact absurd (h1 (show {y | y ≤ f c} ∈ map f (𝓝 c) from hc)) fun h2 =>
      (frequently_gt_nhds (f c)) (mem_of_superset h2 fun y hy => not_lt.2 hy)

/-- **Fibres and degree.** A local homeomorphism of the circle to itself of degree `n` has `n`
points over `1`. -/
theorem ncard_eq_of_degree_eq {g : C(Circle, Circle)} (hg : IsLocalHomeomorph g) {n : ℕ}
    (hn : n ≠ 0) (hd : Circle.degree g = n) : {ζ | g ζ = 1}.ncard = n := by
  obtain ⟨G, hG⟩ := Circle.exists_lift g
  have hadd := Circle.lift_add_int_mul G.continuous hG
  rw [hd] at hadd
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hinj : Injective G := injective_of_isLocalHomeomorph
    (IsLocalHomeomorph.of_comp (g := Circle.exp) (by
      rw [show Circle.exp ∘ G = g ∘ Circle.exp from funext hG]
      exact hg.comp Circle.isCoveringMap_exp.isLocalHomeomorph)
      Circle.isCoveringMap_exp.isLocalHomeomorph G.continuous)
  have hsurj : Surjective G := fun c => by
    have h1 : (c - G 0) / (n * (2 * Real.pi)) * (n * (2 * Real.pi)) = c - G 0 :=
      div_mul_cancel₀ _ (mul_pos hn0 hpi).ne'
    refine mem_range_of_exists_le_of_exists_ge G.continuous
      ⟨0 + ⌊(c - G 0) / (n * (2 * Real.pi))⌋ * (2 * Real.pi), ?_⟩
      ⟨0 + ⌈(c - G 0) / (n * (2 * Real.pi))⌉ * (2 * Real.pi), ?_⟩
    · have h2 := mul_le_mul_of_nonneg_right (Int.floor_le ((c - G 0) / (n * (2 * Real.pi))))
        (mul_pos hn0 hpi).le
      rw [hadd, Int.cast_natCast, mul_assoc]
      linarith
    · have h2 := mul_le_mul_of_nonneg_right (Int.le_ceil ((c - G 0) / (n * (2 * Real.pi))))
        (mul_pos hn0 hpi).le
      rw [hadd, Int.cast_natCast, mul_assoc]
      linarith
  choose t ht using fun i : ℤ => hsurj (i * (2 * Real.pi))
  refine ncard_eq_of_bijective (fun i _ => Circle.exp (t i)) (fun ζ hζ => ?_) (fun i _ => ?_)
    fun i j hi hj h => ?_
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective ζ
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 ((hG s).trans hζ)
    have hk0 := Int.emod_nonneg k (Nat.cast_ne_zero.2 hn : (n : ℤ) ≠ 0)
    have hk1 := Int.emod_lt_of_pos k (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn) : (0 : ℤ) < n)
    refine ⟨(k % n).toNat, by omega, Circle.exp_eq_exp.2 ⟨-(k / n), hinj ?_⟩⟩
    have h1 : ((k % n : ℤ) : ℝ) = k - n * (k / n : ℤ) := by
      exact_mod_cast eq_sub_of_add_eq (Int.emod_add_mul_ediv k n)
    rw [hadd, ht, hk, Int.toNat_of_nonneg hk0, h1]
    push_cast
    ring
  · exact (hG _).symm.trans (Circle.exp_eq_one.2 ⟨i, ht i⟩)
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h1 := congrArg G hm
    rw [hadd, ht, ht, ← add_mul] at h1
    have h2 : (i : ℤ) = j + m * n := by exact_mod_cast mul_right_cancel₀ hpi.ne' h1
    rcases lt_trichotomy m 0 with h3 | rfl | h3
    · nlinarith
    · omega
    · nlinarith

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]

/-- The fibres of a local homeomorphism of a compact space are finite. -/
theorem finite_preimage_of_isLocalHomeomorph {X : Type*} [TopologicalSpace X] [T1Space X]
    {f : Z → X} (hf : IsLocalHomeomorph f) (x : X) : {z | f z = x}.Finite :=
  (isClosed_singleton.preimage hf.continuous).isCompact.finite
    (.of_openPartialHomeomorph f subset_rfl fun z _ => by
      obtain ⟨φ, hφ, h⟩ := hf z
      exact ⟨φ, hφ, h.symm⟩)

theorem re_neg_inv (ζ : Circle) : ((-ζ⁻¹ : Circle) : ℂ).re = -(ζ : ℂ).re := by
  rw [Circle.coe_neg, Circle.coe_inv_eq_conj, Complex.neg_re, Complex.conj_re]

theorem im_neg_inv (ζ : Circle) : ((-ζ⁻¹ : Circle) : ℂ).im = (ζ : ℂ).im := by
  rw [Circle.coe_neg, Circle.coe_inv_eq_conj, Complex.neg_im, Complex.conj_im, neg_neg]

/-- A point of the right half of the circle is given by the arc sine of its second coordinate. -/
theorem exp_arcsin_im {ζ : Circle} (h : 0 ≤ (ζ : ℂ).re) :
    Circle.exp (Real.arcsin (ζ : ℂ).im) = ζ := by
  have h1 : (ζ : ℂ).re * (ζ : ℂ).re + (ζ : ℂ).im * (ζ : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  have h2 : 1 - (ζ : ℂ).im ^ 2 = (ζ : ℂ).re ^ 2 := by linear_combination -h1
  refine Circle.ext (Complex.ext ?_ ?_)
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arcsin, h2, Real.sqrt_sq h]
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arcsin] <;> nlinarith

variable [T2Space Z] {F : Z → Circle} {τ : Z → Z}

/-- Through each point there is a section of a reflected covering. -/
theorem exists_section_of_reflection (hF : IsLocalHomeomorph F) (hτ : Continuous τ)
    (hττ : ∀ z, τ (τ z) = z) (hFτ : ∀ z, F (τ z) = -(F z)⁻¹) (hfix : ∀ z, F (τ z) = F z → τ z = z)
    (z : Z) : ∃ y : C(Circle, Z), (∀ ζ, F (y ζ) = ζ) ∧ y (F z) = z ∧ ∀ ζ, τ (y ζ) = y (-ζ⁻¹) := by
  wlog hz : 0 ≤ (F z : ℂ).re generalizing z
  · obtain ⟨y, h1, h2, h3⟩ := this (τ z) (by rw [hFτ, re_neg_inv]; linarith)
    have h4 := h3 (F (τ z))
    rw [h2, hττ, hFτ] at h4
    exact ⟨y, h1, by simpa using h4.symm, h3⟩
  have hcov := isLocalHomeomorph_iff_isCoveringMap.1 hF
  obtain ⟨Y, ⟨hY, hFY⟩, -⟩ := hcov.existsUnique_continuousMap_lifts Circle.exp
    (Real.arcsin (F z : ℂ).im) z (exp_arcsin_im hz).symm
  have hFY : ∀ t, F (Y t) = Circle.exp t := congrFun hFY
  let Y' : Circle → Z := fun ζ => Y (Real.arcsin (ζ : ℂ).im)
  have hYc : Continuous Y' := Y.continuous.comp (Real.continuous_arcsin.comp
    (Complex.continuous_im.comp continuous_subtype_val))
  have h0 : ∀ ζ : Circle, (ζ : ℂ).re = 0 → τ (Y' ζ) = Y' ζ := fun ζ h => hfix _ (by
    have h1 : F (Y' ζ) = ζ := (hFY _).trans (exp_arcsin_im h.ge)
    rw [hFτ, h1]
    exact Circle.ext (Complex.ext (by rw [re_neg_inv, h, neg_zero]) (im_neg_inv ζ)))
  refine ⟨⟨fun ζ => if 0 ≤ (ζ : ℂ).re then Y' ζ else τ (Y' ζ), ?_⟩, fun ζ => ?_, ?_, fun ζ => ?_⟩
  · exact hYc.if_le (hτ.comp hYc) continuous_const
      (Complex.continuous_re.comp continuous_subtype_val) fun ζ h => (h0 ζ h.symm).symm
  · by_cases h : 0 ≤ (ζ : ℂ).re
    · simp only [ContinuousMap.coe_mk, if_pos h]
      exact (hFY _).trans (exp_arcsin_im h)
    · simp only [ContinuousMap.coe_mk, if_neg h]
      have h1 : F (Y' ζ) = -ζ⁻¹ := by
        rw [← exp_arcsin_im (ζ := -ζ⁻¹) (by rw [re_neg_inv]; linarith), im_neg_inv]
        exact hFY _
      rw [hFτ, h1]
      simp
  · simp only [ContinuousMap.coe_mk, if_pos hz]
    exact hY
  · have h1 : Y' (-ζ⁻¹) = Y' ζ := congrArg (fun t => Y (Real.arcsin t)) (im_neg_inv ζ)
    simp only [ContinuousMap.coe_mk, re_neg_inv, h1]
    split_ifs with h2 h3 h3
    · exact h0 ζ (le_antisymm (by linarith) h2)
    · rfl
    · exact hττ _
    · linarith

/-- **The fibres of a power.**  Let `G` be the `n`-th power of a reflected covering `F` times a map
that the reflection does not change, and again a local homeomorphism.  Then `G` has `n` times as
many points over `1` as `F` has over any point. -/
theorem ncard_eq_mul_of_reflection (hF : IsLocalHomeomorph F) (hτ : Continuous τ)
    (hττ : ∀ z, τ (τ z) = z) (hFτ : ∀ z, F (τ z) = -(F z)⁻¹) (hfix : ∀ z, F (τ z) = F z → τ z = z)
    {w G : Z → Circle} (hw : Continuous w) (hwτ : ∀ z, w (τ z) = w z) {n : ℕ} (hn : n ≠ 0)
    (hG : IsLocalHomeomorph G) (hGw : ∀ z, G z = w z * F z ^ n) (ζ₀ : Circle) :
    {z | G z = 1}.ncard = {z | F z = ζ₀}.ncard * n := by
  choose y hy hyF hyτ using exists_section_of_reflection hF hτ hττ hFτ hfix
  have hcov := isLocalHomeomorph_iff_isCoveringMap.1 hF
  -- sections through the points over `ζ₀`
  have huniq : ∀ z z' ζ, y z ζ = y z' ζ → y z = y z' := fun z z' ζ h =>
    DFunLike.coe_injective (hcov.eq_of_comp_eq (y z).continuous (y z').continuous
      (funext fun ξ => (hy z ξ).trans (hy z' ξ).symm) ζ h)
  let g : Z → C(Circle, Circle) := fun z =>
    ⟨fun ζ => G (y z ζ), hG.continuous.comp (y z).continuous⟩
  have hg : ∀ z, IsLocalHomeomorph (g z) := fun z => hG.comp (IsLocalHomeomorph.of_comp (g := F) (by
    rw [show F ∘ y z = id from funext (hy z)]
    exact (Homeomorph.refl _).isLocalHomeomorph) hF (y z).continuous)
  have hcard : ∀ z, {ζ | g z ζ = 1}.ncard = n := fun z => by
    refine ncard_eq_of_degree_eq (hg z) hn ?_
    -- the degree of the invariant factor is zero
    let v : C(Circle, Circle) := ⟨fun ζ => w (y z ζ), hw.comp (y z).continuous⟩
    let ρ : C(Circle, Circle) := ⟨fun ζ => -ζ⁻¹, continuous_inv.neg⟩
    have hρ : Circle.degree ρ = -1 := by
      have h1 := Circle.degree_zpow_mul_zpow (.const Circle (-1)) (.id Circle) 1 (-1)
      rw [Circle.degree_const, Circle.degree_id] at h1
      refine (congrArg _ (ContinuousMap.ext fun ζ => ?_)).trans h1
      show -ζ⁻¹ = (-1) ^ (1 : ℤ) * ζ ^ (-1 : ℤ)
      rw [zpow_one, zpow_neg_one, neg_one_mul]
    have hv : Circle.degree v = 0 := by
      have h1 := Circle.degree_comp v ρ
      rw [show v.comp ρ = v from ContinuousMap.ext fun ζ => by
        show w (y z (-ζ⁻¹)) = w (y z ζ)
        rw [← hyτ, hwτ], hρ] at h1
      linarith
    have h1 := Circle.degree_zpow_mul_zpow v (.id Circle) 1 n
    rw [hv, Circle.degree_id, mul_zero, zero_add, mul_one] at h1
    rw [← h1]
    refine congrArg _ (ContinuousMap.ext fun ζ => ?_)
    show G (y z ζ) = w (y z ζ) ^ (1 : ℤ) * ζ ^ (n : ℤ)
    rw [hGw, hy, zpow_one, zpow_natCast]
  have := (finite_preimage_of_isLocalHomeomorph hF ζ₀).fintype
  have := fun z => (finite_of_ncard_ne_zero ((hcard z).trans_ne hn)).to_subtype
  let e : (Σ p : {z | F z = ζ₀}, {ζ | g p ζ = 1}) → {z | G z = 1} := fun q => ⟨y q.1 q.2, q.2.2⟩
  have he : Bijective e := by
    have h0 : ∀ p : {z | F z = ζ₀}, y p ζ₀ = p := fun p =>
      (congrArg (y p) p.2.symm).trans (hyF p)
    refine ⟨fun ⟨p, ζ, hζ⟩ ⟨q, ξ, hξ⟩ h => ?_, fun ⟨z, hz⟩ => ?_⟩
    · have h1 : y p ζ = y q ξ := congrArg Subtype.val h
      obtain rfl : ζ = ξ := by rw [← hy p ζ, h1, hy]
      obtain rfl : p = q := Subtype.ext (by rw [← h0 p, huniq _ _ _ h1, h0])
      rfl
    · have h1 : F (y z ζ₀) = ζ₀ := hy _ _
      have h2 : y (y z ζ₀) = y z := huniq _ _ ζ₀ (h0 ⟨_, h1⟩)
      have h3 : y (y z ζ₀) (F z) = z := by rw [h2, hyF]
      exact ⟨⟨⟨_, h1⟩, F z, (congrArg G h3).trans hz⟩, Subtype.ext h3⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective e he), Nat.card_sigma]
  simp only [Nat.card_coe_set_eq, hcard, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

end FurtherProofs.PropertyP
