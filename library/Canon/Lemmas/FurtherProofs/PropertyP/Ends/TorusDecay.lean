/-
The curvature of twisted instantons of small energy on flat cylinders over a torus decays
exponentially.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.SliceEnergy

/-!
# Exponential decay of the curvature

On a cylinder over a flat three-torus, of any length, the curvature of a twisted instanton with
small energy in all unit balls is at most a sum of two exponentials which fall from the ends.

## Main results

* `FurtherProofs.PropertyP.IsTorusInstanton.sliceMean_le`: the energy of the slices.
* `FurtherProofs.PropertyP.exists_curvature_decay`: the curvature, with constants which only
  depend on the torus and the two translations.
-/

open scoped ContDiff Quaternion RealInnerProductSpace Topology
open Set Metric MeasureTheory Gauge.CurvatureEstimates EllipticTorus

noncomputable section

namespace FurtherProofs.PropertyP

/-- A non-negative function with Lipschitz constant `Λ` at the centre of the unit cube is small
there when its mean is. -/
theorem pow_four_le_integral_unitCube {g : (Fin 3 → ℝ) → ℝ} {c : Fin 3 → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hg : Continuous g) (h0 : ∀ y, 0 ≤ g y) (hc : ∀ i, c i = 1 / 2)
    (hlip : ∀ y, |g y - g c| ≤ Λ * ‖y - c‖) (hx : g c ≤ Λ) :
    g c ^ 4 ≤ 16 * Λ ^ 3 * ∫ y in unitCube (Fin 3), g y := by
  set m := g c with hm
  have hm0 : 0 ≤ m := h0 c
  set ρ := m / (4 * Λ) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρh : ρ ≤ 1 / 4 := by
    rw [hρ, div_le_iff₀ (by positivity)]
    linarith
  have hsub : closedBall c ρ ⊆ unitCube (Fin 3) := fun y hy i _ => by
    have h1 := (norm_le_pi_norm (y - c) i).trans (by simpa [dist_eq_norm] using hy)
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le, hc] at h1
    constructor <;> linarith [h1.1, h1.2]
  have hvol : (volume : Measure (Fin 3 → ℝ)).real (closedBall c ρ) = (2 * ρ) ^ 3 := by
    rw [measureReal_def, Real.volume_pi_closedBall c hρ0, ENNReal.toReal_ofReal (by positivity)]
    simp
  have hint := integrableOn_unitCube hg
  have h1 : m / 2 * (2 * ρ) ^ 3 ≤ ∫ y in unitCube (Fin 3), g y := by
    have h2 : ∫ _ in closedBall c ρ, m / 2 ≤ ∫ y in closedBall c ρ, g y := by
      refine setIntegral_mono_on (integrableOn_const (isCompact_closedBall c ρ).measure_lt_top.ne)
        (hint.mono_set hsub) measurableSet_closedBall fun y hy => ?_
      have h3 := (abs_le.1 (hlip y)).1
      have h4 : Λ * ‖y - c‖ ≤ m / 4 := by
        rw [mem_closedBall, dist_eq_norm] at hy
        refine (mul_le_mul_of_nonneg_left hy hΛ.le).trans (le_of_eq ?_)
        rw [hρ]
        field_simp
      linarith
    rw [setIntegral_const, hvol, smul_eq_mul, mul_comm] at h2
    exact h2.trans (setIntegral_mono_set hint (Filter.Eventually.of_forall h0) hsub.eventuallyLE)
  calc m ^ 4 = 16 * Λ ^ 3 * (m / 2 * (2 * ρ) ^ 3) := by
        rw [hρ]
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

variable {ℓ : Fin 3 → ℝ} {J : Set ℝ} {f : Space 4 → ℝ} {t D Λ : ℝ}

/-- A non-negative periodic function with small derivatives along a slice is small where its mean
is. -/
theorem pow_four_le_sliceMean (hJ : IsOpen J) (hℓ : ∀ i, 0 < ℓ i) (hf : ContDiffOn ℝ ∞ f (slab J))
    (hp : IsSlicePeriodic ℓ J f) (h0 : ∀ x, 0 ≤ f x) (hΛ : 0 < Λ) (hDΛ : D * ∑ i, ℓ i ≤ Λ)
    (ht : t ∈ J) (hD : ∀ x : Space 4, x 0 = t → ∀ i : Fin 3, |pd i.succ f x| ≤ D)
    (hx : ∀ x : Space 4, x 0 = t → f x ≤ Λ) {x : Space 4} (hxt : x 0 = t) :
    f x ^ 4 ≤ 16 * Λ ^ 3 * sliceMean ℓ f t := by
  have hS := isOpen_slab hJ
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD x hxt 0)
  obtain ⟨w, hw⟩ := exists_torusPoint_eq hℓ (v := x - torusPoint ℓ (t, 0)) (by
    rw [PiLp.sub_apply, torusPoint_apply_zero, hxt, sub_self])
  have hxw : x = torusPoint ℓ (t, w) := by
    rw [← sub_add_cancel x (torusPoint ℓ (t, 0)), ← hw, ← map_add]
    simp
  set c : Fin 3 → ℝ := fun _ => 1 / 2 with hc
  have hg : Continuous fun y => f (torusPoint ℓ (t, y + (w - c))) :=
    (continuous_slice hf.continuousOn ht).comp (continuous_add_const _)
  have h1 := pow_four_le_integral_unitCube (c := c) hΛ hg (fun y => h0 _) (fun _ => rfl)
    (fun y => ?_) (hx _ (torusPoint_apply_zero _))
  · rw [integral_translate (hp.isPeriodic ht) (w - c)] at h1
    simpa [hxw, sliceMean] using h1
  · have e1 : torusPoint ℓ (t, y + (w - c)) = torusPoint ℓ (t, c + (w - c)) +
        torusPoint ℓ (0, y - c) := by
      rw [← map_add, Prod.mk_add_mk, add_zero]
      congr 2
      abel
    have hs0 : torusPoint ℓ (0, y - c) 0 = 0 := torusPoint_apply_zero _
    have hmem : ∀ τ : ℝ, torusPoint ℓ (t, c + (w - c)) + τ • torusPoint ℓ (0, y - c) ∈ slab J :=
      fun τ => add_smul_mem_slab hs0 (torusPoint_mem_slab.2 ht) τ
    rw [e1]
    refine norm_sub_le_of_norm_fderiv_apply_le
      (fun τ _ => differentiableAt_of_contDiffOn hS hf (hmem τ)) fun τ _ => ?_
    rw [fderiv_apply_eq_sum_pd, Fin.sum_univ_succ, hs0, zero_smul, zero_add]
    have h2 : ∀ i : Fin 3, ‖torusPoint ℓ (0, y - c) i.succ •
        pd i.succ f (torusPoint ℓ (t, c + (w - c)) + τ • torusPoint ℓ (0, y - c))‖ ≤
        ℓ i * ‖y - c‖ * D := fun i => by
      rw [norm_smul, torusPoint_apply_succ, norm_mul, Real.norm_of_nonneg (hℓ i).le]
      have h3 := hD (torusPoint ℓ (t, c + (w - c)) + τ • torusPoint ℓ (0, y - c)) (by
        simp [torusPoint_apply_zero]) i
      have h4 := norm_le_pi_norm (y - c) i
      have h5 := (hℓ i).le
      gcongr
      exact h3
    refine (norm_sum_le_of_le _ fun i _ => h2 i).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    calc (∑ i, ℓ i) * ‖y - c‖ * D = D * (∑ i, ℓ i) * ‖y - c‖ := by ring
      _ ≤ Λ * ‖y - c‖ := by gcongr

/-- The mean of a bounded function. -/
theorem sliceMean_le_of_le (hf : Continuous fun y => f (torusPoint ℓ (t, y)))
    (h : ∀ x : Space 4, x 0 = t → f x ≤ D) : sliceMean ℓ f t ≤ D := by
  refine (sliceMean_mono (g := fun _ => D) hf continuous_const h).trans_eq ?_
  simp [sliceMean, Measure.real, volume_unitCube]

variable {s : Fin 2 → Space 4} {q : Fin 2 → ℍ[ℝ]} {a : Fin 4 → Space 4 → ℍ[ℝ]} {L m : ℝ}

/-- Restriction to fewer times. -/
theorem IsTorusInstanton.mono (h : IsTorusInstanton ℓ s q J a) {J' : Set ℝ} (hJ : J' ⊆ J) :
    IsTorusInstanton ℓ s q J' a where
  isFlatInstanton := h.isFlatInstanton.mono fun _ hx => hJ hx
  isTwistedPair := ⟨fun k => ⟨(h.isTwistedPair.isTwistedTranslation k).apply_zero,
    (h.isTwistedPair.isTwistedTranslation k).norm_eq_one,
    fun i x hx => (h.isTwistedPair.isTwistedTranslation k).apply_add i x (hJ hx)⟩,
    h.isTwistedPair.anticommute⟩
  apply_add i x hx n := h.apply_add i x (hJ hx) n

/-- **The energy of the slices decays exponentially** where the curvature is small. -/
theorem IsTorusInstanton.sliceMean_le (h : IsTorusInstanton ℓ s q J a) (hJ : IsOpen J)
    (hℓ : ∀ i, 0 < ℓ i) (hs : ∀ k, s k ≠ 0) (hL0 : 0 < L) (hL : ∀ k, ∑ j, |s k j| ≤ L)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hm : 2048 * (L * (L * m)) ≤ 1)
    (hF : ∀ x ∈ slab J, √(covNormSq quaternionBracket a 0 x) ≤ m) {t₀ t₁ : ℝ}
    (hJt : Icc t₀ t₁ ⊆ J) (ht : t ∈ Icc t₀ t₁) :
    sliceMean ℓ (covNormSq quaternionBracket a 0) t ≤
      Real.exp (-(2 * L)⁻¹ * (t - t₀)) + Real.exp (-(2 * L)⁻¹ * (t₁ - t)) := by
  have hS := isOpen_slab hJ
  have hN := contDiffOn_covNormSq (β := quaternionBracket) hS h.isFlatInstanton.contDiffOn 0
  have h1 : ∀ r ∈ Icc t₀ t₁, sliceMean ℓ (covNormSq quaternionBracket a 0) r ≤ 1 := fun r hr =>
    sliceMean_le_of_le (continuous_slice hN.continuousOn (hJt hr)) fun x hx => by
      have h2 := (hF x (show x 0 ∈ J from hx ▸ hJt hr)).trans hm1
      simpa using (Real.sqrt_le_left zero_le_one).1 h2
  have h0 : ∀ r, 0 ≤ sliceMean ℓ (covNormSq quaternionBracket a 0) r := fun r =>
    sliceMean_nonneg fun x => covNormSq_nonneg 0 x
  have hab := ht.1.trans ht.2
  refine (le_add_exp_of_sq_mul_le (inv_pos.2 (mul_pos two_pos hL0))
    (fun r hr => hasDerivAt_sliceMean hJ hN (hJt hr))
    (fun r hr => hasDerivAt_sliceMean hJ (contDiffOn_pd hS hN 0) (hJt (Ioo_subset_Icc_self hr)))
    (fun r hr => h.sq_mul_sliceMean_le hJ hℓ hs hL0 hL hm0 hm hF (hJt (Ioo_subset_Icc_self hr)))
    (h0 _) (h0 _) ht).trans ?_
  gcongr
  · exact mul_le_of_le_one_left (Real.exp_pos _).le (h1 _ (left_mem_Icc.2 hab))
  · exact mul_le_of_le_one_left (Real.exp_pos _).le (h1 _ (right_mem_Icc.2 hab))

/-- **Exponential decay of the curvature** on cylinders of any length over a flat torus. -/
theorem exists_curvature_decay (hℓ : ∀ i, 0 < ℓ i) (hs : ∀ k, s k ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∃ r > 0, ∃ C, ∀ (q : Fin 2 → ℍ[ℝ]) (J : Set ℝ) (a : Fin 4 → Space 4 → ℍ[ℝ])
      (t₀ t₁ : ℝ), IsTorusInstanton ℓ s q J a → Icc (t₀ - 4) (t₁ + 4) ⊆ J →
      (∀ x : Space 4, x 0 ∈ Icc (t₀ - 2) (t₁ + 2) →
        ∫ y in ball x 1, covNormSq quaternionBracket a 0 y ≤ ε) →
      ∀ x : Space 4, x 0 ∈ Icc t₀ t₁ → √(covNormSq quaternionBracket a 0 x) ≤ δ ∧
        √(covNormSq quaternionBracket a 0 x) ≤
          C * (Real.exp (-r * (x 0 - t₀)) + Real.exp (-r * (t₁ - x 0))) := by
  set L : ℝ := 1 + ∑ k, ∑ j, |s k j|
  have hL0 : 0 < L := by positivity
  have hL : ∀ k, ∑ j, |s k j| ≤ L := fun k => by
    have := Finset.single_le_sum (f := fun k => ∑ j, |s k j|) (fun k _ => by positivity)
      (Finset.mem_univ k)
    linarith
  set m : ℝ := min δ (min 1 (2048 * (L * L))⁻¹)
  have hm0 : 0 < m := by positivity
  have hm : 2048 * (L * (L * m)) ≤ 1 := by
    have h1 : m ≤ (2048 * (L * L))⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    calc 2048 * (L * (L * m)) = 2048 * (L * L) * m := by ring
      _ ≤ 2048 * (L * L) * (2048 * (L * L))⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hm1 : m ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨ε, hε, hthr⟩ := exists_energy_threshold hm0
  obtain ⟨C₁, hC₁, hder⟩ := exists_sqrt_covNormSq_one_le
  set D : ℝ := 2 * Fintype.card (Fin (0 + 2) → Fin 4) * (C₁ * 1)
  set Λ : ℝ := 1 + D * ∑ i, ℓ i
  have hℓ0 : 0 ≤ ∑ i, ℓ i := Finset.sum_nonneg fun i _ => (hℓ i).le
  have hΛ1 : 1 ≤ Λ := le_add_of_nonneg_right (by positivity)
  set κ : ℝ := (2 * L)⁻¹
  refine ⟨ε, hε, κ / 8, by positivity, 16 * Λ ^ 3, fun q J a t₀ t₁ h hJt he => ?_⟩
  have hcoord : ∀ x y : Space 4, |y 0 - x 0| ≤ dist y x := fun x y => by
    simpa [dist_eq_norm] using PiLp.norm_apply_le (y - x) 0
  have hflat : ∀ x : Space 4, x 0 ∈ Icc (t₀ - 2) (t₁ + 2) → IsFlatInstanton (ball x 2) a :=
    fun x hx => h.isFlatInstanton.mono fun y hy => hJt (by
      have h1 := abs_lt.1 ((hcoord x y).trans_lt hy)
      constructor <;> linarith [hx.1, hx.2, h1.1, h1.2])
  have hN : ∀ x : Space 4, x 0 ∈ Icc (t₀ - 2) (t₁ + 2) →
      √(covNormSq quaternionBracket a 0 x) ≤ m := fun x hx => hthr a x (hflat x hx) (he x hx)
  set J₁ := Ioo (t₀ - 2) (t₁ + 2)
  have h₁ : IsTorusInstanton ℓ s q J₁ a := h.mono fun τ hτ => hJt (by
    constructor <;> linarith [hτ.1, hτ.2])
  have hF : ∀ x ∈ slab J₁, √(covNormSq quaternionBracket a 0 x) ≤ m := fun x hx =>
    hN x (Ioo_subset_Icc_self hx)
  have hJ₁ : Icc t₀ t₁ ⊆ J₁ := fun τ hτ => by constructor <;> linarith [hτ.1, hτ.2]
  have hS := isOpen_slab (isOpen_Ioo (a := t₀ - 2) (b := t₁ + 2))
  have ha := h₁.isFlatInstanton.contDiffOn
  intro x hx
  refine ⟨(hF x (hJ₁ hx)).trans (min_le_left _ _), ?_⟩
  have hone : ∀ y ∈ slab J₁, covNormSq quaternionBracket a 0 y ≤ 1 := fun y hy => by
    simpa using (Real.sqrt_le_left zero_le_one).1 ((hF y hy).trans hm1)
  have h2 := pow_four_le_sliceMean (Λ := Λ) (D := D) isOpen_Ioo hℓ (contDiffOn_covNormSq hS ha 0)
    (h₁.isSlicePeriodic_covNormSq isOpen_Ioo 0) (fun y => covNormSq_nonneg 0 y) (by positivity)
    (le_add_of_nonneg_left zero_le_one) (hJ₁ hx) (fun y hy i => ?_)
    (fun y hy => (hone y (show y 0 ∈ J₁ from hy ▸ hJ₁ hx)).trans hΛ1) rfl
  · have h3 := h₁.sliceMean_le isOpen_Ioo hℓ hs hL0 hL hm0.le hm1 hm hF hJ₁ hx
    set A := Real.exp (-(κ / 8) * (x 0 - t₀)) with hA
    set B := Real.exp (-(κ / 8) * (t₁ - x 0)) with hB
    have hA8 : Real.exp (-κ * (x 0 - t₀)) = A ^ 8 := by
      rw [hA, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hB8 : Real.exp (-κ * (t₁ - x 0)) = B ^ 8 := by
      rw [hB, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hA8, hB8] at h3
    have hA0 : 0 ≤ A := (Real.exp_pos _).le
    have hB0 : 0 ≤ B := (Real.exp_pos _).le
    have hK : 1 ≤ 16 * Λ ^ 3 := by nlinarith [one_le_pow₀ hΛ1 (n := 3)]
    refine (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity)
      (show 8 ≠ 0 by norm_num)).1 ?_
    calc √(covNormSq quaternionBracket a 0 x) ^ 8 = covNormSq quaternionBracket a 0 x ^ 4 := by
          rw [show 8 = 2 * 4 from rfl, pow_mul, Real.sq_sqrt (covNormSq_nonneg 0 x)]
      _ ≤ 16 * Λ ^ 3 * (A ^ 8 + B ^ 8) := h2.trans (by gcongr)
      _ ≤ (16 * Λ ^ 3) ^ 8 * (A + B) ^ 8 := by
          gcongr
          · exact le_self_pow₀ hK (by norm_num)
          · exact pow_add_pow_le hA0 hB0 (by norm_num)
      _ = _ := (mul_pow _ _ _).symm
  · have hy' : y 0 ∈ Icc t₀ t₁ := hy ▸ hx
    refine (abs_pd_covNormSq_le hS ha 0 (hJ₁ hy') _).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul (hder a y (hflat y ?_) fun z hz => hone z ?_)
      ((hF y (hJ₁ hy')).trans hm1) (Real.sqrt_nonneg _) hC₁) (by positivity)
    · constructor <;> linarith [hy'.1, hy'.2]
    · have h1 := abs_le.1 ((hcoord y z).trans hz)
      constructor <;> linarith [hy'.1, hy'.2, h1.1, h1.2]

end FurtherProofs.PropertyP
