/-
The energy of the slices of a twisted instanton on a flat cylinder over a torus decays
exponentially.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.SliceMean
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TwistedPair

/-!
# The energy of the slices

An instanton on a flat cylinder over a three-torus which is twisted by anticommuting quaternions
has no parallel sections nearby, so the mean `h` of the square of its curvature over the slices
satisfies `h'' ≥ κ² h` where the curvature is small.

## Main definitions

* `FurtherProofs.PropertyP.IsTorusInstanton ℓ s q J a`: twisted instantons on the cylinder.

## Main results

* `FurtherProofs.PropertyP.le_add_exp_of_sq_mul_le`: the maximum principle for `f'' ≥ μ² f`.
* `FurtherProofs.PropertyP.IsTorusInstanton.sq_mul_sliceMean_le`: the differential inequality.
-/

open scoped ContDiff Quaternion RealInnerProductSpace Topology
open Set MeasureTheory Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The maximum principle for `f'' ≥ μ² f`**: a function which is non-negative at the ends of an
interval is at most the sum of the exponentials falling from its values there. -/
theorem le_add_exp_of_sq_mul_le {f f' f'' : ℝ → ℝ} {a b μ : ℝ} (hμ : 0 < μ)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Ioo a b, HasDerivAt f' (f'' t) t)
    (hineq : ∀ t ∈ Ioo a b, μ ^ 2 * f t ≤ f'' t) (ha : 0 ≤ f a) (hb : 0 ≤ f b) {t : ℝ}
    (ht : t ∈ Icc a b) :
    f t ≤ f a * Real.exp (-μ * (t - a)) + f b * Real.exp (-μ * (b - t)) := by
  set E := fun s => f a * Real.exp (-μ * (s - a)) + f b * Real.exp (-μ * (b - s)) with hE
  have hE1 : ∀ s, HasDerivAt E (f a * (Real.exp (-μ * (s - a)) * -μ) +
      f b * (Real.exp (-μ * (b - s)) * μ)) s := fun s => by
    have h1 : HasDerivAt (fun s => -μ * (s - a)) (-μ) s := by
      simpa using ((hasDerivAt_id s).sub_const a).const_mul (-μ)
    have h2 : HasDerivAt (fun s => -μ * (b - s)) μ s := by
      simpa using ((hasDerivAt_id s).const_sub b).const_mul (-μ)
    exact (h1.exp.const_mul _).add (h2.exp.const_mul _)
  have hE2 : ∀ s, HasDerivAt (fun s => f a * (Real.exp (-μ * (s - a)) * -μ) +
      f b * (Real.exp (-μ * (b - s)) * μ)) (μ ^ 2 * E s) s := fun s => by
    have h1 : HasDerivAt (fun s => -μ * (s - a)) (-μ) s := by
      simpa using ((hasDerivAt_id s).sub_const a).const_mul (-μ)
    have h2 : HasDerivAt (fun s => -μ * (b - s)) μ s := by
      simpa using ((hasDerivAt_id s).const_sub b).const_mul (-μ)
    exact (((h1.exp.mul_const _).const_mul _).add ((h2.exp.mul_const _).const_mul _)).congr_deriv
      (by simp only [hE]; ring)
  by_contra hlt
  rw [not_le] at hlt
  have hab : a ≤ b := ht.1.trans ht.2
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab)
    (f := fun s => f s - E s) fun s hs =>
      ((hf s hs).continuousAt.sub (hE1 s).continuousAt).continuousWithinAt
  have hpos : 0 < f s - E s := (sub_pos.2 hlt).trans_le (hmax ht)
  have hsa : s ≠ a := by
    rintro rfl
    simp only [hE, sub_self, mul_zero, Real.exp_zero, mul_one] at hpos
    have := mul_nonneg hb (Real.exp_pos (-μ * (b - s))).le
    linarith
  have hsb : s ≠ b := by
    rintro rfl
    simp only [hE, sub_self, mul_zero, Real.exp_zero, mul_one] at hpos
    have := mul_nonneg ha (Real.exp_pos (-μ * (s - a))).le
    linarith
  have hs' : s ∈ Ioo a b := ⟨lt_of_le_of_ne hs.1 hsa.symm, lt_of_le_of_ne hs.2 hsb⟩
  have hnhds : Ioo a b ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs'
  have hd : deriv (fun s => f s - E s) =ᶠ[𝓝 s] fun s => f' s -
      (f a * (Real.exp (-μ * (s - a)) * -μ) + f b * (Real.exp (-μ * (b - s)) * μ)) :=
    Filter.eventually_of_mem hnhds fun r hr => ((hf r (Ioo_subset_Icc_self hr)).sub (hE1 r)).deriv
  have hdd : 0 < deriv (deriv fun s => f s - E s) s := by
    rw [hd.deriv_eq, ((hf' s hs').fun_sub (hE2 s)).deriv]
    nlinarith [hineq s hs', mul_pos (pow_pos hμ 2) hpos]
  have hlmax : IsLocalMax (fun s => f s - E s) s := hmax.isLocalMax (Icc_mem_nhds hs'.1 hs'.2)
  have hlmin := isLocalMin_of_deriv_deriv_pos hdd hlmax.deriv_eq_zero
    ((hf s hs).continuousAt.sub (hE1 s).continuousAt)
  have hconst : (fun s => f s - E s) =ᶠ[𝓝 s] fun _ => f s - E s := by
    filter_upwards [hlmax, hlmin] with r h1 h2 using le_antisymm h1 h2
  have h0 : deriv (fun s => f s - E s) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [hconst.eventuallyEq_nhds] with r hr
    rw [hr.deriv_eq, deriv_const]
  rw [h0.deriv_eq, deriv_const] at hdd
  exact lt_irrefl _ hdd

/-- The covariant derivatives of twisted functions are twisted. -/
theorem IsTwistedTranslation.covD_add {J : Set ℝ} {a : Fin 4 → Space 4 → ℍ[ℝ]} {s x : Space 4}
    {q : ℍ[ℝ]} (h : IsTwistedTranslation J a s q) (hJ : IsOpen J) {f : Space 4 → ℍ[ℝ]}
    (hf : ContDiffOn ℝ ∞ f (slab J)) (hfs : ∀ x ∈ slab J, f (x + s) = q * f x * q⁻¹) (i : Fin 4)
    (hx : x ∈ slab J) :
    covD quaternionBracket a i f (x + s) = q * covD quaternionBracket a i f x * q⁻¹ := by
  have hS := isOpen_slab hJ
  have hq : q ≠ 0 := norm_ne_zero_iff.1 (by simp [h.norm_eq_one])
  have hmem : x + s ∈ slab J := by simpa using add_smul_mem_slab h.apply_zero hx 1
  have hp : pd i f (x + s) = q * pd i f x * q⁻¹ := by
    have h1 : HasFDerivAt (fun y => f (y + s)) (fderiv ℝ f (x + s)) x :=
      (hasFDerivAt_comp_add_right s).2 (differentiableAt_of_contDiffOn hS hf hmem).hasFDerivAt
    have h2 := (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] q q⁻¹).hasFDerivAt.comp x
      (differentiableAt_of_contDiffOn hS hf hx).hasFDerivAt
    have h3 := h1.unique (h2.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hS.mem_nhds hx) fun y hy => hfs y hy))
    rw [pd, h3]
    rfl
  have h1 : ∀ p : ℍ[ℝ], p * q⁻¹ * q = p := fun p => by rw [mul_assoc, inv_mul_cancel₀ hq, mul_one]
  simp only [covD, hp, h.apply_add _ x hx, hfs x hx, quaternionBracket_apply, mul_add, add_mul,
    mul_sub, sub_mul, ← mul_assoc, h1]

/-- The covariant derivatives of the curvature are twisted. -/
theorem IsTwistedTranslation.covTensor_add {J : Set ℝ} {a : Fin 4 → Space 4 → ℍ[ℝ]} {s : Space 4}
    {q : ℍ[ℝ]} (h : IsTwistedTranslation J a s q) (hJ : IsOpen J)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (slab J)) : ∀ (k : ℕ) (I : Fin (k + 2) → Fin 4),
    ∀ x ∈ slab J, covTensor quaternionBracket a k I (x + s) =
      q * covTensor quaternionBracket a k I x * q⁻¹
  | 0, I, _, hx => h.curv_add hJ ha (I 0) (I 1) hx
  | k + 1, I, _, hx => h.covD_add hJ (contDiffOn_covTensor (isOpen_slab hJ) ha k (Fin.tail I))
      (h.covTensor_add hJ ha k (Fin.tail I)) (I 0) hx

/-- Translations preserve the norms of the curvature and its derivatives. -/
theorem IsTwistedTranslation.covNormSq_add {J : Set ℝ} {a : Fin 4 → Space 4 → ℍ[ℝ]}
    {s x : Space 4} {q : ℍ[ℝ]} (h : IsTwistedTranslation J a s q) (hJ : IsOpen J)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (slab J)) (k : ℕ) (hx : x ∈ slab J) :
    covNormSq quaternionBracket a k (x + s) = covNormSq quaternionBracket a k x := by
  simp only [covNormSq, h.covTensor_add hJ ha k _ x hx, norm_mul, norm_inv, h.norm_eq_one, one_mul,
    inv_one, mul_one]

/-- An instanton on the flat cylinder, with times in `J`, over the three-torus with sides `ℓ`,
which is twisted by anticommuting quaternions under two translations. -/
structure IsTorusInstanton (ℓ : Fin 3 → ℝ) (s : Fin 2 → Space 4) (q : Fin 2 → ℍ[ℝ]) (J : Set ℝ)
    (a : Fin 4 → Space 4 → ℍ[ℝ]) : Prop where
  isFlatInstanton : IsFlatInstanton (slab J) a
  isTwistedPair : IsTwistedPair J a s q
  apply_add (i : Fin 4) : IsSlicePeriodic ℓ J (a i)

variable {ℓ : Fin 3 → ℝ} {s : Fin 2 → Space 4} {q : Fin 2 → ℍ[ℝ]} {J : Set ℝ}
  {a : Fin 4 → Space 4 → ℍ[ℝ]} {L m t : ℝ}

/-- The partial derivatives of a periodic function are periodic. -/
theorem IsSlicePeriodic.pd (hJ : IsOpen J) {f : Space 4 → ℝ} (hf : ContDiffOn ℝ ∞ f (slab J))
    (hp : IsSlicePeriodic ℓ J f) (i : Fin 4) :
    IsSlicePeriodic ℓ J (Gauge.CurvatureEstimates.pd i f) := fun x hx n => by
  have hS := isOpen_slab hJ
  have hmem : x + torusPoint ℓ (0, fun i => (n i : ℝ)) ∈ slab J := by
    simpa using add_smul_mem_slab (torusPoint_apply_zero _) hx 1
  have h1 : HasFDerivAt (fun y => f (y + torusPoint ℓ (0, fun i => (n i : ℝ)))) _ x :=
    (hasFDerivAt_comp_add_right _).2 (differentiableAt_of_contDiffOn hS hf hmem).hasFDerivAt
  have h2 := h1.unique ((differentiableAt_of_contDiffOn hS hf hx).hasFDerivAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hS.mem_nhds hx) fun y hy => hp y hy n))
  rw [Gauge.CurvatureEstimates.pd, h2, Gauge.CurvatureEstimates.pd]

namespace IsTorusInstanton

variable (h : IsTorusInstanton ℓ s q J a)
include h

/-- The form is not twisted under the translations of the lattice. -/
theorem isTwistedTranslation (n : Fin 3 → ℤ) :
    IsTwistedTranslation J a (torusPoint ℓ (0, fun i => n i)) 1 :=
  ⟨torusPoint_apply_zero _, norm_one, fun i x hx => by simpa using h.apply_add i x hx n⟩

/-- The norms of the curvature and its derivatives are periodic. -/
theorem isSlicePeriodic_covNormSq (hJ : IsOpen J) (k : ℕ) :
    IsSlicePeriodic ℓ J (covNormSq quaternionBracket a k) := fun _ hx n =>
  (h.isTwistedTranslation n).covNormSq_add hJ h.isFlatInstanton.contDiffOn k hx

/-- **The Poincaré inequality for the curvature** on the slices. -/
theorem sliceMean_covNormSq_le (hJ : IsOpen J) (hℓ : ∀ i, 0 < ℓ i) (hs : ∀ k, s k ≠ 0)
    (hL : ∀ k, ∑ j, |s k j| ≤ L)
    (hm0 : 0 ≤ m) (hm : L * (L * m) ≤ 1)
    (hF : ∀ x ∈ slab J, √(covNormSq quaternionBracket a 0 x) ≤ m) (ht : t ∈ J) :
    sliceMean ℓ (covNormSq quaternionBracket a 0) t ≤
      4 * L ^ 2 * sliceMean ℓ (covNormSq quaternionBracket a 1) t := by
  have ha := h.isFlatInstanton.contDiffOn
  have hT := h.isTwistedPair
  have hS := isOpen_slab hJ
  choose c hc using fun k => (hT.isTwistedTranslation k).exists_isHolonomy hJ ha
    h.isFlatInstanton.re_eq_zero (hs k)
  have hN : ∀ k, ContinuousOn (covNormSq quaternionBracket a k) (slab J) := fun k =>
    (contDiffOn_covNormSq hS ha k).continuousOn
  have hI : ∀ k, Continuous fun y => ∫ τ in (0 : ℝ)..1,
      covNormSq quaternionBracket a 1 (torusPoint ℓ (t, y) + τ • s k) := fun k => by
    have h1 : Continuous fun p : (Fin 3 → ℝ) × ℝ =>
        covNormSq quaternionBracket a 1 (torusPoint ℓ (t, p.1) + p.2 • s k) :=
      (hN 1).comp_continuous (by fun_prop) fun p =>
        add_smul_mem_slab (hT.isTwistedTranslation k).apply_zero (torusPoint_mem_slab.2 ht) _
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 0 1
  refine (sliceMean_mono (g := fun x => 2 * L ^ 2 * ∑ k, ∫ τ in (0 : ℝ)..1,
      covNormSq quaternionBracket a 1 (x + τ • s k)) (continuous_slice (hN 0) ht)
    ((continuous_finsetSum _ fun k _ => hI k).const_mul (2 * L ^ 2)) fun x hx => ?_).trans_eq ?_
  · have hx' : x ∈ slab J := show x 0 ∈ J from hx ▸ ht
    refine hT.covNormSq_le hJ ha h.isFlatInstanton.re_eq_zero hc hL hx' ?_
    refine (hT.norm_anticommutator_le hc hL hm0 hx' fun y hy i j => ?_).trans hm
    refine le_trans ?_ (hF y (show y 0 ∈ J from hy ▸ hx'))
    simpa [covTensor_pair] using norm_covTensor_le (β := quaternionBracket) (a := a) 0 ![i, j] y
  · rw [sliceMean_const_mul, sliceMean_sum _ fun k _ => hI k]
    simp only [sliceMean_integral_translate hℓ (hN 1) (h.isSlicePeriodic_covNormSq hJ 1) ht
      (hT.isTwistedTranslation _).apply_zero]
    simp
    ring

/-- **The differential inequality for the energy of the slices.** -/
theorem sq_mul_sliceMean_le (hJ : IsOpen J) (hℓ : ∀ i, 0 < ℓ i) (hs : ∀ k, s k ≠ 0)
    (hL0 : 0 < L) (hL : ∀ k, ∑ j, |s k j| ≤ L) (hm0 : 0 ≤ m) (hm : 2048 * (L * (L * m)) ≤ 1)
    (hF : ∀ x ∈ slab J, √(covNormSq quaternionBracket a 0 x) ≤ m) (ht : t ∈ J) :
    (2 * L)⁻¹ ^ 2 * sliceMean ℓ (covNormSq quaternionBracket a 0) t ≤
      sliceMean ℓ (pd 0 (pd 0 (covNormSq quaternionBracket a 0))) t := by
  have hS := isOpen_slab hJ
  have ha := h.isFlatInstanton.contDiffOn
  set N := covNormSq quaternionBracket a 0
  have hNs : ContDiffOn ℝ ∞ N (slab J) := contDiffOn_covNormSq hS ha 0
  have hNp : IsSlicePeriodic ℓ J N := h.isSlicePeriodic_covNormSq hJ 0
  have hN2 : ∀ i, ContDiffOn ℝ ∞ (pd i (pd i N)) (slab J) := fun i =>
    contDiffOn_pd hS (contDiffOn_pd hS hNs i) i
  have hN1 := (contDiffOn_covNormSq (β := quaternionBracket) hS ha 1).continuousOn
  have h1 : sliceMean ℓ (pd 0 (pd 0 N)) t = sliceMean ℓ (fun x => ∑ i, pd i (pd i N) x) t := by
    rw [sliceMean_sum _ fun i _ => continuous_slice (hN2 i).continuousOn ht, Fin.sum_univ_succ]
    rw [Finset.sum_eq_zero fun i _ => sliceMean_pd_succ hJ hℓ (contDiffOn_pd hS hNs _)
      (hNp.pd hJ hNs _) ht i, add_zero]
  have h2 : sliceMean ℓ (fun x => 2 * covNormSq quaternionBracket a 1 x + -(512 * m) * N x) t ≤
      sliceMean ℓ (fun x => ∑ i, pd i (pd i N) x) t := by
    refine sliceMean_mono (((continuous_slice hN1 ht).const_mul _).add
      ((continuous_slice hNs.continuousOn ht).const_mul _))
      (continuous_finsetSum _ fun i _ => continuous_slice (hN2 i).continuousOn ht) fun x hx => ?_
    have hx' : x ∈ slab J := show x 0 ∈ J from hx ▸ ht
    refine le_trans ?_ (h.isFlatInstanton.le_sum_pd_pd_covNormSq hS hx')
    have h3 : √(N x) * N x ≤ m * N x :=
      mul_le_mul_of_nonneg_right (hF x hx') (covNormSq_nonneg 0 x)
    linarith
  have h3 : sliceMean ℓ (fun x => 2 * covNormSq quaternionBracket a 1 x + -(512 * m) * N x) t =
      2 * sliceMean ℓ (covNormSq quaternionBracket a 1) t + -(512 * m) * sliceMean ℓ N t := by
    rw [sliceMean_add ((continuous_slice hN1 ht).const_mul _)
      ((continuous_slice hNs.continuousOn ht).const_mul _), sliceMean_const_mul,
      sliceMean_const_mul]
  have hLm : 0 ≤ L * (L * m) := by positivity
  have h4 := h.sliceMean_covNormSq_le hJ hℓ hs hL hm0 (by linarith) hF ht
  have h5 : 0 ≤ sliceMean ℓ N t := sliceMean_nonneg fun x => covNormSq_nonneg 0 x
  have h6 : (2 * L)⁻¹ ^ 2 * (4 * L ^ 2) = 1 := by field_simp; norm_num
  have h7 : (2 * L)⁻¹ ^ 2 * sliceMean ℓ N t ≤
      sliceMean ℓ (covNormSq quaternionBracket a 1) t := by
    calc _ ≤ (2 * L)⁻¹ ^ 2 * (4 * L ^ 2 * sliceMean ℓ (covNormSq quaternionBracket a 1) t) := by
          gcongr
      _ = _ := by rw [← mul_assoc, h6, one_mul]
  have h8 : 512 * m ≤ (2 * L)⁻¹ ^ 2 := by
    have h9 : 0 < 4 * L ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ h9
    rw [h6]
    linarith
  have h10 := mul_le_mul_of_nonneg_right h8 h5
  rw [h1]
  linarith

end IsTorusInstanton

end FurtherProofs.PropertyP
