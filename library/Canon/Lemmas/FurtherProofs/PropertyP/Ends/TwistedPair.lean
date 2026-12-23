/-
Two translations with anticommuting twists: functions without parallel sections.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Holonomy
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Holonomy.Core
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TwistedPair.Core

/-!
# Two translations with anticommuting twists

Let a connection form on a slab of four-space be twisted by anticommuting unit quaternions under two
translations.  Where its curvature is small the two holonomies nearly anticommute, so no section is
nearly parallel: sections are bounded by their covariant derivatives along the two translations.

## Main definitions

* `FurtherProofs.PropertyP.IsTwistedPair J a s q`: two translations with anticommuting twists.

## Main results

* `FurtherProofs.PropertyP.IsTwistedPair.norm_anticommutator_le`: the holonomies.
* `FurtherProofs.PropertyP.IsTwistedPair.norm_sq_le`: the bound for sections.
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open Set Metric MeasureTheory Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] starModule_quaternion

/-- The form `a` is twisted by anticommuting unit quaternions under two translations. -/
structure IsTwistedPair (J : Set ℝ) (a : Fin 4 → Space 4 → ℍ[ℝ]) (s : Fin 2 → Space 4)
    (q : Fin 2 → ℍ[ℝ]) : Prop where
  isTwistedTranslation (k : Fin 2) : IsTwistedTranslation J a (s k) (q k)
  anticommute : q 0 * q 1 = -(q 1 * q 0)

variable {J : Set ℝ} {a : Fin 4 → Space 4 → ℍ[ℝ]} {s : Fin 2 → Space 4} {q : Fin 2 → ℍ[ℝ]}
  {c : Fin 2 → Space 4 → ℍ[ℝ]} {L m : ℝ} {x : Space 4}

/-- A bound for a combination with the coordinates of a vector. -/
theorem norm_sum_smul_le {v : Space 4} {f : Fin 4 → ℍ[ℝ]} (hL : ∑ j, |v j| ≤ L) (hm : 0 ≤ m)
    (hf : ∀ j, ‖f j‖ ≤ m) : ‖∑ j, v j • f j‖ ≤ L * m := by
  refine (norm_sum_le_of_le _ fun j _ => (norm_smul_le _ _).trans
    (mul_le_mul_of_nonneg_left (hf j) (norm_nonneg _))).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hL hm

/-- **The two holonomies nearly anticommute** where the curvature is small. -/
theorem IsTwistedPair.norm_anticommutator_le (h : IsTwistedPair J a s q)
    (hc : ∀ k, IsHolonomy J a (s k) (q k) (c k)) (hL : ∀ k, ∑ j, |s k j| ≤ L) (hm : 0 ≤ m)
    (hx : x ∈ slab J)
    (hF : ∀ y : Space 4, y 0 = x 0 → ∀ i j, ‖curv quaternionBracket a i j y‖ ≤ m) :
    ‖c 0 x * c 1 x + c 1 x * c 0 x‖ ≤ L * (L * m) := by
  have hL0 : 0 ≤ L := (Finset.sum_nonneg fun j _ => abs_nonneg _).trans (hL 0)
  have hs : ∀ k, s k 0 = 0 := fun k => (h.isTwistedTranslation k).apply_zero
  have hslice : ∀ (y : Space 4) (τ : ℝ) k, y 0 = x 0 → (y + τ • s k) 0 = x 0 := fun y τ k hy => by
    simp [hs, hy]
  have hD : ∀ y : Space 4, y 0 = x 0 → ∀ i, ‖covD quaternionBracket a i (c 1) y‖ ≤ L * m :=
    fun y hy i => (hc 1).norm_covD_le i y (show y 0 ∈ J from hy ▸ hx) fun τ _ =>
      norm_sum_smul_le (hL 1) hm fun j => hF _ (hslice y τ 1 hy) j i
  have hq : q 1 ≠ 0 := norm_ne_zero_iff.1 (by simp [(h.isTwistedTranslation 1).norm_eq_one])
  have h1 := (hc 0).norm_commutator_le (hc 1).contDiffOn (ε := -1) x hx (by
    rw [(hc 1).apply_add (h.isTwistedTranslation 0) x hx, mul_assoc (q 1)⁻¹, h.anticommute,
      mul_neg, inv_mul_cancel_left₀ hq]
    simp)
  have h2 : ∫ τ in (0 : ℝ)..1, ‖∑ j, s 0 j • covD quaternionBracket a j (c 1) (x + τ • s 0)‖ ≤
      L * (L * m) := by
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun τ : ℝ => ‖∑ j, s 0 j • covD quaternionBracket a j (c 1) (x + τ • s 0)‖)
      (C := L * (L * m)) fun τ _ => by
        rw [norm_norm]
        exact norm_sum_smul_le (hL 0) (by positivity) fun j => hD _ (hslice x τ 0 rfl) j
    rw [sub_zero, abs_one, mul_one] at h3
    exact (le_abs_self _).trans h3
  refine le_trans (le_of_eq ?_) (h1.trans h2)
  rw [← norm_neg]
  congr 1
  module

/-- The curvature is twisted like the form. -/
theorem IsTwistedTranslation.curv_add {s : Space 4} {q : ℍ[ℝ]} (h : IsTwistedTranslation J a s q)
    (hJ : IsOpen J) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (slab J)) (i j : Fin 4) (hx : x ∈ slab J) :
    curv quaternionBracket a i j (x + s) = q * curv quaternionBracket a i j x * q⁻¹ := by
  have hS := isOpen_slab hJ
  have hq : q ≠ 0 := norm_ne_zero_iff.1 (by simp [h.norm_eq_one])
  have hmem : x + s ∈ slab J := by simpa using add_smul_mem_slab h.apply_zero hx 1
  have hp : ∀ i j, pd i (a j) (x + s) = q * pd i (a j) x * q⁻¹ := fun i j => by
    have h1 : HasFDerivAt (fun y => a j (y + s)) (fderiv ℝ (a j) (x + s)) x :=
      (hasFDerivAt_comp_add_right s).2 (differentiableAt_of_contDiffOn hS (ha j) hmem).hasFDerivAt
    have h2 := (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] q q⁻¹).hasFDerivAt.comp x
      (differentiableAt_of_contDiffOn hS (ha j) hx).hasFDerivAt
    have h3 := h1.unique (h2.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hS.mem_nhds hx) fun y hy => h.apply_add j y hy))
    rw [pd, h3]
    rfl
  have h1 : ∀ p : ℍ[ℝ], p * q⁻¹ * q = p := fun p => by rw [mul_assoc, inv_mul_cancel₀ hq, mul_one]
  simp only [curv, hp, h.apply_add _ x hx, quaternionBracket_apply, mul_add, add_mul, mul_sub,
    sub_mul, ← mul_assoc, h1]

/-- The curvature of a form with imaginary values is imaginary. -/
theorem re_curv {S : Set (Space 4)} (hS : IsOpen S) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) S)
    (hre : ∀ i, ∀ x ∈ S, (a i x).re = 0) (i j : Fin 4) (hx : x ∈ S) :
    (curv quaternionBracket a i j x).re = 0 := by
  have hp : ∀ i j, (pd i (a j) x).re = 0 := fun i j => by
    have hd := differentiableAt_of_contDiffOn hS (ha j) hx
    have h2 := (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).toContinuousLinearMap.hasFDerivAt.comp x hd.hasFDerivAt
    have h3 := h2.unique (hd.hasFDerivAt.neg.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hS.mem_nhds hx) fun y hy =>
        Quaternion.star_eq_neg.2 (hre j y hy)))
    exact Quaternion.star_eq_neg.1 (DFunLike.congr_fun h3 (basisVec i))
  rw [curv, quaternionBracket_apply]
  simp [hp, Quaternion.re_mul, hre _ x hx]
  ring

/-- A number which is at most the mean of a function is at most its quadratic mean. -/
theorem sq_le_integral_sq {b : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) (hb : 0 ≤ b)
    (h : b ≤ ∫ τ in (0 : ℝ)..1, g τ) : b ^ 2 ≤ ∫ τ in (0 : ℝ)..1, g τ ^ 2 := by
  have h1 : 0 ≤ ∫ τ in (0 : ℝ)..1, (g τ - b) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun τ _ => sq_nonneg _
  have h2 : ∫ τ in (0 : ℝ)..1, (g τ - b) ^ 2 =
      (∫ τ in (0 : ℝ)..1, g τ ^ 2) - 2 * b * (∫ τ in (0 : ℝ)..1, g τ) + b ^ 2 := by
    have e : ∀ τ, (g τ - b) ^ 2 = g τ ^ 2 - 2 * b * g τ + b ^ 2 := fun τ => by ring
    have i1 : IntervalIntegrable (fun τ => g τ ^ 2) volume 0 1 :=
      (hg.pow 2).intervalIntegrable_of_Icc zero_le_one
    have i2 : IntervalIntegrable (fun τ => 2 * b * g τ) volume 0 1 :=
      (hg.const_mul _).intervalIntegrable_of_Icc zero_le_one
    simp only [e]
    rw [intervalIntegral.integral_add (i1.sub i2) (by simp), intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul]
    simp
  nlinarith

/-- **A twisted section is bounded by its covariant derivatives along the two translations.** -/
theorem IsTwistedPair.norm_sq_le (h : IsTwistedPair J a s q) (hJ : IsOpen J)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (slab J)) (hc : ∀ k, IsHolonomy J a (s k) (q k) (c k))
    (hL : ∀ k, ∑ j, |s k j| ≤ L) (hx : x ∈ slab J) (hcx : ‖c 0 x * c 1 x + c 1 x * c 0 x‖ ≤ 1)
    {f : Space 4 → ℍ[ℝ]} (hf : ContDiffOn ℝ ∞ f (slab J)) (hre : (f x).re = 0)
    (hfs : ∀ k, f (x + s k) = q k * f x * (q k)⁻¹) :
    ‖f x‖ ^ 2 ≤ 2 * L ^ 2 * ∑ k, ∫ τ in (0 : ℝ)..1,
      ∑ j, ‖covD quaternionBracket a j f (x + τ • s k)‖ ^ 2 := by
  have hS := isOpen_slab hJ
  have hmem : ∀ k (τ : ℝ), x + τ • s k ∈ slab J := fun k τ =>
    add_smul_mem_slab (h.isTwistedTranslation k).apply_zero hx τ
  have hcont : ∀ k j, Continuous fun τ : ℝ => covD quaternionBracket a j f (x + τ • s k) :=
    fun k j => (contDiffOn_covD hS ha hf j).continuousOn.comp_continuous (by fun_prop) (hmem k)
  set g : Fin 2 → ℝ → ℝ := fun k τ =>
    ‖∑ j, s k j • covD quaternionBracket a j f (x + τ • s k)‖ with hg
  have hgc : ∀ k, Continuous (g k) := fun k =>
    (continuous_finsetSum _ fun j _ => (hcont k j).const_smul (s k j)).norm
  have h1 : ∀ k, ‖f x * c k x - c k x * f x‖ ≤ ∫ τ in (0 : ℝ)..1, g k τ := fun k => by
    simpa using (hc k).norm_commutator_le hf (ε := 1) x hx (by simpa using hfs k)
  have h2 : ‖f x‖ ≤ ∫ τ in (0 : ℝ)..1, (g 0 τ + g 1 τ) := by
    rw [intervalIntegral.integral_add ((hgc 0).intervalIntegrable _ _)
      ((hgc 1).intervalIntegrable _ _)]
    exact (norm_le_of_norm_anticommutator_le hre ((hc 0).norm_eq_one x hx)
      ((hc 1).norm_eq_one x hx) hcx).trans (add_le_add (h1 0) (h1 1))
  set G : Fin 2 → ℝ → ℝ := fun k τ => ∑ j, ‖covD quaternionBracket a j f (x + τ • s k)‖ ^ 2 with hG
  have hGc : ∀ k, Continuous (G k) := fun k =>
    continuous_finsetSum _ fun j _ => (hcont k j).norm.pow 2
  have h4 : ∀ k τ, g k τ ^ 2 ≤ L ^ 2 * G k τ := fun k τ => by
    have h0 : 0 ≤ G k τ := Finset.sum_nonneg fun j _ => by positivity
    have h5 : g k τ ≤ L * √(G k τ) := norm_sum_smul_le (hL k) (Real.sqrt_nonneg _) fun j =>
      Real.le_sqrt_of_sq_le (Finset.single_le_sum
        (f := fun j => ‖covD quaternionBracket a j f (x + τ • s k)‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ j))
    calc g k τ ^ 2 ≤ (L * √(G k τ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
      _ = L ^ 2 * G k τ := by rw [mul_pow, Real.sq_sqrt h0]
  refine (sq_le_integral_sq ((hgc 0).add (hgc 1)).continuousOn (norm_nonneg _) h2).trans ?_
  rw [Fin.sum_univ_two, ← intervalIntegral.integral_add ((hGc 0).intervalIntegrable _ _)
    ((hGc 1).intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    (((hgc 0).add (hgc 1)).pow 2 |>.intervalIntegrable _ _)
    ((((hGc 0).add (hGc 1)).const_mul _).intervalIntegrable _ _) fun τ _ => ?_
  show (g 0 τ + g 1 τ) ^ 2 ≤ 2 * L ^ 2 * (G 0 τ + G 1 τ)
  linarith [h4 0 τ, h4 1 τ, add_sq_le (a := g 0 τ) (b := g 1 τ)]

/-- **The curvature is bounded by its covariant derivatives**, on the average. -/
theorem IsTwistedPair.covNormSq_le (h : IsTwistedPair J a s q) (hJ : IsOpen J)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (slab J)) (hre : ∀ i, ∀ x ∈ slab J, (a i x).re = 0)
    (hc : ∀ k, IsHolonomy J a (s k) (q k) (c k)) (hL : ∀ k, ∑ j, |s k j| ≤ L) (hx : x ∈ slab J)
    (hcx : ‖c 0 x * c 1 x + c 1 x * c 0 x‖ ≤ 1) :
    covNormSq quaternionBracket a 0 x ≤ 2 * L ^ 2 *
      ∑ k, ∫ τ in (0 : ℝ)..1, covNormSq quaternionBracket a 1 (x + τ • s k) := by
  have hS := isOpen_slab hJ
  have hmem : ∀ k (τ : ℝ), x + τ • s k ∈ slab J := fun k τ =>
    add_smul_mem_slab (h.isTwistedTranslation k).apply_zero hx τ
  have h1 : ∀ I : Fin (0 + 2) → Fin 4, ‖covTensor quaternionBracket a 0 I x‖ ^ 2 ≤
      2 * L ^ 2 * ∑ k, ∫ τ in (0 : ℝ)..1,
        ∑ j, ‖covD quaternionBracket a j (covTensor quaternionBracket a 0 I) (x + τ • s k)‖ ^ 2 :=
    fun I => h.norm_sq_le hJ ha hc hL hx hcx (contDiffOn_covTensor hS ha 0 I)
      (re_curv hS ha hre _ _ hx) fun k => (h.isTwistedTranslation k).curv_add hJ ha _ _ hx
  refine (Finset.sum_le_sum fun I _ => h1 I).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← intervalIntegral.integral_finsetSum]
  · simp only [sum_norm_covD_sq]
  · intro I _
    refine Continuous.intervalIntegrable (continuous_finsetSum _ fun j _ => ?_) _ _
    exact ((contDiffOn_covD hS ha (contDiffOn_covTensor hS ha 0 I) j).continuousOn.comp_continuous
      (by fun_prop) (hmem k)).norm.pow 2

end FurtherProofs.PropertyP
