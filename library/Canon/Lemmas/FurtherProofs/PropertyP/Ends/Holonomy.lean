/-
The holonomy of a connection form along a translation under which it is twisted.
-/
import Canon.Lemmas.Gauge.RemovableSingularity.AxialGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.FlatInstanton
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Holonomy.Core

/-!
# The holonomy along a twisted translation

A connection form on a flat half cylinder or neck is a form `a` on a slab of four-space with
`a (x + s) = q a x q⁻¹` for some translations `s` of the slices.  Transport from `x` to `x + s`,
corrected by `q`, is a function `c` with values in the unit quaternions; where the curvature is
small it is nearly parallel.

## Main definitions

* `FurtherProofs.PropertyP.slab J`: the points with times in `J`.
* `FurtherProofs.PropertyP.IsTwistedTranslation J a s q`: the form `a` is twisted by `q`.
* `FurtherProofs.PropertyP.IsHolonomy J a s q c`: the function `c` is the holonomy along `s`.

## Main results

* `FurtherProofs.PropertyP.IsTwistedTranslation.isHolonomy`: the transport is the holonomy.
* `FurtherProofs.PropertyP.IsTwistedTranslation.exists_isHolonomy`: the holonomy exists.
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open Set Metric MeasureTheory Gauge.CurvatureEstimates Gauge.RadialGauge Gauge.RemovableSingularity

noncomputable section

namespace FurtherProofs.PropertyP

/-- The points of four-space with times in `J`. -/
def slab (J : Set ℝ) : Set (Space 4) :=
  {x | x 0 ∈ J}

variable {J : Set ℝ} {a : Fin 4 → Space 4 → ℍ[ℝ]} {s x : Space 4} {q : ℍ[ℝ]}

/-- The slab over an open set of times is open. -/
theorem isOpen_slab (hJ : IsOpen J) : IsOpen (slab J) :=
  hJ.preimage (EuclideanSpace.proj 0 : Space 4 →L[ℝ] ℝ).continuous

/-- Translations of the slices preserve the slab. -/
theorem add_smul_mem_slab (hs : s 0 = 0) (hx : x ∈ slab J) (τ : ℝ) : x + τ • s ∈ slab J := by
  simpa [slab, hs] using hx

/-- The component of a form along a vector. -/
def along (s : Space 4) (a : Fin 4 → Space 4 → ℍ[ℝ]) (x : Space 4) : ℍ[ℝ] :=
  ∑ j, s j • a j x

/-- The form `a` is twisted by `q` under the translation `s` of the slices. -/
structure IsTwistedTranslation (J : Set ℝ) (a : Fin 4 → Space 4 → ℍ[ℝ]) (s : Space 4)
    (q : ℍ[ℝ]) : Prop where
  apply_zero : s 0 = 0
  norm_eq_one : ‖q‖ = 1
  apply_add (i : Fin 4) : ∀ x ∈ slab J, a i (x + s) = q * a i x * q⁻¹

attribute [local instance] starModule_quaternion

/-- **The axial gauge** along a direction of the slices. -/
theorem exists_axialGauge (hJ : IsOpen J) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (slab J))
    (hre : ∀ i, ∀ x ∈ slab J, (a i x).re = 0) (hs : s 0 = 0) (hs0 : s ≠ 0) :
    ∃ u : Space 4 → ℍ[ℝ], ContDiffOn ℝ ∞ u (slab J) ∧ (∀ x ∈ slab J, ‖u x‖ = 1) ∧
      ∀ x ∈ slab J, fderiv ℝ u x s = -(along s a x * u x) := by
  set ℓ : Space 4 →L[ℝ] ℝ := (‖s‖ ^ 2)⁻¹ • innerSL ℝ s
  have hℓ : ℓ s = 1 := by
    have : ‖s‖ ^ 2 ≠ 0 := by simpa using hs0
    simp [ℓ, inv_mul_cancel₀ this]
  obtain ⟨u, hu, hu1, hd, -⟩ := exists_unitTransport (isOpen_slab hJ) hℓ
    (fun x hx τ _ => add_smul_mem_slab hs hx _)
    (ContDiffOn.sum fun j _ => (ha j).const_smul (s j) : ContDiffOn ℝ ∞ (along s a) (slab J))
    fun x hx => by simp [Fin.sum_univ_four, hre _ x hx]
  exact ⟨u, hu, hu1, hd⟩

/-- The derivative along a vector, in coordinates. -/
theorem fderiv_apply_eq_sum_pd {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : Space 4 → W) (x s : Space 4) : fderiv ℝ f x s = ∑ j, s j • pd j f x := by
  have h : s = ∑ j, s j • basisVec j := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr s]
    simp
  conv_lhs => rw [h]
  simp [pd]

/-- The mean value inequality along a segment. -/
theorem norm_sub_le_of_norm_fderiv_apply_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : Space 4 → W} {m : ℝ} (hg : ∀ τ ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ g (x + τ • s))
    (hm : ∀ τ ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ g (x + τ • s) s‖ ≤ m) : ‖g (x + s) - g x‖ ≤ m := by
  have hl : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => x + τ • s) s τ := fun τ => by
    simpa using ((hasDerivAt_id τ).smul_const s).const_add x
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun τ : ℝ => g (x + τ • s))
    (f' := fun τ => fderiv ℝ g (x + τ • s) s) (C := m)
    (fun τ hτ => ((hg τ hτ).hasFDerivAt.comp_hasDerivAt τ (hl τ)).hasDerivWithinAt)
    fun τ hτ => hm τ (Ico_subset_Icc_self hτ)
  simpa using h

/-- The conjugate of a smooth function is smooth. -/
theorem contDiffOn_star {S : Set (Space 4)} {u : Space 4 → ℍ[ℝ]} (hu : ContDiffOn ℝ ∞ u S) :
    ContDiffOn ℝ ∞ (fun x => star (u x)) S :=
  (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.comp_contDiffOn hu

/-- The components of a smooth form in a smooth gauge are smooth. -/
theorem contDiffOn_transformed {S : Set (Space 4)} (hS : IsOpen S) {u A : Space 4 → ℍ[ℝ]}
    (hu : ContDiffOn ℝ ∞ u S) (hA : ContDiffOn ℝ ∞ A S) (v : Space 4) :
    ContDiffOn ℝ ∞ (transformed u A v) S :=
  (((contDiffOn_star hu).mul hA).mul hu).add
    ((contDiffOn_star hu).mul ((hu.fderiv_of_isOpen hS (by simp)).clm_apply contDiffOn_const))

/-- In the axial gauge the derivative of a component along the axis is the curvature. -/
theorem fderiv_transformed_axial (hJ : IsOpen J) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (slab J))
    {u : Space 4 → ℍ[ℝ]} (hu : ContDiffOn ℝ ∞ u (slab J)) (hu1 : ∀ x ∈ slab J, ‖u x‖ = 1)
    (hd : ∀ x ∈ slab J, fderiv ℝ u x s = -(along s a x * u x)) (i : Fin 4) (hx : x ∈ slab J) :
    fderiv ℝ (transformed u (a i) (basisVec i)) x s =
      star (u x) * (∑ j, s j • curv quaternionBracket a j i x) * u x := by
  have hS := isOpen_slab hJ
  have huU : ∀ x ∈ slab J, u x ∈ unitary ℍ[ℝ] := fun x hx => mem_unitary_of_norm (hu1 x hx)
  have hd' : ∀ {φ : Space 4 → ℍ[ℝ]}, ContDiffOn ℝ ∞ φ (slab J) → DifferentiableAt ℝ φ x :=
    fun hφ => differentiableAt_of_contDiffOn hS hφ hx
  have hA : ContDiffOn ℝ ∞ (along s a) (slab J) :=
    ContDiffOn.sum fun j _ => (ha j).const_smul (s j)
  have h0 : EqOn (transformed u (along s a) s) (fun _ => 0) (slab J) := fun y hy => by
    simp [transformed, hd y hy, mul_assoc]
  have h := curvature_transformed hS (hu.of_le (WithTop.coe_le_coe.2 le_top)) (hd' hA)
    (hd' (ha i)) huU hx s (basisVec i)
  rw [h0 hx, (Filter.eventuallyEq_of_mem (hS.mem_nhds hx) h0).fderiv_eq] at h
  simp only [fderiv_const_apply, zero_apply, sub_zero, zero_mul, mul_zero, add_zero] at h
  rw [h, conj]
  congr 2
  rw [fderiv_apply_eq_sum_pd]
  have h1 : fderiv ℝ (along s a) x (basisVec i) = ∑ j, s j • pd i (a j) x := by
    refine (pd_sum (f := fun j y => s j • a j y) Finset.univ
      (fun j _ => (hd' (ha j)).const_smul (s j)) i).trans (Finset.sum_congr rfl fun j _ => ?_)
    simp [pd, fderiv_fun_const_smul (hd' (ha j))]
  rw [h1]
  simp only [along, curv, quaternionBracket_apply, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

/-- The change along a segment is at most the integral of the derivative. -/
theorem norm_sub_le_integral_norm_fderiv_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {S : Set (Space 4)} (hS : IsOpen S) {g : Space 4 → W}
    (hg : ContDiffOn ℝ ∞ g S) (hx : ∀ τ ∈ Icc (0 : ℝ) 1, x + τ • s ∈ S) :
    ‖g (x + s) - g x‖ ≤ ∫ τ in (0 : ℝ)..1, ‖fderiv ℝ g (x + τ • s) s‖ := by
  have hl : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => x + τ • s) s τ := fun τ => by
    simpa using ((hasDerivAt_id τ).smul_const s).const_add x
  have hc : ContinuousOn (fun τ : ℝ => fderiv ℝ g (x + τ • s) s) (Icc 0 1) :=
    ((hg.fderiv_of_isOpen (m := ∞) hS (by simp)).clm_apply contDiffOn_const).continuousOn.comp
      (by fun_prop) hx
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ : ℝ => g (x + τ • s))
    (f' := fun τ => fderiv ℝ g (x + τ • s) s) (a := 0) (b := 1)
    (fun τ hτ => (differentiableAt_of_contDiffOn hS hg (hx τ (by
      rwa [uIcc_of_le zero_le_one] at hτ))).hasFDerivAt.comp_hasDerivAt τ (hl τ))
    (hc.intervalIntegrable_of_Icc zero_le_one)
  simp only [one_smul, zero_smul, add_zero] at h
  rw [← h]
  exact intervalIntegral.norm_integral_le_integral_norm zero_le_one

/-- The function `c` is the holonomy along a translation `s` under which the form `a` is twisted
by `q`: the transport from `x` to `x + s`, followed by `q⁻¹`.  It is nearly parallel where the
curvature is small, and it nearly commutes with the sections which are nearly parallel. -/
structure IsHolonomy (J : Set ℝ) (a : Fin 4 → Space 4 → ℍ[ℝ]) (s : Space 4) (q : ℍ[ℝ])
    (c : Space 4 → ℍ[ℝ]) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ c (slab J)
  norm_eq_one : ∀ x ∈ slab J, ‖c x‖ = 1
  apply_add {s' : Space 4} {q' : ℍ[ℝ]} (h : IsTwistedTranslation J a s' q') :
    ∀ x ∈ slab J, c (x + s') = q⁻¹ * q' * q * c x * q'⁻¹
  norm_covD_le_integral (i : Fin 4) : ∀ x ∈ slab J, ‖covD quaternionBracket a i c x‖ ≤
    ∫ τ in (0 : ℝ)..1, ‖∑ j, s j • curv quaternionBracket a j i (x + τ • s)‖
  norm_commutator_le {f : Space 4 → ℍ[ℝ]} (hf : ContDiffOn ℝ ∞ f (slab J)) {ε : ℝ} :
    ∀ x ∈ slab J, f (x + s) = ε • (q * f x * q⁻¹) →
      ‖ε • (f x * c x) - c x * f x‖ ≤
        ∫ τ in (0 : ℝ)..1, ‖∑ j, s j • covD quaternionBracket a j f (x + τ • s)‖

/-- The holonomy is nearly parallel where the curvature is small. -/
theorem IsHolonomy.norm_covD_le {c : Space 4 → ℍ[ℝ]} (h : IsHolonomy J a s q c) (i : Fin 4) {m : ℝ} :
    ∀ x ∈ slab J,
      (∀ τ ∈ Icc (0 : ℝ) 1, ‖∑ j, s j • curv quaternionBracket a j i (x + τ • s)‖ ≤ m) →
      ‖covD quaternionBracket a i c x‖ ≤ m := fun x hx hm => by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun τ : ℝ => ‖∑ j, s j • curv quaternionBracket a j i (x + τ • s)‖) (C := m)
    fun τ hτ => (norm_norm _).trans_le (hm τ (by
      rw [uIoc_of_le zero_le_one] at hτ
      exact Ioc_subset_Icc_self hτ))
  rw [sub_zero, abs_one, mul_one] at h1
  exact (h.norm_covD_le_integral i x hx).trans ((le_abs_self _).trans h1)

/-- **The transport from `x` to `x + s`**, in the axial gauge, is the holonomy. -/
theorem IsTwistedTranslation.isHolonomy (h : IsTwistedTranslation J a s q) (hJ : IsOpen J)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (slab J)) {u : Space 4 → ℍ[ℝ]}
    (hu : ContDiffOn ℝ ∞ u (slab J)) (hu1 : ∀ x ∈ slab J, ‖u x‖ = 1)
    (hd : ∀ x ∈ slab J, fderiv ℝ u x s = -(along s a x * u x)) :
    IsHolonomy J a s q fun x => q⁻¹ * u (x + s) * star (u x) := by
  have hS := isOpen_slab hJ
  have hmem : ∀ x ∈ slab J, ∀ τ : ℝ, x + τ • s ∈ slab J := fun x hx τ =>
    add_smul_mem_slab h.apply_zero hx τ
  have hmem1 : ∀ x ∈ slab J, x + s ∈ slab J := fun x hx => by simpa using hmem x hx 1
  have hu0 : ∀ x ∈ slab J, u x ≠ 0 := fun x hx => norm_ne_zero_iff.1 (by simp [hu1 x hx])
  have hq0 : q ≠ 0 := norm_ne_zero_iff.1 (by simp [h.norm_eq_one])
  have huU : ∀ x ∈ slab J, u x ∈ unitary ℍ[ℝ] := fun x hx => mem_unitary_of_norm (hu1 x hx)
  refine ⟨?_, fun x hx => ?_, fun h' x hx => ?_, fun i x hx => ?_, fun hf ε x hx hfx => ?_⟩
  · refine (contDiffOn_const.mul (hu.comp (contDiff_id.add contDiff_const).contDiffOn hmem1)).mul ?_
    exact contDiffOn_star hu
  · simp [hu1 _ hx, hu1 _ (hmem1 x hx), h.norm_eq_one]
  · rename_i s' q'
    have hq0' : q' ≠ 0 := norm_ne_zero_iff.1 (by simp [h'.norm_eq_one])
    have hmem' : ∀ x ∈ slab J, x + s' ∈ slab J := fun x hx => by
      simpa using add_smul_mem_slab h'.apply_zero hx 1
    have hw : ∀ y ∈ slab J, HasFDerivAt (fun y => q'⁻¹ * u (y + s') * q')
        ((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] q'⁻¹ q').comp (fderiv ℝ u (y + s'))) y :=
      fun y hy => (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] q'⁻¹ q').hasFDerivAt.comp y
        ((hasFDerivAt_comp_add_right s').2
          (differentiableAt_of_contDiffOn hS hu (hmem' y hy)).hasFDerivAt)
    have hk : star (u (x + s)) * (q'⁻¹ * u (x + s + s') * q') =
        star (u x) * (q'⁻¹ * u (x + s') * q') := by
      refine sub_eq_zero.1 (norm_le_zero_iff.1 (norm_sub_le_of_norm_fderiv_apply_le
        (g := fun y => star (u y) * (q'⁻¹ * u (y + s') * q')) (fun τ _ => ?_) fun τ _ => ?_))
      · exact (differentiableAt_of_contDiffOn hS hu (hmem x hx τ)).star.fun_mul
          (hw _ (hmem x hx τ)).differentiableAt
      · have hy := hmem x hx τ
        set y := x + τ • s
        have hA : along s a (y + s') = q' * along s a y * q'⁻¹ := by
          simp only [along, h'.apply_add _ y hy, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc,
            mul_smul_comm]
        have hUy := Unitary.mem_iff.1 (huU y hy)
        rw [fderiv_mul_apply (differentiableAt_of_contDiffOn hS hu hy).star
          (hw y hy).differentiableAt, (hw y hy).fderiv, fderiv_star_apply_of_unitary hS
          (differentiableAt_of_contDiffOn hS hu hy) huU hy, hd y hy]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
          hd _ (hmem' y hy), hA]
        refine (norm_eq_zero.2 ?_).le
        have e1 : u y * star (u y) = 1 := hUy.2
        simp [mul_assoc, e1, hq0']
    have e1 : q'⁻¹ * u (x + s + s') * q' = u (x + s) * star (u x) * (q'⁻¹ * u (x + s') * q') := by
      rw [mul_assoc (u (x + s)), ← hk, ← mul_assoc (u (x + s)),
        (Unitary.mem_iff.1 (huU _ (hmem1 x hx))).2, one_mul]
    have e2 : u (x + s + s') = q' * (u (x + s) * star (u x)) * q'⁻¹ * u (x + s') := by
      calc u (x + s + s') = q' * (q'⁻¹ * u (x + s + s') * q') * q'⁻¹ := by
            simp [mul_assoc, hq0']
        _ = _ := by
            rw [e1]
            simp [mul_assoc, hq0']
    rw [add_right_comm x s' s, e2]
    have e3 := (Unitary.mem_iff.1 (huU _ (hmem' x hx))).2
    simp only [mul_assoc, e3, mul_one]
    simp [hq0]
  · have hUx := Unitary.mem_iff.1 (huU x hx)
    have hUs := Unitary.mem_iff.1 (huU _ (hmem1 x hx))
    have hdx := differentiableAt_of_contDiffOn hS hu hx
    have hds := differentiableAt_of_contDiffOn hS hu (hmem1 x hx)
    have hds' : HasFDerivAt (fun y => u (y + s)) (fderiv ℝ u (x + s)) x :=
      (hasFDerivAt_comp_add_right s).2 hds.hasFDerivAt
    have hc : pd i (fun y => q⁻¹ * u (y + s) * star (u y)) x =
        q⁻¹ * fderiv ℝ u (x + s) (basisVec i) * star (u x) -
          q⁻¹ * u (x + s) * (star (u x) * fderiv ℝ u x (basisVec i) * star (u x)) := by
      rw [pd, fderiv_mul_apply ((hds'.differentiableAt).const_mul _) hdx.star,
        fderiv_star_apply_of_unitary hS hdx huU hx, fderiv_const_mul hds'.differentiableAt,
        hds'.fderiv]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_neg]
      abel
    have key : covD quaternionBracket a i (fun y => q⁻¹ * u (y + s) * star (u y)) x =
        q⁻¹ * u (x + s) * (transformed u (a i) (basisVec i) (x + s) -
          transformed u (a i) (basisVec i) x) * star (u x) := by
      have h1 : ∀ p : ℍ[ℝ], p * u (x + s) * star (u (x + s)) = p := fun p => by
        rw [mul_assoc, hUs.2, mul_one]
      have h2 : ∀ p : ℍ[ℝ], p * u x * star (u x) = p := fun p => by rw [mul_assoc, hUx.2, mul_one]
      have h3 : q⁻¹ * q = 1 := inv_mul_cancel₀ hq0
      rw [covD, hc, quaternionBracket_apply]
      simp only [transformed, h.apply_add i x hx, mul_sub, sub_mul, mul_add, add_mul, ← mul_assoc,
        h1, h2, h3, one_mul]
      abel
    rw [key, norm_mul, norm_mul, norm_mul, norm_star, norm_inv, h.norm_eq_one, hu1 _ hx,
      hu1 _ (hmem1 x hx), inv_one, one_mul, one_mul, mul_one]
    refine (norm_sub_le_integral_norm_fderiv_apply hS (contDiffOn_transformed hS hu (ha i) _)
      fun τ _ => hmem x hx τ).trans_eq (intervalIntegral.integral_congr fun τ _ => ?_)
    show ‖fderiv ℝ (transformed u (a i) (basisVec i)) (x + τ • s) s‖ = _
    rw [fderiv_transformed_axial hJ ha hu hu1 hd i (hmem x hx τ), norm_mul, norm_mul, norm_star,
      hu1 _ (hmem x hx τ), one_mul, mul_one]
  · rename_i f
    have hUx := Unitary.mem_iff.1 (huU x hx)
    have hUs := Unitary.mem_iff.1 (huU _ (hmem1 x hx))
    have hg : ContDiffOn ℝ ∞ (conj u f) (slab J) := ((contDiffOn_star hu).mul hf).mul hu
    have key : ε • (f x * (q⁻¹ * u (x + s) * star (u x))) - q⁻¹ * u (x + s) * star (u x) * f x =
        q⁻¹ * u (x + s) * (conj u f (x + s) - conj u f x) * star (u x) := by
      have h1 : ∀ p : ℍ[ℝ], p * u (x + s) * star (u (x + s)) = p := fun p => by
        rw [mul_assoc, hUs.2, mul_one]
      have h2 : ∀ p : ℍ[ℝ], p * u x * star (u x) = p := fun p => by rw [mul_assoc, hUx.2, mul_one]
      have h3 : q⁻¹ * q = 1 := inv_mul_cancel₀ hq0
      simp only [conj, hfx, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, h1, h2,
        h3, one_mul]
    rw [key, norm_mul, norm_mul, norm_mul, norm_star, norm_inv, h.norm_eq_one, hu1 _ hx,
      hu1 _ (hmem1 x hx), inv_one, one_mul, one_mul, mul_one]
    refine (norm_sub_le_integral_norm_fderiv_apply hS hg fun τ _ => hmem x hx τ).trans_eq ?_
    refine intervalIntegral.integral_congr fun τ _ => ?_
    have hy := hmem x hx τ
    have h1 := fderiv_conj_add_bracket (A := along s a) hS
      (differentiableAt_of_contDiffOn hS hu hy) (differentiableAt_of_contDiffOn hS hf hy) huU hy s
    have h0 : transformed u (along s a) s (x + τ • s) = 0 := by
      simp [transformed, hd _ hy, mul_assoc]
    rw [h0, zero_mul, mul_zero, sub_zero, add_zero] at h1
    have h2 : ∑ j, s j • covD quaternionBracket a j f (x + τ • s) =
        fderiv ℝ f (x + τ • s) s + (along s a (x + τ • s) * f (x + τ • s) -
          f (x + τ • s) * along s a (x + τ • s)) := by
      rw [fderiv_apply_eq_sum_pd]
      simp only [covD, along, quaternionBracket_apply, smul_add, smul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    show ‖fderiv ℝ (conj u f) (x + τ • s) s‖ = ‖∑ j, s j • covD quaternionBracket a j f (x + τ • s)‖
    rw [h1, h2, conj, norm_mul, norm_mul, norm_star, hu1 _ hy, one_mul, mul_one]

/-- **The holonomy exists.** -/
theorem IsTwistedTranslation.exists_isHolonomy (h : IsTwistedTranslation J a s q) (hJ : IsOpen J)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) (slab J)) (hre : ∀ i, ∀ x ∈ slab J, (a i x).re = 0)
    (hs0 : s ≠ 0) : ∃ c, IsHolonomy J a s q c :=
  let ⟨_, hu, hu1, hd⟩ := exists_axialGauge hJ ha hre h.apply_zero hs0
  ⟨_, h.isHolonomy hJ ha hu hu1 hd⟩

end FurtherProofs.PropertyP
