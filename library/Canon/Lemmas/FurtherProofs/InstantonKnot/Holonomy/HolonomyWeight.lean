/-
Invariant functions of unit quaternions and the weights of their variables.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Dual
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary

/-!
# Weights of invariant functions

A smooth function of finitely many quaternions which is invariant under simultaneous conjugation by
unit quaternions changes, when one variable is moved by an imaginary quaternion from the right, by
the inner product with a weight.  The weights are equivariant.

## Main definitions

* `FurtherProofs.InstantonKnot.startWeight`: the weight of a variable.
* `FurtherProofs.InstantonKnot.holonomyWeight`: the weight carried once around.

## Main results

* `FurtherProofs.InstantonKnot.sum_inner_startWeight_conj`: the identity from invariance.
* `FurtherProofs.InstantonKnot.holonomyWeight_conj`: the weights are equivariant.
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open FurtherProofs.PropertyP (imaginaryPart imaginaryPart_apply conjugation conjugation_apply)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {ι : Type*} [DecidableEq ι] (f : (ι → ℍ[ℝ]) → ℝ)

/-- The gradient of a function in one of its variables. -/
def slotGradient (k : ι) (x : ι → ℍ[ℝ]) : ℍ[ℝ] :=
  (InnerProductSpace.toDual ℝ ℍ[ℝ]).symm
    (fderiv ℝ f x ∘L ContinuousLinearMap.single ℝ (fun _ : ι => ℍ[ℝ]) k)

theorem inner_slotGradient (k : ι) (x : ι → ℍ[ℝ]) (v : ℍ[ℝ]) :
    ⟪slotGradient f k x, v⟫ = fderiv ℝ f x (Pi.single k v) :=
  InnerProductSpace.toDual_symm_apply

/-- The weight of the `k`-th variable. -/
def startWeight (k : ι) (x : ι → ℍ[ℝ]) : ℍ[ℝ] :=
  -(star (x k) * slotGradient f k x).im

/-- The weight of the `k`-th variable, carried around by the variable. -/
def holonomyWeight (k : ι) (x : ι → ℍ[ℝ]) : ℍ[ℝ] :=
  star (x k) * startWeight f k x * x k

/-- The inner product with an imaginary quaternion. -/
theorem inner_im_left (a : ℍ[ℝ]) {v : ℍ[ℝ]} (hv : v.re = 0) : ⟪a.im, v⟫ = ⟪a, v⟫ := by
  simp [Quaternion.inner_def, Quaternion.re_mul, hv]

theorem inner_mul_left_eq (a b c : ℍ[ℝ]) : ⟪a * b, c⟫ = ⟪b, star a * c⟫ := by
  simp [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  ring

theorem inner_mul_right_eq (a b c : ℍ[ℝ]) : ⟪a * b, c⟫ = ⟪a, c * star b⟫ := by
  simp [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  ring

/-- **The weight represents the derivative.** -/
theorem inner_startWeight (k : ι) (x : ι → ℍ[ℝ]) {v : ℍ[ℝ]} (hv : v.re = 0) :
    ⟪startWeight f k x, v⟫ = -fderiv ℝ f x (Pi.single k (x k * v)) := by
  rw [startWeight, inner_neg_left, inner_im_left _ hv, inner_mul_left_eq, star_star,
    inner_slotGradient]

theorem re_startWeight (k : ι) (x : ι → ℍ[ℝ]) : (startWeight f k x).re = 0 := by
  simp [startWeight]

variable [Fintype ι]

theorem contDiff_slotGradient (hf : ContDiff ℝ ∞ f) (k : ι) : ContDiff ℝ ∞ (slotGradient f k) :=
  (InnerProductSpace.toDual ℝ ℍ[ℝ]).symm.contDiff.comp
    ((hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const)

theorem contDiff_startWeight (hf : ContDiff ℝ ∞ f) (k : ι) : ContDiff ℝ ∞ (startWeight f k) :=
  (imaginaryPart.contDiff.comp ((conjugation.contDiff.comp (contDiff_apply ℝ ℍ[ℝ] k)).mul
    (contDiff_slotGradient f hf k))).neg

theorem contDiff_holonomyWeight (hf : ContDiff ℝ ∞ f) (k : ι) :
    ContDiff ℝ ∞ (holonomyWeight f k) :=
  ((conjugation.contDiff.comp (contDiff_apply ℝ ℍ[ℝ] k)).mul (contDiff_startWeight f hf k)).mul
    (contDiff_apply ℝ ℍ[ℝ] k)

/-- The imaginary part of a conjugate. -/
theorem im_conj {u : ℍ[ℝ]} (hu : ‖u‖ = 1) (a : ℍ[ℝ]) :
    (u * a * star u).im = u * a.im * star u := by
  have h1 : u * star u = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu]
    simp
  have h2 : (u * a.im * star u).re = 0 := by
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    ring
  conv_lhs => rw [← a.re_add_im, mul_add, add_mul, ← Quaternion.coe_commutes a.re u, mul_assoc, h1]
  rw [mul_one, Quaternion.im_add, Quaternion.im_coe, zero_add, PropertyP.eq_im h2]

variable {f}

section Invariant

variable (hf : ContDiff ℝ ∞ f)
  (hinv : ∀ u : ℍ[ℝ], ‖u‖ = 1 → ∀ x, f (fun k => u * x k * star u) = f x)

include hf hinv

omit [DecidableEq ι] in
/-- The derivative of an invariant function at a conjugate. -/
theorem fderiv_conj {u : ℍ[ℝ]} (hu : ‖u‖ = 1) (x v : ι → ℍ[ℝ]) :
    fderiv ℝ f (fun k => u * x k * star u) (fun k => u * v k * star u) = fderiv ℝ f x v := by
  let C : (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] := ContinuousLinearMap.pi fun k =>
    ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] u (star u) ∘L ContinuousLinearMap.proj k
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have h1 : f ∘ C = f := funext fun x => hinv u hu x
  have h2 := (hd (C x)).hasFDerivAt.comp x C.hasFDerivAt
  rw [h1] at h2
  exact (congrArg (fun L => L v) h2.fderiv).symm

theorem startWeight_conj {u : ℍ[ℝ]} (hu : ‖u‖ = 1) (k : ι) (x : ι → ℍ[ℝ]) :
    startWeight f k (fun j => u * x j * star u) = u * startWeight f k x * star u := by
  have h1 : star u * u = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hu]
    simp
  have h1' : u * star u = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu]
    simp
  have h2 : slotGradient f k (fun j => u * x j * star u) = u * slotGradient f k x * star u := by
    refine ext_inner_right ℝ fun v => ?_
    have h3 : Pi.single k v = fun j =>
        u * (Pi.single k (star u * v * u) : ι → ℍ[ℝ]) j * star u := by
      funext j
      rcases eq_or_ne j k with rfl | hj
      · rw [Pi.single_eq_same, Pi.single_eq_same]
        simp only [mul_assoc]
        rw [h1', mul_one, ← mul_assoc, h1', one_mul]
      · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, mul_zero, zero_mul]
    rw [inner_slotGradient, h3, fderiv_conj hf hinv hu, inner_mul_right_eq, inner_mul_left_eq,
      inner_slotGradient, star_star, mul_assoc]
  rw [startWeight, h2, startWeight, mul_neg, neg_mul, ← im_conj hu]
  congr 2
  rw [star_mul, star_mul, star_star]
  simp only [mul_assoc]
  rw [← mul_assoc (star u) u, h1, one_mul]

/-- **The weights are equivariant.** -/
theorem holonomyWeight_conj {u : ℍ[ℝ]} (hu : ‖u‖ = 1) (k : ι) (x : ι → ℍ[ℝ]) :
    holonomyWeight f k (fun j => u * x j * star u) = u * holonomyWeight f k x * star u := by
  have h1 : star u * u = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hu]
    simp
  have h2 (a b c : ℍ[ℝ]) : star (u * a * star u) * (u * b * star u) * (u * c * star u) =
      u * (star a * b * c) * star u := by
    rw [star_mul, star_mul, star_star]
    simp only [mul_assoc]
    rw [← mul_assoc (star u) u, h1, one_mul, ← mul_assoc (star u) u, h1, one_mul]
  rw [holonomyWeight, startWeight_conj hf hinv hu, h2, holonomyWeight]

omit [DecidableEq ι] in
/-- The derivative of an invariant function along a conjugation vanishes. -/
theorem fderiv_commutator (x : ι → ℍ[ℝ]) {v : ℍ[ℝ]} (hv : v.re = 0) :
    fderiv ℝ f x (fun k => v * x k - x k * v) = 0 := by
  let c (s : ℝ) (k : ι) : ℍ[ℝ] :=
    (1 + s ^ 2 * ‖v‖ ^ 2)⁻¹ • ((1 + s • v) * x k * (1 - s • v))
  have hc (s : ℝ) : f (c s) = f x := by
    set w : ℍ[ℝ] := 1 + s • v with hw
    have hs : star w = 1 - s • v := by
      rw [hw, star_add, star_one, Quaternion.star_smul, Quaternion.star_eq_neg.2 hv, smul_neg,
        sub_eq_add_neg]
    have hn : ‖w‖ ^ 2 = 1 + s ^ 2 * ‖v‖ ^ 2 := by
      rw [hw, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_right]
      simp [Quaternion.inner_def, hv]
    have h0 : ‖w‖ ≠ 0 := fun h => by
      rw [h] at hn
      nlinarith [sq_nonneg (s * ‖v‖)]
    have hu : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
    refine (congrArg f (funext fun k => ?_)).trans (hinv _ hu x)
    rw [Quaternion.star_smul, hs, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq,
      inv_pow, hn]
  have h1 : HasDerivAt c (fun k => v * x k - x k * v) 0 := by
    refine hasDerivAt_pi.2 fun k => ?_
    have h2 : HasDerivAt (fun s : ℝ => (1 + s ^ 2 * ‖v‖ ^ 2)⁻¹) 0 0 := by
      have h3 := (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v‖ ^ 2)).const_add 1).inv (by simp)
      exact h3.congr_deriv (by simp)
    have h3 : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    refine (h2.smul (((h3.const_add 1).mul_const (x k)).mul (h3.const_sub 1))).congr_deriv ?_
    simp [sub_eq_add_neg]
  have h0 : c 0 = x := funext fun k => by simp [c]
  have h2 := (h0 ▸ (hf.differentiable (by simp) x).hasFDerivAt :
    HasFDerivAt f (fderiv ℝ f x) (c 0)).comp_hasDerivAt 0 h1
  exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (hc s).symm)).unique
    (hasDerivAt_const 0 (f x))

/-- **The identity from invariance.** -/
theorem sum_inner_startWeight_conj {x : ι → ℍ[ℝ]} (hx : ∀ k, ‖x k‖ = 1) {v : ℍ[ℝ]}
    (hv : v.re = 0) :
    ∑ k, ⟪startWeight f k x, star (x k) * v * x k⟫ = ∑ k, ⟪startWeight f k x, v⟫ := by
  have h1 (k : ι) : x k * star (x k) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hx]
    simp
  have h2 (k : ι) : ⟪startWeight f k x, star (x k) * v * x k⟫ =
      -fderiv ℝ f x (Pi.single k (v * x k)) := by
    have h3 : (star (x k) * v * x k).re = 0 := by
      simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hv]
      ring
    rw [inner_startWeight f k x h3, ← mul_assoc, ← mul_assoc, h1, one_mul]
  have h3 := fderiv_commutator hf hinv x hv
  rw [show (fun k => v * x k - x k * v) = (fun k => v * x k) - fun k => x k * v from rfl, map_sub,
    sub_eq_zero, ← Finset.univ_sum_single fun k => v * x k,
    ← Finset.univ_sum_single fun k => x k * v, map_sum, map_sum] at h3
  simp only [h2, inner_startWeight f _ x hv, Finset.sum_neg_distrib, h3]

/-- A quaternion which intertwines unit quaternions up to errors intertwines the weights up to the
errors. -/
theorem norm_mul_holonomyWeight_sub_le {k : ι} {C : ℝ} (hC : ∀ y : ι → ℍ[ℝ], ‖y‖ ≤ 1 →
    ‖fderiv ℝ (holonomyWeight f k) y‖ ≤ C) (φ : ℍ[ℝ]) {x x' : ι → ℍ[ℝ]} (hx : ∀ j, ‖x j‖ = 1)
    (hx' : ∀ j, ‖x' j‖ = 1) : ‖φ * holonomyWeight f k x - holonomyWeight f k x' * φ‖ ≤
      C * ∑ j, ‖φ * x j - x' j * φ‖ := by
  rcases eq_or_ne φ 0 with rfl | hφ
  · simp
  have hφ0 : ‖φ‖ ≠ 0 := norm_ne_zero_iff.2 hφ
  set u : ℍ[ℝ] := ‖φ‖⁻¹ • φ with hu_def
  have hu : ‖u‖ = 1 := by rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hφ0]
  have hφu : φ = ‖φ‖ • u := by rw [hu_def, smul_smul, mul_inv_cancel₀ hφ0, one_smul]
  have h1 : star u * u = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hu]
    simp
  have h2 (a b : ℍ[ℝ]) : ‖φ * a - b * φ‖ = ‖φ‖ * ‖u * a * star u - b‖ := by
    have h3 : φ * a - b * φ = ‖φ‖ • ((u * a * star u - b) * u) := by
      conv_lhs => rw [hφu]
      rw [sub_mul, mul_assoc (u * a), h1, mul_one, smul_sub, smul_mul_assoc, mul_smul_comm]
    rw [h3, norm_smul, norm_norm, norm_mul, hu, mul_one]
  have hb (y : ι → ℍ[ℝ]) (hy : ∀ j, ‖y j‖ = 1) : y ∈ Metric.closedBall (0 : ι → ℍ[ℝ]) 1 :=
    mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (hy j).le)
  have h4 := (convex_closedBall (0 : ι → ℍ[ℝ]) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (contDiff_holonomyWeight f hf k).differentiable (by simp) y)
    (fun y hy => hC y (mem_closedBall_zero_iff.1 hy)) (hb x' hx')
    (hb (fun j => u * x j * star u) fun j => by rw [norm_mul, norm_mul, norm_star, hu, hx]; simp)
  rw [holonomyWeight_conj hf hinv hu] at h4
  have h5 : ∑ j, ‖φ * x j - x' j * φ‖ = ‖φ‖ * ∑ j, ‖u * x j * star u - x' j‖ := by
    simp only [h2, Finset.mul_sum]
  rw [h2, h5, mul_left_comm]
  have hC0 : 0 ≤ C := (norm_nonneg (fderiv ℝ (holonomyWeight f k) 0)).trans (hC 0 (by simp))
  refine mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left ?_ hC0)) (norm_nonneg _)
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun j =>
    Finset.single_le_sum (f := fun j => ‖u * x j * star u - x' j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)

/-- The same for weights which are carried on by unit quaternions. -/
theorem norm_mul_carried_sub_le {k : ι} {C D : ℝ} (hC : ∀ y : ι → ℍ[ℝ], ‖y‖ ≤ 1 →
    ‖fderiv ℝ (holonomyWeight f k) y‖ ≤ C) (hD : ∀ y, ‖y‖ ≤ 1 → ‖holonomyWeight f k y‖ ≤ D)
    (φ φ' : ℍ[ℝ]) {z z' : ℍ[ℝ]} {x x' : ι → ℍ[ℝ]} (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1)
    (hx : ∀ j, ‖x j‖ = 1) (hx' : ∀ j, ‖x' j‖ = 1) :
    ‖φ' * (z * holonomyWeight f k x * star z) - z' * holonomyWeight f k x' * star z' * φ'‖ ≤
      (2 * D + C) * (‖φ' * z - z' * φ‖ + ∑ j, ‖φ * x j - x' j * φ‖) := by
  have hz1 : z * star z = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hz]
    simp
  have hz1' : star z' * z' = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hz']
    simp
  have h2 := norm_mul_holonomyWeight_sub_le hf hinv hC φ hx hx'
  have h3 := hD x ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (hx j).le)
  have h4 := hD x' ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (hx' j).le)
  set W := holonomyWeight f k x
  set W' := holonomyWeight f k x'
  have h1 : φ' * (z * W * star z) - z' * W' * star z' * φ' =
      (φ' * z - z' * φ) * W * star z + z' * (φ * W - W' * φ) * star z -
        z' * W' * star z' * (φ' * z - z' * φ) * star z := by
    have e1 : z' * W' * star z' * (φ' * z - z' * φ) * star z =
        z' * W' * star z' * φ' * (z * star z) - z' * W' * (star z' * z') * φ * star z := by
      noncomm_ring
    rw [e1, hz1, hz1']
    noncomm_ring
  have hn : ‖star z‖ = 1 := by rw [norm_star, hz]
  have hn' : ‖star z'‖ = 1 := by rw [norm_star, hz']
  rw [h1]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul, hn, hn', hz', mul_one, one_mul]
  have h5 : 0 ≤ ‖φ' * z - z' * φ‖ := norm_nonneg _
  have h6 : 0 ≤ ∑ j, ‖φ * x j - x' j * φ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hC0 : 0 ≤ C := (norm_nonneg (fderiv ℝ (holonomyWeight f k) 0)).trans (hC 0 (by simp))
  nlinarith [mul_le_mul_of_nonneg_left h3 h5, mul_le_mul_of_nonneg_right h4 h5,
    mul_nonneg hC0 h5, mul_nonneg ((norm_nonneg W).trans h3) h6]

/-- The same with a constant for all quaternions. -/
theorem exists_norm_mul_carried_sub_le (k : ι) : ∃ C, 0 ≤ C ∧ ∀ (φ φ' z z' : ℍ[ℝ])
    (x x' : ι → ℍ[ℝ]), ‖z‖ = 1 → ‖z'‖ = 1 → (∀ j, ‖x j‖ = 1) → (∀ j, ‖x' j‖ = 1) →
      ‖φ' * (z * holonomyWeight f k x * star z) - z' * holonomyWeight f k x' * star z' * φ'‖ ≤
        C * (‖φ' * z - z' * φ‖ + ∑ j, ‖φ * x j - x' j * φ‖) := by
  have hW := contDiff_holonomyWeight f hf k
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ι → ℍ[ℝ]) 1).exists_bound_of_continuousOn
    (hW.continuous_fderiv (by simp)).continuousOn
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ι → ℍ[ℝ]) 1).exists_bound_of_continuousOn
    hW.continuous.continuousOn
  have h0 : (0 : ι → ℍ[ℝ]) ∈ Metric.closedBall 0 1 := Metric.mem_closedBall_self zero_le_one
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 h0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 h0)
  exact ⟨2 * D + C, by positivity, fun φ φ' z z' x x' hz hz' hx hx' =>
    norm_mul_carried_sub_le hf hinv (fun y hy => hC y (mem_closedBall_zero_iff.2 hy))
      (fun y hy => hD y (mem_closedBall_zero_iff.2 hy)) φ φ' hz hz' hx hx'⟩

end Invariant

end FurtherProofs.InstantonKnot
