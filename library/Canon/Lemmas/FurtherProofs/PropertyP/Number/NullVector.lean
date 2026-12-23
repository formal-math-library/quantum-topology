/-
The map from null vectors in complex three-space to the unit sphere.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover

/-!
# Maps to the sphere from null vectors

The real and the imaginary part of a vector `v` of `ℂ³` whose squares have the sum zero are
orthogonal and equally long.  The unit vector orthogonal to both is the image of `v` under the
isomorphism of the conic of null vectors with the sphere.  It does not change when `v` is multiplied
by a complex number, and it is turned by a half turn when two of the components of `v` change their
signs.

## Main definition

* `FurtherProofs.PropertyP.nullMap v`: the unit vector, as an imaginary quaternion.

## Main results

* `FurtherProofs.PropertyP.nullMap_smul`, `FurtherProofs.PropertyP.nullMap_signs`.
* `FurtherProofs.PropertyP.exists_hasMFDerivAt_nullMap`: the map is holomorphic.
-/

open Set Filter Topology
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### Null vectors -/

/-- The real part of a complex vector, as an imaginary quaternion. -/
def vectorRe : (Fin 3 → ℂ) →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
  { toFun := fun v => ⟨0, (v 0).re, (v 1).re, (v 2).re⟩
    map_add' := fun _ _ => Quaternion.ext _ _ (add_zero 0).symm rfl rfl rfl
    map_smul' := fun c v => Quaternion.ext _ _ (mul_zero c).symm (Complex.smul_re c (v 0))
      (Complex.smul_re c (v 1)) (Complex.smul_re c (v 2)) }

/-- The imaginary part of a complex vector, as an imaginary quaternion. -/
def vectorIm (v : Fin 3 → ℂ) : ℍ[ℝ] := -vectorRe (Complex.I • v)

@[simp] theorem re_vectorRe (v : Fin 3 → ℂ) : (vectorRe v).re = 0 := rfl
@[simp] theorem imI_vectorRe (v : Fin 3 → ℂ) : (vectorRe v).imI = (v 0).re := rfl
@[simp] theorem imJ_vectorRe (v : Fin 3 → ℂ) : (vectorRe v).imJ = (v 1).re := rfl
@[simp] theorem imK_vectorRe (v : Fin 3 → ℂ) : (vectorRe v).imK = (v 2).re := rfl

@[simp] theorem re_vectorIm (v : Fin 3 → ℂ) : (vectorIm v).re = 0 := by simp [vectorIm]
@[simp] theorem imI_vectorIm (v : Fin 3 → ℂ) : (vectorIm v).imI = (v 0).im := by simp [vectorIm]
@[simp] theorem imJ_vectorIm (v : Fin 3 → ℂ) : (vectorIm v).imJ = (v 1).im := by simp [vectorIm]
@[simp] theorem imK_vectorIm (v : Fin 3 → ℂ) : (vectorIm v).imK = (v 2).im := by simp [vectorIm]

/-- The direction of a null vector: the imaginary unit quaternion whose product with the real part
of the vector is the imaginary part. -/
def nullMap (v : Fin 3 → ℂ) : ℍ[ℝ] := vectorIm v * (vectorRe v)⁻¹

variable {v : Fin 3 → ℂ}

theorem vectorRe_ne_zero (hv : ∑ m, v m ^ 2 = 0) (h0 : v ≠ 0) : vectorRe v ≠ 0 := by
  intro h1
  have h2 : (v 0).re = 0 ∧ (v 1).re = 0 ∧ (v 2).re = 0 :=
    ⟨congrArg QuaternionAlgebra.imI h1, congrArg QuaternionAlgebra.imJ h1,
      congrArg QuaternionAlgebra.imK h1⟩
  have h3 := congrArg Complex.re hv
  simp [Fin.sum_univ_three, sq, h2] at h3
  have h4 : (v 0).im = 0 ∧ (v 1).im = 0 ∧ (v 2).im = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (v 0).im, sq_nonneg (v 1).im, sq_nonneg (v 2).im]
  refine h0 (funext fun m => Complex.ext ?_ ?_) <;> fin_cases m <;> simp [h2, h4]

theorem nullMap_mul_vectorRe (hv : ∑ m, v m ^ 2 = 0) (h0 : v ≠ 0) :
    nullMap v * vectorRe v = vectorIm v :=
  inv_mul_cancel_right₀ (vectorRe_ne_zero hv h0) _

theorem nullMap_mul_self (hv : ∑ m, v m ^ 2 = 0) (h0 : v ≠ 0) : nullMap v * nullMap v = -1 := by
  have h1 := congrArg Complex.re hv
  have h2 := congrArg Complex.im hv
  simp [Fin.sum_univ_three, sq] at h1 h2
  have h3 : vectorIm v * vectorIm v = vectorRe v * vectorRe v := by
    ext <;> simp <;> linarith
  have h4 : vectorRe v * vectorIm v = -(vectorIm v * vectorRe v) := by
    ext <;> simp <;> linarith
  have h5 := vectorRe_ne_zero hv h0
  have h6 : (vectorRe v)⁻¹ * vectorIm v = -(vectorIm v * (vectorRe v)⁻¹) := by
    rw [inv_mul_eq_iff_eq_mul₀ h5, mul_neg, ← mul_assoc, h4, neg_mul, neg_neg,
      mul_inv_cancel_right₀ h5]
  rw [nullMap, mul_assoc, ← mul_assoc _ (vectorIm v), h6, neg_mul, mul_neg, ← mul_assoc,
    ← mul_assoc, h3, mul_inv_cancel_right₀ h5, mul_inv_cancel₀ h5]

/-- The direction is determined by the product with the real part. -/
theorem eq_nullMap {n : ℍ[ℝ]} (hv : ∑ m, v m ^ 2 = 0) (h0 : v ≠ 0)
    (h : n * vectorRe v = vectorIm v) : n = nullMap v :=
  (eq_mul_inv_iff_mul_eq₀ (vectorRe_ne_zero hv h0)).2 h

theorem vectorRe_smul (μ : ℂ) (v : Fin 3 → ℂ) :
    vectorRe (μ • v) = μ.re • vectorRe v - μ.im • vectorIm v := by
  ext <;> simp

theorem vectorIm_smul (μ : ℂ) (v : Fin 3 → ℂ) :
    vectorIm (μ • v) = μ.re • vectorIm v + μ.im • vectorRe v := by
  ext <;> simp

/-- Multiples of a null vector have the same direction. -/
theorem nullMap_smul (hv : ∑ m, v m ^ 2 = 0) (h0 : v ≠ 0) {μ : ℂ} (hμ : μ ≠ 0) :
    nullMap (μ • v) = nullMap v := by
  refine (eq_nullMap ?_ (smul_ne_zero hμ h0) ?_).symm
  · simp [mul_pow, ← Finset.mul_sum, hv]
  · have h1 : nullMap v * vectorIm v = -vectorRe v := by
      rw [← nullMap_mul_vectorRe hv h0, ← mul_assoc, nullMap_mul_self hv h0, neg_one_mul]
    rw [vectorRe_smul, vectorIm_smul, mul_sub, mul_smul_comm, mul_smul_comm,
      nullMap_mul_vectorRe hv h0, h1, smul_neg, sub_neg_eq_add]

/-- The change of the signs of the first two components. -/
def signs (g : Fin 2 → ℤˣ) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(g 0 : ℤ) * v 0, (g 1 : ℤ) * v 1, v 2]

theorem vectorRe_signs (g : Fin 2 → ℤˣ) (v : Fin 3 → ℂ) :
    vectorRe (signs g v) * pairTwist g =
      ((g 0 * g 1 : ℤˣ) : ℤ) • (pairTwist g * vectorRe v) := by
  have hI : unitI.re = 0 ∧ unitI.imI = 1 ∧ unitI.imJ = 0 ∧ unitI.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hJ : unitJ.re = 0 ∧ unitJ.imI = 0 ∧ unitJ.imJ = 1 ∧ unitJ.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  rcases Int.units_eq_one_or (g 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (g 1) with h1 | h1 <;>
    ext <;> simp [pairTwist, signs, hI, hJ, h0, h1]

theorem sum_signs_sq (g : Fin 2 → ℤˣ) (v : Fin 3 → ℂ) :
    ∑ m, signs g v m ^ 2 = ∑ m, v m ^ 2 := by
  rcases Int.units_eq_one_or (g 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (g 1) with h1 | h1 <;>
    simp [signs, Fin.sum_univ_three, h0, h1]

theorem signs_signs (g : Fin 2 → ℤˣ) (v : Fin 3 → ℂ) : signs g (signs g v) = v := by
  rcases Int.units_eq_one_or (g 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (g 1) with h1 | h1 <;>
    funext m <;> fin_cases m <;> simp [signs, h0, h1]

/-- When two components change their signs, the direction is turned by a half turn. -/
theorem nullMap_signs (hv : ∑ m, v m ^ 2 = 0) (h0 : v ≠ 0) (g : Fin 2 → ℤˣ) :
    nullMap (signs g v) = pairTwist g * nullMap v * (pairTwist g)⁻¹ := by
  have hq : pairTwist g ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_pairTwist])
  have h1 : signs g v ≠ 0 := fun h => h0 (by
    rw [← signs_signs g v, h]
    funext m
    fin_cases m <;> simp [signs])
  have h2 := vectorRe_signs g v
  have h3 := vectorRe_signs g (Complex.I • v)
  have h4 : signs g (Complex.I • v) = Complex.I • signs g v := by
    funext m
    fin_cases m <;> simp [signs, mul_left_comm]
  refine (eq_nullMap ((sum_signs_sq g v).trans hv) h1 (mul_right_cancel₀ hq ?_)).symm
  rw [mul_assoc _ _ (pairTwist g), h2, mul_smul_comm, mul_assoc _ _ (pairTwist g * _),
    inv_mul_cancel_left₀ hq, mul_assoc, nullMap_mul_vectorRe hv h0, vectorIm, vectorIm, ← h4,
    neg_mul, h3, mul_neg, smul_neg]

theorem contDiffAt_nullMap (hv : ∑ m, v m ^ 2 = 0) (h0 : v ≠ 0) : ContDiffAt ℝ ∞ nullMap v := by
  have h1 : ContDiffAt ℝ ∞ Inv.inv (vectorRe v) := by
    simpa [Ring.inverse_eq_inv'] using
      contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 _ (vectorRe_ne_zero hv h0))
  exact (vectorRe.contDiff.contDiffAt.comp v (contDiff_const_smul Complex.I).contDiffAt).neg.mul
    (h1.comp v vectorRe.contDiff.contDiffAt)

/-- The direction of a holomorphic null vector in the plane. -/
theorem exists_hasFDerivAt_nullMap {w : ℂ → Fin 3 → ℂ} {z : ℂ} (hw : DifferentiableAt ℂ w z)
    (h0 : w z ≠ 0) (hn : ∀ᶠ y in 𝓝 z, ∑ m, w y m ^ 2 = 0) :
    ∃ D : ℂ →L[ℝ] ℍ[ℝ], HasFDerivAt (fun y => nullMap (w y)) D z ∧
      ∀ c, D (Complex.I * c) = nullMap (w z) * D c := by
  have h1 := hw.hasFDerivAt.restrictScalars ℝ
  have h2 := (contDiffAt_nullMap hn.self_of_nhds h0).differentiableAt (by simp)
  set W : ℂ →L[ℂ] (Fin 3 → ℂ) := fderiv ℂ w z
  have h3 := h2.hasFDerivAt.comp z h1
  set N : ℂ →L[ℝ] ℍ[ℝ] := (fderiv ℝ nullMap (w z)).comp (W.restrictScalars ℝ)
  refine ⟨N, h3, fun c => ?_⟩
  -- the derivative of the equation between the two parts of the vector
  have h4 := h3.mul' (vectorRe.hasFDerivAt.comp z h1)
  have h5 := ((vectorRe.hasFDerivAt (x := Complex.I • w z)).comp z (h1.const_smul Complex.I)).neg
  have h6 : (fun y => nullMap (w y) * vectorRe (w y)) =ᶠ[𝓝 z] fun y => vectorIm (w y) := by
    filter_upwards [hn, hw.continuousAt.eventually_ne h0] with y h8 h9
      using nullMap_mul_vectorRe h8 h9
  have h7 := h4.unique (h5.congr_of_eventuallyEq h6)
  have h8 : ∀ c, nullMap (w z) * vectorRe (W c) + N c * vectorRe (w z) = vectorIm (W c) :=
    fun c => congrArg (fun L : ℂ →L[ℝ] ℍ[ℝ] => L c) h7
  have h9 := h8 (Complex.I * c)
  have h10 : W (Complex.I * c) = Complex.I • W c := W.map_smul Complex.I c
  have h11 : vectorRe (Complex.I • W c) = -vectorIm (W c) := (neg_neg _).symm
  have h12 : vectorIm (Complex.I • W c) = vectorRe (W c) := by
    rw [vectorIm, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_neg]
  rw [h10, h11, h12] at h9
  refine mul_right_cancel₀ (vectorRe_ne_zero hn.self_of_nhds h0) ?_
  rw [mul_assoc, eq_sub_iff_add_eq'.2 (h8 c), mul_sub, ← mul_assoc,
    nullMap_mul_self hn.self_of_nhds h0, eq_sub_iff_add_eq'.2 h9]
  simp [add_comm]

/-! ### Holomorphic functions -/

section Holomorphic

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {x : X}

/-- Holomorphic maps are smooth. -/
theorem contMDiffAt_restrictScalars {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : X → F} (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, F) ω f x) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ∞ f x :=
  ⟨hf.1, (hf.2.restrict_scalars ℝ).of_le le_top⟩

/-- **The direction of a holomorphic null vector** is a holomorphic map to the sphere. -/
theorem exists_hasMFDerivAt_nullMap {w : X → Fin 3 → ℂ}
    (hw : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) w x)
    (h0 : w x ≠ 0) (hn : ∀ᶠ y in 𝓝 x, ∑ m, w y m ^ 2 = 0) :
    ∃ D : ℂ →L[ℝ] ℍ[ℝ], HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) (fun y => nullMap (w y)) x D ∧
      ∀ c, D (Complex.I * c) = nullMap (w x) * D c := by
  have h1 : (chartAt ℂ x).symm (chartAt ℂ x x) = x := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have h2 : Tendsto (chartAt ℂ x).symm (𝓝 (chartAt ℂ x x)) (𝓝 x) := by
    have h3 := (chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source (mem_chart_source ℂ x))
    rwa [ContinuousAt, h1] at h3
  have h3 : DifferentiableAt ℂ (w ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
    exact differentiableWithinAt_univ.1
      (range_id (α := ℂ) ▸ hw.differentiableWithinAt_writtenInExtChartAt)
  have h4 : (w ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by rwa [Function.comp_apply, h1]
  obtain ⟨D, h5, h6⟩ := exists_hasFDerivAt_nullMap h3 h4 (h2.eventually hn)
  refine ⟨D, ⟨?_, ?_⟩, fun c => ?_⟩
  · have h7 := (contDiffAt_nullMap hn.self_of_nhds h0).continuousAt
    exact h7.comp hw.continuousAt
  · exact h5.hasFDerivWithinAt
  · rw [h6, Function.comp_apply, h1]

end Holomorphic

end FurtherProofs.PropertyP
