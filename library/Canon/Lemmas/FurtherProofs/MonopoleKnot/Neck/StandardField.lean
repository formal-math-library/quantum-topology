/-
A tangent field on the standard surface of genus `g` and its zeros.
-/
import Canon.Lemmas.Surface.StandardSmooth

/-!
# A tangent field on the standard surface

The standard surface of genus `g` is the zero set in `ℝ³` of a function `F (x, y, z)`, which near
each of the `g + 1` boundary circles of the disc with `g` holes is `z² - q (x, y) R (x, y)` with an
equation `q` of the circle and a function `R` of constant sign on it.  The field `(F_z, 0, -F_x)` is
tangent to the surface.  Its zeros are the two points of each circle above and below the centre, and
the differential of the field at them is known.

## Main definitions

* `FurtherProofs.MonopoleKnot.StandardField.tangentField`: the field.
* `FurtherProofs.MonopoleKnot.StandardField.circlePoint`: its zeros.

## Main results

* `FurtherProofs.MonopoleKnot.StandardField.exists_profile_eq`: the surface near a circle.
* `FurtherProofs.MonopoleKnot.StandardField.tangentField_eq_zero_iff`: the zeros.
* `FurtherProofs.MonopoleKnot.StandardField.fderiv_tangentField`: the differential at a zero.
-/

open scoped Manifold ContDiff Matrix
open Set Function

noncomputable section

namespace FurtherProofs.MonopoleKnot.StandardField

open Surface StandardModel

/-- The centre of a boundary circle of the holed disc. -/
def circleCentre (g : ℕ) (o : Option (Fin g)) : ℝ := o.elim 0 fun i => -1 + (2 * (i : ℝ) + 1) / g

/-- The radius of a boundary circle of the holed disc. -/
def circleRadius (g : ℕ) (o : Option (Fin g)) : ℝ := o.elim 1 fun _ => 1 / (3 * (g : ℝ))

/-- The index of the two zeros of the field on a boundary circle: on the outer circle they are
centres and on the holes saddles. -/
def circleIndex {g : ℕ} (o : Option (Fin g)) : ℝ := o.elim 1 fun _ => -1

/-- The equation of a hole is smooth. -/
theorem contDiff_hole (g : ℕ) (i : Fin g) : ContDiff ℝ ∞ fun p : ℝ × ℝ => hole g i p.1 p.2 := by
  unfold hole
  fun_prop

/-- The profile near a boundary circle. -/
theorem exists_profile_eq (g : ℕ) (o : Option (Fin g)) : ∃ R : ℝ × ℝ → ℝ, ContDiff ℝ ∞ R ∧
    (∀ x y, profile g x y =
      ((x - circleCentre g o) ^ 2 + y ^ 2 - circleRadius g o ^ 2) * R (x, y)) ∧
    ∀ x y, (x - circleCentre g o) ^ 2 + y ^ 2 - circleRadius g o ^ 2 = 0 →
      circleIndex o * R (x, y) < 0 := by
  cases o with
  | none =>
    refine ⟨fun p => -∏ i, hole g i p.1 p.2, (contDiff_prod fun i _ => contDiff_hole g i).neg,
      fun x y => ?_, fun x y h => ?_⟩
    · rw [profile_eq]
      simp [circleCentre, circleRadius]
      ring
    · have h1 : 0 < ∏ i, hole g i x y := Finset.prod_pos fun i _ => by
        by_contra! hi
        have := disc_pos_of_hole_nonpos hi
        simp [circleCentre, circleRadius] at h
        linarith
      simpa [circleIndex] using h1
  | some i =>
    refine ⟨fun p => (1 - p.1 ^ 2 - p.2 ^ 2) * ∏ j ∈ Finset.univ.erase i, hole g j p.1 p.2,
      ContDiff.mul (by fun_prop) (contDiff_prod fun i _ => contDiff_hole g i), fun x y => ?_,
      fun x y h => ?_⟩
    · rw [profile_eq, ← Finset.mul_prod_erase _ (fun j => hole g j x y) (Finset.mem_univ i)]
      simp [circleCentre, circleRadius, hole]
      ring
    · have h0 : hole g i x y ≤ 0 := h.le
      simpa [circleIndex] using mul_pos (disc_pos_of_hole_nonpos h0)
        (Finset.prod_pos fun j hj => hole_pos_of_hole_nonpos (Finset.ne_of_mem_erase hj).symm h0)

variable {g : ℕ} {o : Option (Fin g)} {R : ℝ × ℝ → ℝ}

/-- The derivative of the function cutting out the surface, near a boundary circle. -/
theorem fderiv_defect_eq (hR : ContDiff ℝ ∞ R) (hRg : ∀ x y, profile g x y =
      ((x - circleCentre g o) ^ 2 + y ^ 2 - circleRadius g o ^ 2) * R (x, y))
    (q v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (defect g) q v = 2 * q 2 * v 2 -
      (2 * (q 0 - circleCentre g o) * v 0 + 2 * q 1 * v 1) * R (q 0, q 1) -
      ((q 0 - circleCentre g o) ^ 2 + q 1 ^ 2 - circleRadius g o ^ 2) *
        fderiv ℝ R (q 0, q 1) (v 0, v 1) := by
  have hp : ∀ k : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q k)
      (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 := (hR.differentiable (by simp) (q 0, q 1)).hasFDerivAt.comp q ((hp 0).prodMk (hp 1))
  have h2 := ((hp 2).pow 2).sub (((((hp 0).sub_const (circleCentre g o)).pow 2).add
    ((hp 1).pow 2) |>.sub_const (circleRadius g o ^ 2)).mul h1)
  have h3 : defect g = fun q => q 2 ^ 2 -
      ((q 0 - circleCentre g o) ^ 2 + q 1 ^ 2 - circleRadius g o ^ 2) * R (q 0, q 1) :=
    funext fun q => by rw [defect, hRg]
  rw [h3]
  refine (DFunLike.congr_fun h2.fderiv v).trans ?_
  simp
  ring

/-- A field along the surface: the product of the second basis vector and the normal. -/
def tangentField (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  ![2 * q 2, 0, -fderiv ℝ (defect g) q (EuclideanSpace.single 0 1)]

/-- The field is smooth. -/
theorem contDiff_tangentField (g : ℕ) : ContDiff ℝ ∞ (tangentField g) := by
  have h := (Surface.contDiff_defect g).fderiv_right (m := ∞) (by simp)
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  · exact contDiff_const
  · exact (h.clm_apply contDiff_const).neg

/-- The differential of the field at a zero. -/
theorem fderiv_tangentField (hR : ContDiff ℝ ∞ R) (hRg : ∀ x y, profile g x y =
      ((x - circleCentre g o) ^ 2 + y ^ 2 - circleRadius g o ^ 2) * R (x, y))
    {q v : EuclideanSpace ℝ (Fin 3)} (h0 : q 0 = circleCentre g o)
    (h1 : q 1 ^ 2 = circleRadius g o ^ 2) (hv : v 1 = 0) :
    fderiv ℝ (tangentField g) q v = ![2 * v 2, 0, 2 * R (q 0, q 1) * v 0] := by
  have hp : ∀ k : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q k)
      (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h2 := (hR.differentiable (by simp) (q 0, q 1)).hasFDerivAt.comp q ((hp 0).prodMk (hp 1))
  have h3 : ContDiff ℝ ∞ fun p => fderiv ℝ R p (1, 0) :=
    (hR.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h4 := (h3.differentiable (by simp) (q 0, q 1)).hasFDerivAt.comp q ((hp 0).prodMk (hp 1))
  have h5 := ((((hp 0).sub_const (circleCentre g o)).const_mul 2).mul h2).add
    (((((hp 0).sub_const (circleCentre g o)).pow 2).add ((hp 1).pow 2) |>.sub_const
      (circleRadius g o ^ 2)).mul h4)
  have h6 : (fun q => -fderiv ℝ (defect g) q (EuclideanSpace.single 0 1)) = fun q =>
      2 * (q 0 - circleCentre g o) * R (q 0, q 1) +
        ((q 0 - circleCentre g o) ^ 2 + q 1 ^ 2 - circleRadius g o ^ 2) *
          fderiv ℝ R (q 0, q 1) (1, 0) := funext fun q => by
    rw [fderiv_defect_eq hR hRg]
    simp
    ring
  have h7 := hasFDerivAt_pi'.1 ((contDiff_tangentField g).differentiable (by simp) q).hasFDerivAt
  funext k
  fin_cases k
  · exact DFunLike.congr_fun ((h7 0).unique ((hp 2).const_mul 2)) v
  · exact DFunLike.congr_fun ((h7 1).unique (hasFDerivAt_const (0 : ℝ) q)) v
  · have h8 : HasFDerivAt (fun q => -fderiv ℝ (defect g) q (EuclideanSpace.single 0 1)) _ q := h7 2
    rw [h6] at h8
    refine (DFunLike.congr_fun (h8.unique h5) v).trans ?_
    simp [h0, h1, hv]
    ring

/-- The radii are positive. -/
theorem circleRadius_pos (o : Option (Fin g)) : 0 < circleRadius g o := by
  cases o with
  | none => exact one_pos
  | some i => exact radius_pos i

/-- The boundary circles are disjoint. -/
theorem eq_of_mem_circle {o o' : Option (Fin g)} {x y : ℝ}
    (h : (x - circleCentre g o) ^ 2 + y ^ 2 - circleRadius g o ^ 2 = 0)
    (h' : (x - circleCentre g o') ^ 2 + y ^ 2 - circleRadius g o' ^ 2 = 0) : o = o' := by
  have key : ∀ i : Fin g, (x - 0) ^ 2 + y ^ 2 - 1 ^ 2 = 0 → ¬ hole g i x y = 0 := fun i h h' => by
    have := disc_pos_of_hole_nonpos h'.le
    linarith
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some i => exact (key i h h').elim
  | some i =>
    cases o' with
    | none => exact (key i h' h).elim
    | some j =>
      by_contra hij
      exact (hole_pos_of_hole_nonpos (fun e => hij (congrArg some e)) (show hole g i x y ≤ 0 from
        h.le)).ne' h'

/-- The zeros of the field. -/
def circlePoint (g : ℕ) (i : Option (Fin g) × Bool) : standard g :=
  ⟨!₂[circleCentre g i.1, (cond i.2 1 (-1)) * circleRadius g i.1, 0],
    ((isRegularLevelSet_standard g).mem_iff _).2 (by
      obtain ⟨R, -, hR, -⟩ := exists_profile_eq g i.1
      cases h : i.2 <;> simp [defect, hR])⟩

/-- The zeros are different. -/
theorem injective_circlePoint (g : ℕ) : Injective (circlePoint g) := by
  rintro ⟨o, s⟩ ⟨o', s'⟩ h
  have h0 : circleCentre g o = circleCentre g o' := congrArg (fun p : standard g => p.1 0) h
  have h1 : (cond s 1 (-1)) * circleRadius g o = (cond s' 1 (-1)) * circleRadius g o' :=
    congrArg (fun p : standard g => p.1 1) h
  have hs : ∀ s : Bool, (cond s 1 (-1) : ℝ) ^ 2 = 1 := fun s => by cases s <;> simp
  have h2 : o = o' := eq_of_mem_circle (x := circleCentre g o)
    (y := (cond s 1 (-1)) * circleRadius g o) (by rw [mul_pow, hs]; ring)
    (by rw [h0, h1, mul_pow, hs]; ring)
  subst h2
  have h3 := mul_right_cancel₀ (circleRadius_pos o).ne' h1
  cases s <;> cases s' <;> simp_all <;> norm_num at h3

/-- **The zeros of the field.** -/
theorem tangentField_eq_zero_iff (p : standard g) :
    tangentField g p = 0 ↔ p ∈ range (circlePoint g) := by
  constructor
  · intro h
    have h2 : (p : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by simpa [tangentField] using congrFun h 0
    have hp := ((isRegularLevelSet_standard g).mem_iff _).1 p.2
    rw [defect, h2, zero_pow two_ne_zero, zero_sub, neg_eq_zero, profile_eq_zero_iff] at hp
    obtain ⟨o, ho⟩ : ∃ o, ((p : EuclideanSpace ℝ (Fin 3)) 0 - circleCentre g o) ^ 2 +
        (p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 - circleRadius g o ^ 2 = 0 := by
      rcases hp with hp | ⟨i, hi⟩
      · exact ⟨none, by simp [circleCentre, circleRadius]; linarith⟩
      · exact ⟨some i, hi⟩
    obtain ⟨R, hR, hRg, hR0⟩ := exists_profile_eq g o
    have h3 : fderiv ℝ (defect g) p (EuclideanSpace.single 0 1) = 0 := by
      simpa [tangentField] using congrFun h 2
    rw [fderiv_defect_eq hR hRg, ho] at h3
    have hne : R ((p : EuclideanSpace ℝ (Fin 3)) 0, (p : EuclideanSpace ℝ (Fin 3)) 1) ≠ 0 :=
      right_ne_zero_of_mul (hR0 _ _ ho).ne
    have h0 : (p : EuclideanSpace ℝ (Fin 3)) 0 = circleCentre g o := by
      simpa [hne, sub_eq_zero] using h3
    rw [h0, sub_self, zero_pow two_ne_zero, zero_add, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg] at ho
    rcases ho with h1 | h1
    · exact ⟨(o, true), Subtype.ext (by ext k; fin_cases k <;> simp [circlePoint, h0, h1, h2])⟩
    · exact ⟨(o, false), Subtype.ext (by ext k; fin_cases k <;> simp [circlePoint, h0, h1, h2])⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨R, hR, hRg, -⟩ := exists_profile_eq g i.1
    have hs : (cond i.2 1 (-1) : ℝ) ^ 2 = 1 := by cases i.2 <;> simp
    funext k
    fin_cases k
    · simp [tangentField, circlePoint]
    · rfl
    · simp [tangentField, fderiv_defect_eq hR hRg, circlePoint, mul_pow, hs]

/-- The index is the sign of the determinant of the differential of the field at a zero, on the
tangent plane of the surface, which is spanned by the first and the third basis vector. -/
theorem circleIndex_mul_det_pos (i : Option (Fin g) × Bool) :
    0 < circleIndex i.1 * (Matrix.of fun k l : Fin 2 =>
      fderiv ℝ (tangentField g) (circlePoint g i) (EuclideanSpace.single (![0, 2] l) 1)
        (![0, 2] k)).det := by
  obtain ⟨R, hR, hRg, hR0⟩ := exists_profile_eq g i.1
  have hs : (cond i.2 1 (-1) : ℝ) ^ 2 = 1 := by cases i.2 <;> simp
  have h0 : (circlePoint g i : EuclideanSpace ℝ (Fin 3)) 0 = circleCentre g i.1 := rfl
  have h1 : (circlePoint g i : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = circleRadius g i.1 ^ 2 := by
    simp [circlePoint, mul_pow, hs]
  have h2 := hR0 _ _ (show ((circlePoint g i : EuclideanSpace ℝ (Fin 3)) 0 -
    circleCentre g i.1) ^ 2 + (circlePoint g i : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 -
      circleRadius g i.1 ^ 2 = 0 by rw [h0, h1]; ring)
  have h3 (l : Fin 2) := fderiv_tangentField hR hRg h0 h1
    (v := EuclideanSpace.single (![0, 2] l) 1) (by fin_cases l <;> simp)
  simp only [Matrix.det_fin_two, Matrix.of_apply, h3]
  simp
  linarith

end FurtherProofs.MonopoleKnot.StandardField
