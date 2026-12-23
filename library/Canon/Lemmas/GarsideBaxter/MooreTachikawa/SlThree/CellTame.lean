/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CurveTangent
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.PantsTangent

/-!
# Tangents of the fibres on the cell of the `SL₃` pants

Where the first rows of the moment matrices vanish, the blocks of the three moments on the cell of
the `SL₃` pants are the moments of the `SL₂` pants at `z` divided by `t`.  A tangent vector killing
their differential is a multiple of the scaling `(z, t) ↦ (c z, c² t)` plus a tangent of the `SL₂`
pants, and both are tangent to rational curves in the fibre.  The remaining coordinates `w` are
the conjugations by `1 + E` with `E` in the first column, divided by `t`: the moments are affine
in them.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.sum_mul_pderiv_eq_zero_of_scaledMoments`: the kernel on
  the coordinates `(z, t, 1 / t)`.
* `GarsideBaxter.MooreTachikawa.SlThree.eq_zero_of_cellSlice`: a function vanishing on the fibre
  is killed by the kernel on the part `u = 0` of the cell.
-/

open MvPolynomial Matrix

noncomputable section

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- The coordinates `(z, t, t⁻¹)` of a point of the cell. -/
def scaledPoint (z : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (t w : ℂ) :
    (Fin 2 × Fin 2 × Fin 2) ⊕ Fin 2 → ℂ :=
  Sum.elim (fun u ↦ z u.1 u.2.1 u.2.2) ![t, w]

/-- On the coordinates `(z, t, t⁻¹)` a function vanishing on the fibre of the quotient of the
moments of the `SL₂` pants by `t` has derivative zero along the kernel of its differential. -/
theorem sum_mul_pderiv_eq_zero_of_scaledMoments {π : Type} [Fintype π] (a₀ : π → ℂ)
    {z dz : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}
    {t dt : ℂ} (ht : t ≠ 0)
    (hker : sliceMoments (z + dz) - sliceMoments z - sliceMoments dz = (dt / t) • sliceMoments z)
    {f : MvPolynomial (π ⊕ ((Fin 2 × Fin 2 × Fin 2) ⊕ Fin 2)) ℂ}
    (hf : ∀ z' t', t' ≠ 0 → t'⁻¹ • sliceMoments z' = t⁻¹ • sliceMoments z →
      eval (Sum.elim a₀ (scaledPoint z' t' t'⁻¹)) f = 0) :
    ∑ u, Sum.elim (fun _ ↦ (0 : ℂ)) (scaledPoint dz dt (-dt / t ^ 2)) u *
      eval (Sum.elim a₀ (scaledPoint z t t⁻¹)) (pderiv u f) = 0 := by
  let D (n : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) := sliceMoments (z + n) - sliceMoments z -
    sliceMoments n
  let grad : π ⊕ ((Fin 2 × Fin 2 × Fin 2) ⊕ Fin 2) → ℂ := fun u ↦
    eval (Sum.elim a₀ (scaledPoint z t t⁻¹)) (pderiv u f)
  let T : Submodule ℂ (Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :=
    { carrier := {n | ∑ u, Sum.elim (fun _ ↦ (0 : ℂ)) (scaledPoint n 0 0) u * grad u = 0}
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        simpa [scaledPoint, add_mul, Finset.sum_add_distrib, ha, hb] using
          congrArg₂ (· + ·) ha hb
      zero_mem' := by simp [scaledPoint]
      smul_mem' := fun c a ha ↦ by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        simpa [scaledPoint, mul_assoc, ← Finset.mul_sum] using congrArg (c * ·) ha }
  -- the scaling
  have hscale :
      ∑ u, Sum.elim (fun _ ↦ (0 : ℂ)) (scaledPoint z (2 * t) (-(2 * t⁻¹))) u * grad u = 0 := by
    let L : Polynomial ℂ := 1 + Polynomial.X
    have := sum_mul_pderiv_eq_zero_of_curve (x := Sum.elim a₀ (scaledPoint z t t⁻¹)) (f := f)
      (Sum.elim (fun k ↦ Polynomial.C (a₀ k) * L ^ 2)
        (Sum.elim (fun u ↦ Polynomial.C (z u.1 u.2.1 u.2.2) * L ^ 3)
          ![Polynomial.C t * L ^ 4, Polynomial.C t⁻¹])) (L ^ 2) (by simp [L])
      (by rintro (k | u | u) <;>
        [simp [L]; simp [scaledPoint, L]; (fin_cases u <;> simp [scaledPoint, L])])
      fun s hs ↦ by
        have hs' : 1 + s ≠ 0 := fun e ↦ hs (by simp [L, e])
        convert hf ((1 + s) • z) ((1 + s) ^ 2 * t) (mul_ne_zero (pow_ne_zero 2 hs') ht) ?_ using 3
        · funext u
          rcases u with k | u | u
          · simp [L, hs']
          · simp [scaledPoint, L]
            field_simp
          · fin_cases u <;> simp [scaledPoint, L] <;> field_simp
        · have e := sliceMoments_smul_add z 0 (1 + s) 0
          simp only [smul_zero, add_zero, zero_pow two_ne_zero, zero_smul, mul_zero] at e
          rw [e, smul_smul]
          congr 1
          field_simp
    refine Eq.trans (Finset.sum_congr rfl fun u _ ↦ ?_) this
    congr 1
    rcases u with k | u | u
    · simp [L, Polynomial.derivative_pow]
    · simp [scaledPoint, L, Polynomial.derivative_pow]
      ring
    · fin_cases u <;> simp [scaledPoint, L, Polynomial.derivative_pow] <;> ring
  -- the pants
  have hT : ∀ n, D n = 0 → n ∈ T := fun n hn ↦ by
    refine mem_of_sliceMoments_add (m := z) (fun n hn ⟨τ, hτ⟩ ↦ ?_)
      (by simpa only [D, sub_sub, sub_eq_zero] using hn)
    let Q : Polynomial ℂ := 1 + Polynomial.C τ * Polynomial.X ^ 2
    have := sum_mul_pderiv_eq_zero_of_curve (x := Sum.elim a₀ (scaledPoint z t t⁻¹)) (f := f)
      (Sum.elim (fun k ↦ Polynomial.C (a₀ k) * Q)
        (Sum.elim (fun u ↦ (Polynomial.C (z u.1 u.2.1 u.2.2) +
            Polynomial.C (n u.1 u.2.1 u.2.2) * Polynomial.X) * Q)
          ![Polynomial.C t * Q ^ 2, Polynomial.C t⁻¹])) Q (by simp [Q])
      (by rintro (k | u | u) <;>
        [simp [Q]; simp [scaledPoint, Q]; (fin_cases u <;> simp [scaledPoint, Q])])
      fun s hs ↦ by
        have hs' : 1 + τ * s ^ 2 ≠ 0 := by simpa [Q] using hs
        convert hf (z + s • n) ((1 + τ * s ^ 2) * t) (mul_ne_zero hs' ht) ?_ using 3
        · funext u
          rcases u with k | u | u
          · simp [Q, hs']
          · simp only [scaledPoint, Sum.elim_inl, Sum.elim_inr, Q, Pi.add_apply, Matrix.add_apply,
              Pi.smul_apply,
              Matrix.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_add,
              Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow]
            rw [mul_div_cancel_right₀ _ hs']
            ring
          · fin_cases u <;> simp [scaledPoint, Q] <;> field_simp
        · have e := sliceMoments_smul_add z n 1 s
          simp only [one_smul, one_pow, hn, add_sub_cancel_left, sub_self, smul_zero, add_zero,
            hτ, smul_smul, one_mul] at e
          rw [e, ← one_smul ℂ (sliceMoments z), smul_smul, smul_smul, ← add_smul, smul_smul]
          congr 1
          field_simp
    refine Eq.trans (Finset.sum_congr rfl fun u _ ↦ ?_) this
    congr 1
    rcases u with k | u | u
    · simp [Q]
    · simp [scaledPoint, Q]
    · fin_cases u <;> simp [scaledPoint, Q, Polynomial.derivative_pow]
  set a := dt / (2 * t) with ha
  have hD : D (dz - a • z) = 0 := by
    have e₁ := sliceMoments_smul_add z dz (1 - a) 1
    have e₂ := sliceMoments_smul_add z dz (-a) 1
    simp only [one_smul, one_pow, mul_one, hker] at e₁ e₂
    simp only [D]
    rw [show z + (dz - a • z) = (1 - a) • z + dz by module, e₁,
      show dz - a • z = -a • z + dz by module, e₂, ← sub_eq_zero]
    simp only [sub_zero, ha]
    match_scalars <;> field_simp <;> ring
  have hn : ∑ u, Sum.elim (fun _ ↦ (0 : ℂ)) (scaledPoint (dz - a • z) 0 0) u * grad u = 0 := hT _ hD
  calc _ = a * ∑ u, Sum.elim (fun _ ↦ (0 : ℂ)) (scaledPoint z (2 * t) (-(2 * t⁻¹))) u * grad u +
        ∑ u, Sum.elim (fun _ ↦ (0 : ℂ)) (scaledPoint (dz - a • z) 0 0) u * grad u := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rcases u with k | u | u
        · simp
        · simp [scaledPoint, grad]
          ring
        · fin_cases u <;> simp [scaledPoint, grad, ha] <;> field_simp
    _ = 0 := by rw [hscale, hn, mul_zero, add_zero]

/-! ### The part `u = 0` of the cell -/

/-- The coordinates `w`, `z`, `t`, `1 / t` of the part `u = 0` of the cell. -/
abbrev SliceVar :=
  (Fin 3 × Fin 2) ⊕ ((Fin 2 × Fin 2 × Fin 2) ⊕ Fin 2)

/-- The point with coordinates `(w, z, t, τ)`. -/
def slicePoint (w : Fin 3 → Fin 2 → ℂ) (z : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (t τ : ℂ) :
    SliceVar → ℂ :=
  Sum.elim (fun p ↦ w p.1 p.2) (scaledPoint z t τ)

/-- The block `-h / 2 - S / (2 t)` of a moment, `S` being the symmetric moment of the `SL₂` pants
turned into a traceless matrix. -/
def cellBlock (h : ℂ) (z : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (τ : ℂ) (l : Fin 3) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -(h / 2) • 1 - (τ / 2) • (planeForm * sliceMoments z l)

/-- The moments on the part `u = 0` of the cell: first row `(h, 0, 0)`, the block below it, and
the first column by conjugation with `1 + w`. -/
def cellMoment (h : ℂ) (w : Fin 3 → Fin 2 → ℂ) (z : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (τ : ℂ)
    (l : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of (Fin.cons (Fin.cons h 0) fun k ↦
    Fin.cons (h * w l k - (cellBlock h z τ l *ᵥ w l) k) (cellBlock h z τ l k))

/-- The slices of the point with coordinates `z` as polynomials. -/
def sliceCoordinates : Fin 2 → Matrix (Fin 2) (Fin 2) (MvPolynomial SliceVar ℂ) :=
  fun a ↦ Matrix.of fun i j ↦ X (Sum.inr (Sum.inl (a, i, j)))

/-- The three symmetric moments as polynomials. -/
def sliceCoordinateMoments : Fin 3 → Matrix (Fin 2) (Fin 2) (MvPolynomial SliceVar ℂ) :=
  ![sliceMoment₁ sliceCoordinates, sliceMoment₂ sliceCoordinates,
    Matrix.of fun a b ↦ detPolar (sliceCoordinates a) (sliceCoordinates b)]

/-- The block of a moment as polynomials. -/
def cellBlockPoly (h : ℂ) (l : Fin 3) : Matrix (Fin 2) (Fin 2) (MvPolynomial SliceVar ℂ) :=
  Matrix.of fun i k ↦ C (-(h / 2) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i k) -
    C (1 / 2 : ℂ) * X (Sum.inr (Sum.inr 1)) *
      ((planeForm : Matrix (Fin 2) (Fin 2) (MvPolynomial SliceVar ℂ)) *
        sliceCoordinateMoments l) i k

/-- The moments on the part `u = 0` of the cell as polynomials. -/
def cellMomentPoly (h : ℂ) (l : Fin 3) : Matrix (Fin 3) (Fin 3) (MvPolynomial SliceVar ℂ) :=
  Matrix.of (Fin.cons (Fin.cons (C h) 0) fun k ↦
    Fin.cons (C h * X (Sum.inl (l, k)) - ∑ j, cellBlockPoly h l k j * X (Sum.inl (l, j)))
      (cellBlockPoly h l k))

/-- Multiplication by the area form exchanges the rows, up to a sign. -/
theorem planeForm_mul_apply {R : Type} [CommRing R] (S : Matrix (Fin 2) (Fin 2) R) (k : Fin 2) :
    (planeForm * S : Matrix (Fin 2) (Fin 2) R) 0 k = S 1 k ∧
      (planeForm * S : Matrix (Fin 2) (Fin 2) R) 1 k = -S 0 k := by
  simp [planeForm, mul_apply, Fin.sum_univ_two]

/-- The values of the symmetric moments. -/
theorem eval_sliceCoordinateMoments (w : Fin 3 → Fin 2 → ℂ)
    (z : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (t τ : ℂ) (l : Fin 3) (i k : Fin 2) :
    eval (slicePoint w z t τ) (sliceCoordinateMoments l i k) = sliceMoments z l i k := by
  fin_cases l <;> fin_cases i <;> fin_cases k <;> simp [slicePoint, scaledPoint,
    sliceCoordinateMoments, sliceMoments, sliceMoment₁, sliceMoment₂, sliceGram, detPolar,
    sliceCoordinates, planeForm, mul_apply, Fin.sum_univ_two]

/-- The values of the block. -/
theorem eval_cellBlockPoly (h : ℂ) (w : Fin 3 → Fin 2 → ℂ)
    (z : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (t τ : ℂ) (l : Fin 3) (i k : Fin 2) :
    eval (slicePoint w z t τ) (cellBlockPoly h l i k) = cellBlock h z τ l i k := by
  have hτ : eval (slicePoint w z t τ) (X (Sum.inr (Sum.inr 1))) = τ := eval_X _
  fin_cases i <;>
    simp [cellBlockPoly, cellBlock, (planeForm_mul_apply _ _).1, (planeForm_mul_apply _ _).2,
      eval_sliceCoordinateMoments, hτ] <;>
      (left; ring)

/-- The values of the moments. -/
theorem eval_cellMomentPoly (h : ℂ) (w : Fin 3 → Fin 2 → ℂ)
    (z : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (t τ : ℂ) (l i j : Fin 3) :
    eval (slicePoint w z t τ) (cellMomentPoly h l i j) = cellMoment h w z τ l i j := by
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun k' ↦ ?_) j <;>
    simp [cellMomentPoly, cellMoment, eval_cellBlockPoly, mulVec, dotProduct,
      show ∀ p, eval (slicePoint w z t τ) (X (Sum.inl p)) = w p.1 p.2 from fun p ↦ eval_X _]

/-- A function vanishing on the fibre of the moment map is killed, on the part `u = 0` of the
cell, by the tangent vectors killing the moments. -/
theorem eq_zero_of_cellSlice (P : Fin 3 → Fin 3 → Fin 3 → MvPolynomial SliceVar ℂ) {h : ℂ}
    (hμ : ∀ l i j w z t, t ≠ 0 →
      eval (slicePoint w z t t⁻¹) (P l i j) = cellMoment h w z t⁻¹ l i j)
    {w dw : Fin 3 → Fin 2 → ℂ} {z dz : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} {t dt : ℂ} (ht : t ≠ 0)
    (hker : ∀ l i j, ∑ u, slicePoint dw dz dt (-dt / t ^ 2) u *
      eval (slicePoint w z t t⁻¹) (pderiv u (P l i j)) = 0)
    {g : MvPolynomial SliceVar ℂ} (hg : ∀ w' z' t', t' ≠ 0 →
      (∀ l i j, eval (slicePoint w' z' t' t'⁻¹) (P l i j) =
        eval (slicePoint w z t t⁻¹) (P l i j)) → eval (slicePoint w' z' t' t'⁻¹) g = 0) :
    ∑ u, slicePoint dw dz dt (-dt / t ^ 2) u *
      eval (slicePoint w z t t⁻¹) (pderiv u g) = 0 := by
  set x := slicePoint w z t t⁻¹ with hx
  set y := slicePoint dw dz dt (-dt / t ^ 2) with hy
  let D (g : MvPolynomial SliceVar ℂ) : ℂ := ∑ u, y u * eval x (pderiv u g)
  have hDadd : ∀ g g', D (g + g') = D g + D g' := fun g g' ↦ by
    simp only [D, map_add, mul_add, Finset.sum_add_distrib]
  have hDsub : ∀ g g', D (g - g') = D g - D g' := fun g g' ↦ by
    simp only [D, map_sub, mul_sub, Finset.sum_sub_distrib]
  have hDmul : ∀ g g', D (g * g') = eval x g * D g' + eval x g' * D g := fun g g' ↦ by
    simp only [D, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun u _ ↦ by ring
  have hDC : ∀ c, D (C c) = 0 := fun c ↦ by simp [D]
  have hDneg : ∀ g, D (-g) = -D g := fun g ↦ by
    simp only [D, map_neg, mul_neg, Finset.sum_neg_distrib]
  have hDX : ∀ u, D (X u) = y u := fun u ↦ by
    simp only [D]
    rw [Finset.sum_eq_single u (fun v _ hv ↦ by simp [pderiv_X, hv.symm])
      fun e ↦ absurd (Finset.mem_univ u) e]
    simp
  -- the derivatives of the two forms of the moments agree
  have hd : ∀ l i j, D (cellMomentPoly h l i j) = 0 := fun l i j ↦ by
    have := sum_mul_pderiv_eq_zero_of_curve (x := x)
      (f := P l i j - cellMomentPoly h l i j)
      (Sum.elim (fun p ↦ (Polynomial.C (w p.1 p.2) + Polynomial.C (dw p.1 p.2) * Polynomial.X) *
          (1 + Polynomial.C (dt / t) * Polynomial.X))
        (Sum.elim (fun p ↦ (Polynomial.C (z p.1 p.2.1 p.2.2) +
            Polynomial.C (dz p.1 p.2.1 p.2.2) * Polynomial.X) *
            (1 + Polynomial.C (dt / t) * Polynomial.X))
          ![Polynomial.C t * (1 + Polynomial.C (dt / t) * Polynomial.X) ^ 2, Polynomial.C t⁻¹]))
      (1 + Polynomial.C (dt / t) * Polynomial.X) (by simp)
      (by rintro (p | p | p) <;> [simp [x, slicePoint]; simp [x, slicePoint, scaledPoint];
        (fin_cases p <;> simp [x, slicePoint, scaledPoint])]) fun s hs ↦ by
      have hs' : 1 + dt / t * s ≠ 0 := by simpa using hs
      have he := hμ l i j (w + s • dw) (z + s • dz) ((1 + dt / t * s) * t) (mul_ne_zero hs' ht)
      rw [← eval_cellMomentPoly, ← sub_eq_zero, ← map_sub] at he
      convert he using 3
      funext p
      rcases p with p | p | p
      · simp [slicePoint, mul_div_cancel_right₀ _ hs', mul_comm s]
      · simp [slicePoint, scaledPoint, mul_div_cancel_right₀ _ hs', mul_comm s]
      · fin_cases p <;> simp [slicePoint, scaledPoint] <;> field_simp
    have e : D (P l i j - cellMomentPoly h l i j) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ ?_) this
      congr 1
      rcases p with p | p | p
      · simp [x, y, slicePoint]
      · simp [x, y, slicePoint, scaledPoint]
      · fin_cases p <;>
          simp [x, y, slicePoint, scaledPoint, Polynomial.derivative_pow]
        all_goals field_simp
        all_goals ring
    rwa [hDsub, show D (P l i j) = 0 from hker l i j, zero_sub, neg_eq_zero] at e
  have hblock : ∀ l i k, D (cellBlockPoly h l i k) = 0 := fun l i k ↦ by
    simpa [cellMomentPoly] using hd l i.succ k.succ
  have hS : ∀ l i k, D (sliceCoordinateMoments l i k) =
      (sliceMoments (z + dz) - sliceMoments z - sliceMoments dz) l i k := fun l i k ↦ by
    fin_cases l <;> fin_cases i <;> fin_cases k <;>
      simp [sliceCoordinateMoments, sliceMoment₁, sliceMoment₂, detPolar, sliceCoordinates,
        sliceMoments, sliceGram, planeForm, mul_apply, Fin.sum_univ_two, hDsub, hDadd, hDmul, hDX,
        hDneg, x, y, slicePoint, scaledPoint] <;> ring
  have hscaled : sliceMoments (z + dz) - sliceMoments z - sliceMoments dz =
      (dt / t) • sliceMoments z := by
    funext l
    ext i k
    have e₀ := hblock l 0 k
    have e₁ := hblock l 1 k
    have hτ : eval (slicePoint w z t t⁻¹) (X (Sum.inr (Sum.inr 1))) = t⁻¹ := eval_X _
    have hdτ : y (Sum.inr (Sum.inr 1)) = -dt / t ^ 2 := rfl
    simp only [cellBlockPoly, Matrix.of_apply, hDsub, hDmul, hDC, hDX, hDneg, hτ, hdτ,
      (planeForm_mul_apply _ _).1, (planeForm_mul_apply _ _).2, map_neg, map_mul, eval_C, hx,
      eval_sliceCoordinateMoments, hS] at e₀ e₁
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases i
    · simp only [Fin.zero_eta]
      field_simp at e₁ ⊢
      linear_combination e₁
    · simp only [Fin.mk_one]
      field_simp at e₀ ⊢
      linear_combination -e₀
  have hcolumn : ∀ l k, h * dw l k - (cellBlock h z t⁻¹ l *ᵥ dw l) k = 0 := fun l k ↦ by
    have e := hd l k.succ 0
    simp only [cellMomentPoly, Matrix.of_apply, Fin.cons_succ, Fin.cons_zero] at e
    simpa [hDsub, hDadd, hDmul, hDC, hDX, hblock, Fin.sum_univ_two, mulVec, dotProduct, x, y,
      eval_cellBlockPoly, show ∀ p, slicePoint dw dz dt (-dt / t ^ 2) (Sum.inl p) = dw p.1 p.2
        from fun _ ↦ rfl] using e
  -- the two kinds of directions
  have hw : ∑ u, Sum.elim (fun p ↦ dw p.1 p.2) (fun _ ↦ (0 : ℂ)) u * eval x (pderiv u g) = 0 :=
    sum_mul_pderiv_eq_zero_of_line fun s ↦ by
      have hpt : x + s • Sum.elim (fun p ↦ dw p.1 p.2) (fun _ ↦ (0 : ℂ)) =
          slicePoint (w + s • dw) z t t⁻¹ := by
        funext p
        rcases p with p | p <;> simp [x, slicePoint]
      rw [hpt]
      refine hg _ _ _ ht fun l i j ↦ ?_
      rw [hμ l i j _ _ _ ht, hμ l i j _ _ _ ht]
      refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun k' ↦ ?_) j <;>
        simp [cellMoment, mulVec_add, mulVec_smul]
      linear_combination s * hcolumn l k
  have hz : ∑ u, Sum.elim (fun _ ↦ (0 : ℂ)) (scaledPoint dz dt (-dt / t ^ 2)) u *
      eval x (pderiv u g) = 0 :=
    sum_mul_pderiv_eq_zero_of_scaledMoments (fun p : Fin 3 × Fin 2 ↦ w p.1 p.2) ht hscaled
      fun z' t' ht' hm ↦ by
        refine hg w z' t' ht' fun l i j ↦ ?_
        rw [hμ l i j _ _ _ ht', hμ l i j _ _ _ ht]
        have hm' : t'⁻¹ • sliceMoments z' l = t⁻¹ • sliceMoments z l := congrFun hm l
        have hB : cellBlock h z' t'⁻¹ l = cellBlock h z t⁻¹ l := by
          simp only [cellBlock, div_eq_inv_mul _ (2 : ℂ), mul_smul, ← Matrix.mul_smul, hm']
        simp [cellMoment, hB]
  calc _ = ∑ u, (Sum.elim (fun p ↦ dw p.1 p.2) (fun _ ↦ (0 : ℂ)) u +
        Sum.elim (fun _ ↦ (0 : ℂ)) (scaledPoint dz dt (-dt / t ^ 2)) u) * eval x (pderiv u g) :=
        Finset.sum_congr rfl fun u _ ↦ by rcases u with u | u <;> simp [y, slicePoint]
    _ = 0 := by simp only [add_mul, Finset.sum_add_distrib, hw, hz, add_zero]

end GarsideBaxter.MooreTachikawa.SlThree
