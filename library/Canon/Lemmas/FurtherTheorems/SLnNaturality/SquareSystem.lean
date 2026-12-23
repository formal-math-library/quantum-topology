/-
The relations between the arc matrices of a square determine them from few of their entries.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.Minors
import Canon.Lemmas.FurtherTheorems.SLnNaturality.SquareRelations
import Canon.Lemmas.FurtherTheorems.SLnNaturality.TriangularUnique

/-!
# Systems of arc matrices

The relations between the arc matrices of a square make sense in every algebra and are invariant
under a quarter turn.  Over a domain two systems of matrices with these relations coincide if they
do so at two opposite corners and on the diagonal of one more matrix.

## Main definitions

* `FurtherTheorems.SLnNaturality.IsSquareSystem`: the relations.

## Main results

* `FurtherTheorems.SLnNaturality.IsSquareSystem.eq_of_corners`: the uniqueness.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open SLnSkein SLnTriangle Surface Matrix QuantumGroup

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B] {n : ℕ} {v : Rˣ}
  {Q V W : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) B}

/-- The relations between the matrices of the arcs between the sides of a square. -/
structure IsSquareSystem (v : Rˣ) (Q : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) B) : Prop where
  /-- The arcs to the next side form a quantum matrix. -/
  isQMatrix : ∀ i, IsQMatrix (qParam n v)⁻¹ (Q i (i + 1))
  /-- Its quantum determinant is `1`. -/
  qdet_eq_one : ∀ i, qdet (qParam n v)⁻¹ (Q i (i + 1)) = 1
  /-- It is upper triangular. -/
  upper : ∀ (i) (s t : Fin n), t < s → Q i (i + 1) s t = 0
  /-- The reverse arcs form a lower triangular matrix. -/
  lower : ∀ (i) (s t : Fin n), s < t → Q (i + 1) i s t = 0
  /-- An arc and its reverse are inverse. -/
  mul_reverse : ∀ {i j}, i ≠ j → Q i j *
    ((wallMatrix B n v)⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) * Q j i * wallMatrix B n v = 1
  /-- Two consecutive arcs compose. -/
  mul_succ : ∀ i, Q i (i + 1) * ((wallMatrix B n v)⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) *
    Q (i + 1) (i + 2) = Q i (i + 2)
  /-- Arcs at opposite corners commute. -/
  commute_opposite : ∀ (i) (s t s' t' : Fin n),
    Commute (Q i (i + 1) s t) (Q (i + 2) (i + 3) s' t')

/-! ### Regular minors -/

section Regular

variable [NoZeroDivisors B] {q : Rˣ} {d : ℕ} {X : Fin d → Fin d → B}

/-- A quantum matrix with nonzero determinant has no kernel. -/
theorem eq_zero_of_sum_mul_eq_zero (hX : IsQMatrix q X) (h : qdet q X ≠ 0) {u : Fin d → B}
    (hu : ∀ r, ∑ c, X r c * u c = 0) : u = 0 := by
  cases d with
  | zero => exact funext fun c => c.elim0
  | succ d =>
    obtain ⟨Y, hY⟩ := hX.exists_left_inverse
    funext j
    have e : ∑ k, Y j k * ∑ c, X k c * u c = qdet q X * u j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← mul_assoc, ← Finset.sum_mul, hY, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    simp only [hu, mul_zero, Finset.sum_const_zero] at e
    exact (mul_eq_zero.1 e.symm).resolve_left h

/-- A quantum matrix with nonzero determinant has no left kernel. -/
theorem eq_zero_of_sum_mul_eq_zero' (hX : IsQMatrix q X) (h : qdet q X ≠ 0) {u : Fin d → B}
    (hu : ∀ c, ∑ r, u r * X r c = 0) : u = 0 := by
  cases d with
  | zero => exact funext fun c => c.elim0
  | succ d =>
    funext j
    have e : ∑ k, (∑ r, u r * X r k) * (((-(q : R)) ^ (j : ℕ) * (-(↑q⁻¹ : R)) ^ (k : ℕ)) •
        qdet q fun a b => X (j.succAbove a) (k.succAbove b)) = u j * qdet q X := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc, ← Finset.mul_sum, hX.sum_mul_cofactor, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [hu, zero_mul, Finset.sum_const_zero] at e
    exact (mul_eq_zero.1 e.symm).resolve_right h

end Regular

/-- The image of the wall matrix under a homomorphism. -/
theorem map_wallMatrix {C : Type*} [Ring C] [Algebra R C] (φ : B →ₐ[R] C) (v : Rˣ) :
    φ.mapMatrix (wallMatrix B n v).val = wallMatrix C n v ∧
      φ.mapMatrix (wallMatrix B n v)⁻¹.val =
        ((wallMatrix C n v)⁻¹ : (Matrix (Fin n) (Fin n) C)ˣ) := by
  constructor <;> ext i j
  · rw [AlgHom.mapMatrix_apply, Matrix.map_apply, wallMatrix_apply, wallMatrix_apply, apply_ite φ,
      map_zero, AlgHom.commutes]
  · rw [AlgHom.mapMatrix_apply, Matrix.map_apply, wallMatrix_inv_apply, wallMatrix_inv_apply,
      apply_ite φ, map_zero, AlgHom.commutes]

namespace IsSquareSystem

/-- A quarter turn of the square. -/
theorem rotate (h : IsSquareSystem v Q) : IsSquareSystem v fun i j => Q (i + 1) (j + 1) where
  isQMatrix i := h.isQMatrix (i + 1)
  qdet_eq_one i := h.qdet_eq_one (i + 1)
  upper i := h.upper (i + 1)
  lower i := h.lower (i + 1)
  mul_reverse hij := h.mul_reverse fun he => hij (add_right_cancel he)
  mul_succ i := by
    rw [add_right_comm i 2 1]
    exact h.mul_succ (i + 1)
  commute_opposite i := by
    rw [add_right_comm i 2 1, add_right_comm i 3 1]
    exact h.commute_opposite (i + 1)

/-- The inverse of a matrix of arcs. -/
theorem reverse_mul (h : IsSquareSystem v Q) {i j : Fin 4} (hij : i ≠ j) :
    ((wallMatrix B n v)⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) * Q j i * wallMatrix B n v * Q i j =
      1 := by
  have h1 := congrArg (fun A => (wallMatrix B n v).val * A * (wallMatrix B n v)⁻¹.val)
    (h.mul_reverse hij.symm)
  simp only [mul_assoc, mul_one, Units.mul_inv] at h1
  rw [← wallMatrix_conj, mul_assoc, mul_assoc, h1]

/-- The matrices of the reverse arcs are determined by those of the arcs. -/
theorem eq_reverse (hV : IsSquareSystem v V) (hW : IsSquareSystem v W) {i j : Fin 4} (hij : i ≠ j)
    (h : V i j = W i j) : V j i = W j i := by
  have h1 := hV.reverse_mul hij
  have h2 := hW.mul_reverse hij
  rw [h] at h1
  rw [mul_assoc, mul_assoc] at h2
  have h3 := left_inv_eq_right_inv h1 h2
  rw [mul_assoc, Units.mul_right_inj, Units.mul_left_inj] at h3
  exact h3

/-- The product of three consecutive matrices is the inverse of the fourth. -/
theorem mul_three (h : IsSquareSystem v Q) :
    ((wallMatrix B n v)⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) * Q 2 3 *
      ((wallMatrix B n v)⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) * Q 3 0 *
      (((wallMatrix B n v)⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) * Q 0 1 * wallMatrix B n v) =
    ((wallMatrix B n v)⁻¹ : (Matrix (Fin n) (Fin n) B)ˣ) * Q 2 1 * wallMatrix B n v := by
  have h1 := h.reverse_mul (show (1 : Fin 4) ≠ 2 by decide)
  have h2 := h.mul_succ 1
  have h3 := h.mul_succ 3
  have h4 := h.mul_reverse (show (1 : Fin 4) ≠ 3 by decide)
  refine (left_inv_eq_right_inv h1 ?_).symm
  change Q 1 2 * _ * Q 2 3 = Q 1 3 at h2
  change Q 3 0 * _ * Q 0 1 = Q 3 1 at h3
  rw [← h4, ← h2, ← h3]
  simp only [mul_assoc]

/-- **Two systems coincide** if they do so at two opposite corners and on the diagonal of one more
matrix, and the minors in the corners of the first two matrices do not vanish. -/
theorem eq_of_corners [NoZeroDivisors B] (hV : IsSquareSystem v V) (hW : IsSquareSystem v W)
    (h0 : V 0 1 = W 0 1) (h2 : V 2 3 = W 2 3) (hd : ∀ t, V 3 0 t t = W 3 0 t t)
    (r0 : ∀ {d : ℕ} (h : 0 + d ≤ n), 0 < d → d < n → flagMinor (qParam n v)⁻¹ (W 0 1) h ≠ 0)
    (r2 : ∀ {d : ℕ} (h : 0 + d ≤ n), 0 < d → d < n → flagMinor (qParam n v)⁻¹ (W 2 3) h ≠ 0)
    {i j : Fin 4} (hij : i ≠ j) : V i j = W i j := by
  set J := wallMatrix B n v
  have hsmul : ∀ (c : Rˣ) {x : B}, (c : R) • x = 0 → x = 0 := fun c x h => by
    rw [← one_smul R x, ← Units.inv_mul c, mul_smul, h, smul_zero]
  have hrow : ∀ {d : ℕ} (h : 0 + d ≤ n), StrictMono fun r : Fin d => (⟨0 + r, by omega⟩ : Fin n) :=
    fun _ _ _ hrs => Nat.add_lt_add_left hrs _
  have hcol : ∀ {d : ℕ} (h : 0 + d ≤ n),
      StrictMono fun c : Fin d => (⟨n - d + c, by omega⟩ : Fin n) :=
    fun _ _ _ hrs => Nat.add_lt_add_left hrs _
  -- the third matrix
  have h3 : V 3 0 = W 3 0 := by
    rw [← sub_eq_zero]
    refine eq_zero_of_upper (N := J⁻¹.val * W 2 3 * J⁻¹.val) (P := J⁻¹.val * W 0 1 * J)
      (fun c d hdc => ?_) (fun a b hab => ?_) (fun d hd0 hdn u hu hN => ?_)
      fun d hd0 hdn u hu hP => ?_
    · rw [Matrix.sub_apply]
      rcases hdc.lt_or_eq with h | rfl
      · rw [show V 3 0 c d = 0 from hV.upper 3 c d h, show W 3 0 c d = 0 from hW.upper 3 c d h,
          sub_self]
      · rw [hd, sub_self]
    · have e1 := hV.mul_three
      have e2 := hW.mul_three
      rw [h0, h2] at e1
      rw [mul_sub, sub_mul, e1, e2, Matrix.sub_apply, mul_wallMatrix_apply, mul_wallMatrix_apply,
        wallMatrix_inv_mul_apply, wallMatrix_inv_mul_apply,
        show V 2 1 _ _ = 0 from hV.lower 1 _ _ (Fin.rev_lt_rev.2 hab),
        show W 2 1 _ _ = 0 from hW.lower 1 _ _ (Fin.rev_lt_rev.2 hab), sub_self]
    · let e : Fin d → Fin n := fun c => (⟨n - d + c, by omega⟩ : Fin n).rev
      have he : Function.Injective e := fun a b hab => (hcol (by omega)).injective
        (Fin.rev_injective hab)
      have hex : ∀ c ∉ Set.range e, u c = 0 := fun c hc => hu c <| by
        by_contra hlt
        exact hc ⟨⟨d - 1 - c, by omega⟩, Fin.ext (by simp only [e, Fin.val_rev]; omega)⟩
      have key : (fun c => ((((wallConst v (e c).rev)⁻¹ : Rˣ) : R)) • u (e c)) = 0 :=
        eq_zero_of_sum_mul_eq_zero
          ((hW.isQMatrix 2).submatrix (hrow (by omega : 0 + d ≤ n)) (hcol (by omega)))
          (r2 (by omega) hd0 hdn) fun r =>
          hsmul (wallConst v (⟨0 + r, by omega⟩ : Fin n).rev)⁻¹ <| by
          rw [Finset.smul_sum, ← hN (⟨0 + r, by omega⟩ : Fin n).rev (by
            have := r.2
            rw [Fin.val_rev]
            dsimp only
            omega)]
          refine Fintype.sum_of_injective e he _ _ (fun c hc => by rw [hex c hc, mul_zero])
            fun c => ?_
          rw [mul_wallMatrix_inv_apply, wallMatrix_inv_mul_apply, Fin.rev_rev, Fin.rev_rev,
            mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_comm]
          rfl
      funext c
      by_cases hc : c ∈ Set.range e
      · obtain ⟨c, rfl⟩ := hc
        exact hsmul _ (congrFun key c)
      · exact hex c hc
    · let e : Fin (n - d) → Fin n := fun r => (⟨0 + r, by omega⟩ : Fin n).rev
      have he : Function.Injective e := fun a b hab => (hrow (d := n - d) (by omega)).injective
        (Fin.rev_injective hab)
      have hex : ∀ c ∉ Set.range e, u c = 0 := fun c hc => hu c <| by
        by_contra hlt
        exact hc ⟨⟨n - 1 - c, by omega⟩, Fin.ext (by simp only [e, Fin.val_rev]; omega)⟩
      have key : (fun r => ((((wallConst v (e r))⁻¹ : Rˣ) : R)) • u (e r)) = 0 :=
        eq_zero_of_sum_mul_eq_zero'
          ((hW.isQMatrix 0).submatrix (hrow (by omega : 0 + (n - d) ≤ n)) (hcol (by omega)))
          (r0 (by omega) (by omega) (by omega)) fun c =>
            hsmul (wallConst v (⟨n - (n - d) + c, by omega⟩ : Fin n).rev) <| by
          rw [Finset.smul_sum, ← hP (⟨n - (n - d) + c, by omega⟩ : Fin n).rev (by
            have := c.2
            rw [Fin.val_rev]
            dsimp only
            omega)]
          refine Fintype.sum_of_injective e he _ _ (fun c hc => by rw [hex c hc, zero_mul])
            fun r => ?_
          rw [mul_wallMatrix_apply, wallMatrix_inv_mul_apply, Fin.rev_rev, Fin.rev_rev,
            mul_smul_comm, mul_smul_comm, smul_mul_assoc]
          rfl
      funext c
      by_cases hc : c ∈ Set.range e
      · obtain ⟨c, rfl⟩ := hc
        exact hsmul _ (congrFun key c)
      · exact hex c hc
  -- the remaining matrices
  have h21 : V 2 1 = W 2 1 := by
    have e1 := hV.mul_three
    rw [h0, h2, h3, hW.mul_three, mul_assoc, mul_assoc, Units.mul_right_inj,
      Units.mul_left_inj] at e1
    exact e1.symm
  have hs : ∀ i, V i (i + 1) = W i (i + 1) := by
    intro i
    fin_cases i
    exacts [h0, hV.eq_reverse hW (by decide) h21, h2, h3]
  have hr : ∀ i, V (i + 1) i = W (i + 1) i := fun i =>
    hV.eq_reverse hW (by fin_cases i <;> decide) (hs i)
  have ht : ∀ i, V i (i + 2) = W i (i + 2) := fun i => by
    rw [← hV.mul_succ, ← hW.mul_succ, hs, show i + 2 = i + 1 + 1 from (add_assoc i 1 1).symm, hs]
  obtain rfl | rfl | rfl := (by decide : ∀ i j : Fin 4, i ≠ j → j = i + 1 ∨ j = i + 2 ∨ i = j + 1)
    i j hij
  exacts [hs i, ht i, hr j]

variable {C : Type*} [Ring C] [Algebra R C]

/-- The relations hold if they do so after an injective homomorphism. -/
theorem of_injective {φ : B →ₐ[R] C} (hφ : Function.Injective φ)
    {P : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) C} (h : IsSquareSystem v P)
    (hQ : ∀ {i j}, i ≠ j → φ.mapMatrix (Q i j) = P i j) : IsSquareSystem v Q := by
  have hM : Function.Injective (φ.mapMatrix : Matrix (Fin n) (Fin n) B →ₐ[R] _) :=
    Matrix.map_injective hφ
  have hne : ∀ i : Fin 4, i ≠ i + 1 := by decide
  have hne' : ∀ i : Fin 4, i ≠ i + 2 ∧ i + 1 ≠ i + 2 ∧ i + 2 ≠ i + 3 := by decide
  have hs : ∀ {i j} (_ : i ≠ j) (s t : Fin n), φ (Q i j s t) = P i j s t := fun hij s t =>
    congrFun (congrFun (hQ hij) s) t
  refine ⟨fun i => ?_, fun i => hφ ?_, fun i s t hst => hφ ?_, fun i s t hst => hφ ?_,
    fun {i j} hij => hM ?_, fun i => hM ?_, fun i s t s' t' => hφ ?_⟩
  · have h1 : IsQMatrix (qParam n v)⁻¹ fun s t => φ (Q i (i + 1) s t) := by
      simp only [hs (hne i)]
      exact h.isQMatrix i
    exact ⟨fun i k l hkl => hφ (by simpa only [map_mul, map_smul] using h1.row i hkl),
      fun i j k hij => hφ (by simpa only [map_mul, map_smul] using h1.col hij k),
      fun i j k l hij hkl => hφ (by simpa only [map_mul] using h1.anti hij hkl),
      fun i j k l hij hkl => hφ (by
        simpa only [map_mul, map_smul, map_add] using h1.diag hij hkl)⟩
  · refine (map_qdet φ _ _).trans ?_
    simp only [hs (hne i), map_one]
    exact h.qdet_eq_one i
  · rw [hs (hne i), h.upper i s t hst, map_zero]
  · rw [hs (hne i).symm, h.lower i s t hst, map_zero]
  · rw [map_mul, map_mul, map_mul, hQ hij, hQ hij.symm, map_one, (map_wallMatrix φ v).1,
      (map_wallMatrix φ v).2, h.mul_reverse hij]
  · rw [map_mul, map_mul, hQ (hne i), hQ (hne' i).1, hQ (hne' i).2.1, (map_wallMatrix φ v).2,
      h.mul_succ i]
  · rw [map_mul, map_mul, hs (hne i), hs (hne' i).2.2]
    exact h.commute_opposite i s t s' t'

/-- The relations are preserved by homomorphisms. -/
theorem map (h : IsSquareSystem v Q) (φ : B →ₐ[R] C) :
    IsSquareSystem v fun i j => φ.mapMatrix (Q i j) where
  isQMatrix i := (h.isQMatrix i).map φ
  qdet_eq_one i := (map_qdet φ _ _).symm.trans ((congrArg φ (h.qdet_eq_one i)).trans (map_one φ))
  upper i s t hst := (congrArg φ (h.upper i s t hst)).trans (map_zero φ)
  lower i s t hst := (congrArg φ (h.lower i s t hst)).trans (map_zero φ)
  mul_reverse hij := by
    rw [← (map_wallMatrix φ v).1, ← (map_wallMatrix φ v).2, ← map_mul, ← map_mul, ← map_mul,
      h.mul_reverse hij, map_one]
  mul_succ i := by
    rw [← (map_wallMatrix φ v).2, ← map_mul, ← map_mul, h.mul_succ i]
  commute_opposite i s t s' t' := (h.commute_opposite i s t s' t').map φ

end IsSquareSystem

/-- The matrix of the arcs to the previous side is lower triangular. -/
theorem arcMatrix_add_two_eq_zero (z : (SmallVertex n → ℤ) → B) (x : Fin 3) {s t : Fin n}
    (h : s < t) : arcMatrix z x (x + 2) s t = 0 := by
  rw [arcMatrix_add_two]
  exact topMatrix_eq_zero_of_lt _ h

/-- The arcs to the previous side form a lower triangular matrix. -/
theorem squareMatrix_pred_eq_zero (z₁ z₂ : (SmallVertex n → ℤ) → B) (k₁ k₂ : Fin 3) (i : Fin 4)
    {s t : Fin n} (h : s < t) : squareMatrix z₁ z₂ k₁ k₂ (i + 1) i s t = 0 := by
  have key : ∀ (z₁ z₂ : (SmallVertex n → ℤ) → B) (k₁ k₂ : Fin 3),
      squareMatrix z₁ z₂ k₁ k₂ 1 0 s t = 0 ∧ squareMatrix z₁ z₂ k₁ k₂ 2 1 s t = 0 := by
    intro z₁ z₂ k₁ k₂
    have e1 := arcMatrix_add_two_eq_zero z₁ (k₁ + 2) h
    rw [(SLnTriangle.fin_three_add k₁).2.2.2] at e1
    refine ⟨e1, ?_⟩
    show (arcMatrix z₂ (k₂ + 1) k₂ * arcMatrix z₁ k₁ (k₁ + 2)) s t = 0
    rw [mul_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    rcases lt_or_ge s u with hu | hu
    · have e2 := arcMatrix_add_two_eq_zero z₂ (k₂ + 1) hu
      rw [(SLnTriangle.fin_three_add k₂).2.1] at e2
      rw [e2, zero_mul]
    · rw [arcMatrix_add_two_eq_zero z₁ k₁ (lt_of_le_of_lt hu h), mul_zero]
  fin_cases i
  · exact (key z₁ z₂ k₁ k₂).1
  · exact (key z₁ z₂ k₁ k₂).2
  · exact (key z₂ z₁ k₂ k₁).1
  · exact (key z₂ z₁ k₂ k₁).2

/-- The arcs to the next side have quantum determinant `1`. -/
theorem IsSquare.qdet_eq_one {ω : Rˣ} {z₁ z₂ : (SmallVertex n → ℤ) → B}
    (h : IsSquare n ω z₁ z₂) (hn : 0 < n) (k₁ k₂ : Fin 3) (i : Fin 4) :
    qdet (qParam n (ω ^ n))⁻¹ (squareMatrix z₁ z₂ k₁ k₂ i (i + 1)) = 1 := by
  have key : ∀ {z₁ z₂ : (SmallVertex n → ℤ) → B}, IsSquare n ω z₁ z₂ → ∀ k₁ k₂ : Fin 3,
      qdet (qParam n (ω ^ n))⁻¹ (squareMatrix z₁ z₂ k₁ k₂ 0 1) = 1 ∧
      qdet (qParam n (ω ^ n))⁻¹ (squareMatrix z₁ z₂ k₁ k₂ 1 2) = 1 := by
    intro z₁ z₂ h k₁ k₂
    have e1 := qdet_arcMatrix_succ h.left hn (k₁ + 1) (qParam n (ω ^ n))⁻¹
    have e2 := qdet_arcMatrix_succ h.left hn (k₁ + 2) (qParam n (ω ^ n))⁻¹
    have e3 := isQMatrix_arcMatrix_succ h.left hn (k₁ + 2)
    rw [(SLnTriangle.fin_three_add k₁).1] at e1
    rw [(SLnTriangle.fin_three_add k₁).2.2.1] at e2 e3
    refine ⟨e1, (e3.qdet_mul_of_commute (arcMatrix z₂ k₂ (k₂ + 1))
      (h.commute_arcMatrix _ _ _ _)).trans ?_⟩
    rw [e2, one_mul]
    exact qdet_arcMatrix_succ h.right hn k₂ _
  fin_cases i
  · exact (key h k₁ k₂).1
  · exact (key h k₁ k₂).2
  · exact (key h.symm k₂ k₁).1
  · exact (key h.symm k₂ k₁).2

/-- **The arc matrices of a square** form a system. -/
theorem IsSquare.isSquareSystem {ω : Rˣ} {z₁ z₂ : (SmallVertex n → ℤ) → B}
    (h : IsSquare n ω z₁ z₂) (hn : 0 < n) (k₁ k₂ : Fin 3) :
    IsSquareSystem (ω ^ n) (squareMatrix z₁ z₂ k₁ k₂) where
  isQMatrix := h.isQMatrix hn k₁ k₂
  qdet_eq_one := h.qdet_eq_one hn k₁ k₂
  upper i _ _ hst := squareMatrix_succ_eq_zero z₁ z₂ k₁ k₂ i hst
  lower i _ _ hst := squareMatrix_pred_eq_zero z₁ z₂ k₁ k₂ i hst
  mul_reverse := h.mul_reverse hn k₁ k₂
  mul_succ := h.mul_succ hn k₁ k₂
  commute_opposite := h.commute_opposite hn k₁ k₂

end FurtherTheorems.SLnNaturality
