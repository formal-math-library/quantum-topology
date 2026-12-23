/-
The standard R-matrices of types B, C and D in the language of the vector braiding data.
-/
import Canon.Hopf.FRT.Classical.RMatrix
import Canon.Lemmas.Hopf.FRT.Rescale
import Canon.Lemmas.Hopf.FRT.VectorQuotient
import Canon.Lemmas.YangBaxter.VectorRep

/-!
# The standard R-matrices of types B, C, D and the vector braiding

With `q = t ^ scale` and `ε = -1` in type `C` and `1` in types `B` and `D`, the standard matrix of
the series followed by the flip is conjugate to `YangBaxter.vectorBraiding ε N q` by the square of
the diagonal matrix `gauge`, and the matrix of the form to `ε` times the cup. So for a braiding
datum `d` given by the closed formulas the relations of `A(R)` and of the form hold for a matrix
`X` exactly when the braiding, the cup and the cap of `d` intertwine `g⁻¹ X g`.

## Main results

* `ClassicalSeries.rMatrix_eq_gauge`, `ClassicalSeries.formMatrix_eq_gauge`,
  `ClassicalSeries.formMatrix_inv`.
* `ClassicalSeries.isRTT_iff_gauge`, `ClassicalSeries.form_left_iff_gauge`,
  `ClassicalSeries.form_right_iff_gauge`.
-/

open Finset Matrix Bialgebra.FRT YangBaxter

universe u v

namespace ClassicalSeries

variable {k : Type u} [Field k]

/-- The sign of the form: `-1` in type `C` and `1` otherwise. -/
def formParity (S : ClassicalSeries) : ℤˣ :=
  if S = C then -1 else 1

/-- The diagonal matrix between the standard basis and the basis of the vector braiding:
`t ^ rhoExponent` on the first half and `1` on the second. -/
def gauge (S : ClassicalSeries) (n : ℕ) (t : kˣ) (a : Fin (S.dim n)) : k :=
  if 2 * (a : ℕ) + 1 ≤ S.dim n then ((t ^ S.rhoExponent n a : kˣ) : k) else 1

/-- The gauge has no zero. -/
theorem gauge_ne_zero (S : ClassicalSeries) (n : ℕ) (t : kˣ) (a : Fin (S.dim n)) :
    S.gauge n t a ≠ 0 := by
  unfold gauge
  split_ifs
  · exact Units.ne_zero _
  · exact one_ne_zero

variable {S : ClassicalSeries} (hS : S ≠ A)
include hS

/-- The number of letters outside type `A`. -/
theorem dim_eq (n : ℕ) : S.dim n = if S = B then 2 * n + 1 else 2 * n := by
  rcases S with _ | (_ | _) | _
  · exact absurd rfl hS
  all_goals rfl

/-- The number of letters is even in type `C`. -/
theorem formParity_eq_one_or_two_dvd (n : ℕ) : S.formParity = 1 ∨ 2 ∣ S.dim n := by
  rcases S with _ | (_ | _) | _
  · exact absurd rfl hS
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨n, rfl⟩

/-- The exponents of the opposite index are the negatives. -/
theorem rhoExponent_rev (n : ℕ) (a : Fin (S.dim n)) :
    S.rhoExponent n a.rev = -S.rhoExponent n a := by
  have := a.isLt
  have hr := Fin.val_rev a
  have hN := dim_eq hS n
  rcases S with _ | (_ | _) | _
  · exact absurd rfl hS
  all_goals
    simp only [reduceCtorEq, orthogonal.injEq, Bool.false_eq_true, if_false, if_true] at hN
    simp only [rhoExponent]
    split_ifs <;> omega

/-- The numbers `2 (ρ, wt)` of the vector braiding, times `scale`, are twice the exponents. -/
theorem scale_mul_vectorRho (n : ℕ) (a : Fin (S.dim n)) :
    (S.scale : ℤ) * vectorRho S.formParity (S.dim n) a = 2 * S.rhoExponent n a := by
  have := a.isLt
  have hN := dim_eq hS n
  rcases lt_trichotomy ((S.dim n : ℤ) - 1 - 2 * (a : ℤ)) 0 with h | h | h
  · rw [vectorRho, sign_eq_neg_one_iff.2 h]
    rcases S with _ | (_ | _) | _
    · exact absurd rfl hS
    all_goals
      simp only [reduceCtorEq, orthogonal.injEq, Bool.false_eq_true, if_false, if_true] at hN
      simp only [rhoExponent, scale, formParity, reduceCtorEq, if_false, if_true, Units.val_neg,
        Units.val_one, SignType.coe_neg_one]
      push_cast at h ⊢
      split_ifs <;> omega
  · rw [vectorRho, h, sign_zero, SignType.coe_zero, mul_zero]
    rcases S with _ | (_ | _) | _
    · exact absurd rfl hS
    all_goals
      simp only [reduceCtorEq, orthogonal.injEq, Bool.false_eq_true, if_false, if_true] at hN
      simp only [rhoExponent, scale]
      push_cast at h ⊢
      split_ifs <;> omega
  · rw [vectorRho, sign_eq_one_iff.2 h]
    rcases S with _ | (_ | _) | _
    · exact absurd rfl hS
    all_goals
      simp only [reduceCtorEq, orthogonal.injEq, Bool.false_eq_true, if_false, if_true] at hN
      simp only [rhoExponent, scale, formParity, reduceCtorEq, if_false, if_true, Units.val_neg,
        Units.val_one, SignType.coe_one]
      push_cast at h ⊢
      split_ifs <;> omega

/-- The weights of the cup in the standard basis. -/
theorem gauge_mul_vectorWeight (n : ℕ) (t : kˣ) (a : Fin (S.dim n)) :
    S.gauge n t a * S.gauge n t a.rev *
        YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) a =
      S.formSign n a * ((t ^ S.rhoExponent n a : kˣ) : k) := by
  have := a.isLt
  have hq : ((t ^ S.scale : kˣ) : k) ^ vectorRho S.formParity (S.dim n) a =
      ((t ^ (2 * S.rhoExponent n a) : kˣ) : k) := by
    rw [← Units.val_zpow_eq_zpow_val, ← zpow_natCast t S.scale, ← zpow_mul,
      scale_mul_vectorRho hS]
  have hN := dim_eq hS n
  have hsign : S.formSign (k := k) n a =
      if 2 * (a : ℕ) + 1 ≤ S.dim n then 1 else ((S.formParity : ℤ) : k) := by
    rcases S with _ | (_ | _) | _
    · exact absurd rfl hS
    all_goals
      simp only [reduceCtorEq, orthogonal.injEq, Bool.false_eq_true, if_false, if_true] at hN
      simp only [formSign, formParity, reduceCtorEq, false_and, true_and, if_false, if_true]
      split_ifs <;> first | omega | simp
  rw [hsign, YangBaxter.vectorWeight, hq]
  by_cases h : 2 * (a : ℕ) + 1 ≤ S.dim n
  · rw [if_pos h, if_pos h, gauge, if_pos h, mul_one, one_mul]
    by_cases h' : 2 * (a.rev : ℕ) + 1 ≤ S.dim n
    · have e : a.rev = a := Fin.ext (by rw [Fin.val_rev] at h' ⊢; omega)
      have h0 : S.rhoExponent n a = 0 := by
        have := rhoExponent_rev hS n a
        rw [e] at this
        omega
      rw [gauge, if_pos h', e, h0]
      simp
    · rw [gauge, if_neg h', mul_one]
  · have h' : 2 * (a.rev : ℕ) + 1 ≤ S.dim n := by
      rw [Fin.val_rev]
      omega
    rw [if_neg h, if_neg h, gauge, if_neg h, gauge, if_pos h', rhoExponent_rev hS]
    simp only [two_mul, zpow_neg, zpow_add, Units.val_mul]
    rw [one_mul, Units.val_inv_eq_inv_val]
    have := Units.ne_zero (t ^ S.rhoExponent n a)
    field_simp

/-- The standard matrix followed by the flip is the gauged vector braiding. -/
theorem rMatrix_eq_gauge (n : ℕ) (t : kˣ) (i j a b : Fin (S.dim n)) :
    S.rMatrix n t (i, j) (a, b) = S.gauge n t i * S.gauge n t j *
      vectorBraiding S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) (j, i) (a, b) /
        (S.gauge n t a * S.gauge n t b) := by
  have hi := S.gauge_ne_zero n t i
  have hj := S.gauge_ne_zero n t j
  have hsq : ∀ c : Fin (S.dim n), S.formSign (k := k) n c * S.formSign n c = 1 := fun c => by
    unfold formSign
    split_ifs <;> simp
  simp only [rMatrix, vectorBraiding, Units.val_inv_eq_inv_val, Matrix.of_apply, ne_eq, hS,
    not_false_eq_true, true_and, Prod.mk.injEq, mul_sub, mul_add, sub_div, add_div]
  congr 1
  · congr 1
    · by_cases h : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := h
        simp only [and_self, if_true]
        split_ifs <;> field_simp
      · rw [if_neg h, if_neg fun h' => h ⟨h'.2.symm, h'.1.symm⟩]
        simp
    · by_cases h : a < i ∧ j = a ∧ b = i
      · obtain ⟨hlt, hja, hbi⟩ := h
        rw [if_pos ⟨hlt, hja, hbi⟩, if_pos ⟨⟨hja, hbi.symm⟩, hbi ▸ hlt⟩, hja, hbi]
        have := S.gauge_ne_zero n t a
        field_simp
      · rw [if_neg h, if_neg fun (h' : (j = a ∧ i = b) ∧ a < b) =>
          h ⟨h'.1.2 ▸ h'.2, h'.1.1, h'.1.2.symm⟩]
        simp
  · by_cases h : a < i ∧ j = i.rev ∧ b = a.rev
    · obtain ⟨hlt, rfl, rfl⟩ := h
      rw [if_pos ⟨hlt, rfl, rfl⟩, if_pos ⟨rfl, rfl, hlt⟩]
      have e₁ := gauge_mul_vectorWeight hS n t i
      have e₂ := gauge_mul_vectorWeight hS n t a
      have ha := S.gauge_ne_zero n t a
      have ha' := S.gauge_ne_zero n t a.rev
      have hwa : YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) a
          ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at e₂
        have := congrArg (S.formSign n a * ·) e₂
        simp [← mul_assoc, hsq] at this
        exact zpow_ne_zero _ t.ne_zero this.symm
      rw [zpow_sub, Units.val_mul, Units.val_inv_eq_inv_val]
      have := Units.ne_zero (t ^ S.rhoExponent n a)
      have := hsq a
      have hs : S.formSign (k := k) n a ≠ 0 := left_ne_zero_of_mul_eq_one this
      field_simp
      linear_combination ((((t ^ S.scale : kˣ) : k) ^ 2 - 1) *
          ((t ^ S.rhoExponent n i : kˣ) : k) * S.formSign n i * S.formSign n a) * e₂ -
        ((((t ^ S.scale : kˣ) : k) ^ 2 - 1) * ((t ^ S.rhoExponent n a : kˣ) : k)) * e₁ +
        ((((t ^ S.scale : kˣ) : k) ^ 2 - 1) * ((t ^ S.rhoExponent n i : kˣ) : k) *
          ((t ^ S.rhoExponent n a : kˣ) : k) * S.formSign n i) * hsq a
    · rw [if_neg h, if_neg fun h' => h ⟨h'.2.2, h'.2.1, h'.1⟩]
      simp

/-- The matrix of the form is `ε` times the gauged cup. -/
theorem formMatrix_eq_gauge (n : ℕ) (t : kˣ) (i j : Fin (S.dim n)) :
    S.formMatrix n t i j = ((S.formParity : ℤ) : k) * (S.gauge n t i * S.gauge n t j *
      if i = j.rev then YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) j
        else 0) := by
  simp only [formMatrix, Matrix.of_apply]
  by_cases h : i = j.rev
  · subst h
    rw [if_pos (Fin.rev_rev j).symm, if_pos rfl, mul_comm (S.gauge n t j.rev),
      gauge_mul_vectorWeight hS, ← mul_assoc]
    congr 1
    have := j.isLt
    have hr := Fin.val_rev j
    have hN := dim_eq hS n
    rcases S with _ | (_ | _) | _
    · exact absurd rfl hS
    all_goals
      simp only [reduceCtorEq, orthogonal.injEq, Bool.false_eq_true, if_false, if_true] at hN
      simp only [formSign, formParity, reduceCtorEq, false_and, true_and, if_false, if_true]
      first | (split_ifs <;> first | omega | simp) | simp
  · rw [if_neg (fun h' => h (by rw [h', Fin.rev_rev])), if_neg h]
    simp

/-- The matrix of the form times `ε` times the gauged cap is the identity. -/
theorem formMatrix_mul_cap (n : ℕ) (t : kˣ) :
    S.formMatrix n t * Matrix.of (fun i j => ((S.formParity : ℤ) : k) *
      ((S.gauge n t i * S.gauge n t j)⁻¹ * if j = i.rev then
        (YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) i)⁻¹ else 0)) =
      1 := by
  ext i l
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev (fun j _ hj => by
    rw [formMatrix_eq_gauge hS, if_neg fun h => hj (by rw [h, Fin.rev_rev])]; simp) (by simp),
    formMatrix_eq_gauge hS, if_pos (Fin.rev_rev i).symm, Matrix.of_apply]
  simp only [Fin.rev_rev]
  have hw : YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) i.rev
      ≠ 0 := fun h0 => by
    have e := gauge_mul_vectorWeight hS n t i.rev
    rw [h0, mul_zero, eq_comm, mul_eq_zero] at e
    rcases e with e | e
    · unfold formSign at e
      split_ifs at e <;> simp at e
    · exact Units.ne_zero _ e
  by_cases h : l = i
  · subst h
    have := S.gauge_ne_zero n t l
    have := S.gauge_ne_zero n t l.rev
    rw [if_pos rfl, Matrix.one_apply_eq]
    field_simp
    rcases Int.units_eq_one_or S.formParity with h | h <;> simp [h]
  · rw [if_neg h, Matrix.one_apply_ne (Ne.symm h)]
    simp

/-- The inverse of the matrix of the form is `ε` times the gauged cap. -/
theorem formMatrix_inv (n : ℕ) (t : kˣ) :
    (S.formMatrix n t)⁻¹ = Matrix.of fun i j => ((S.formParity : ℤ) : k) *
      ((S.gauge n t i * S.gauge n t j)⁻¹ * if j = i.rev then
        (YangBaxter.vectorWeight S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) i)⁻¹ else 0) :=
  inv_eq_right_inv (formMatrix_mul_cap hS n t)

/-- The matrix of the form is invertible. -/
theorem isUnit_det_formMatrix (n : ℕ) (t : kˣ) : IsUnit (S.formMatrix n t).det :=
  Matrix.isUnit_det_of_right_inverse (formMatrix_mul_cap hS n t)

variable {n : ℕ} {t : kˣ} {d : BMW.Datum k k (Fin (S.dim n))}
  (hd : BMW.IsVector S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) d)
  {B : Type v} [Semiring B] [Algebra k B] (X : Matrix (Fin (S.dim n)) (Fin (S.dim n)) B)
include hd

/-- The relations of `A(R)` say that the braiding intertwines the gauged matrix. -/
theorem isRTT_iff_gauge :
    IsRTT (S.rMatrix n t) X ↔ Intertwines (rescale (S.gauge n t) X) d.braidWord := by
  have hg := S.gauge_ne_zero n t
  rw [d.intertwines_braidWord_iff]
  simp only [rescale_apply, smul_mul_smul_comm, smul_smul, hd.X_eq, IsRTT, rMatrix_eq_gauge hS]
  constructor <;> intro h i j m l
  · have := congrArg ((S.gauge n t m * S.gauge n t l * (S.gauge n t i * S.gauge n t j)⁻¹) • ·)
      (h j i m l).symm
    simp only [smul_sum, smul_smul] at this
    rw [Finset.sum_comm] at this
    refine Eq.trans ?_ (this.trans ?_) <;>
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_ <;>
      congr 1 <;> field_simp [hg]
  · have := congrArg ((S.gauge n t i * S.gauge n t j * (S.gauge n t m * S.gauge n t l)⁻¹) • ·)
      (h j i m l).symm
    simp only [smul_sum, smul_smul] at this
    refine Eq.trans ?_ (this.trans ?_)
    · exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by congr 1; field_simp [hg]
    · rw [Finset.sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by congr 1; field_simp [hg]

/-- The first relation of the form says that the cup intertwines the gauged matrix. -/
theorem form_left_iff_gauge :
    X * (S.formMatrix n t).map (algebraMap k B) * Xᵀ *
        (S.formMatrix n t)⁻¹.map (algebraMap k B) = 1 ↔
      Intertwines (rescale (S.gauge n t) X) d.cupWord := by
  have hF : IsUnit (S.formMatrix n t).det := isUnit_det_formMatrix hS n t
  have hg := S.gauge_ne_zero n t
  have hε : ((S.formParity : ℤ) : k) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (BMW.intCast_units_mul_self S.formParity)
  have h₁ : (S.formMatrix n t).map (algebraMap k B) * (S.formMatrix n t)⁻¹.map (algebraMap k B)
      = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hF, Matrix.map_one _ (map_zero _) (map_one _)]
  have h₂ : (S.formMatrix n t)⁻¹.map (algebraMap k B) * (S.formMatrix n t).map (algebraMap k B)
      = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hF, Matrix.map_one _ (map_zero _) (map_one _)]
  have step : X * (S.formMatrix n t).map (algebraMap k B) * Xᵀ *
      (S.formMatrix n t)⁻¹.map (algebraMap k B) = 1 ↔
      X * (S.formMatrix n t).map (algebraMap k B) * Xᵀ =
        (S.formMatrix n t).map (algebraMap k B) := by
    constructor <;> intro h
    · have := congrArg (· * (S.formMatrix n t).map (algebraMap k B)) h
      simpa [Matrix.mul_assoc, h₂] using this
    · rw [h, h₁]
  rw [step, d.intertwines_cupWord_iff, ← Matrix.ext_iff, ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply,
    rescale_apply, formMatrix_eq_gauge hS, hd.C_eq, Finset.sum_mul,
    smul_mul_assoc, mul_smul_comm, smul_smul, Algebra.algebraMap_eq_smul_one]
  have key : ∀ x : k, x ≠ 0 → ∀ u v : B, (u = v ↔ x • u = x • v) := fun x hx u v =>
    ⟨fun h => by rw [h], fun h => by
      simpa [smul_smul, inv_mul_cancel₀ hx] using congrArg (x⁻¹ • ·) h⟩
  rw [key (((S.formParity : ℤ) : k) * (S.gauge n t i * S.gauge n t j))⁻¹
    (inv_ne_zero (mul_ne_zero hε (mul_ne_zero (hg i) (hg j))))]
  simp only [smul_sum, smul_smul]
  refine Eq.congr (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_) ?_ <;>
    congr 1 <;> field_simp [hg]

/-- The second relation of the form says that the cap intertwines the gauged matrix. -/
theorem form_right_iff_gauge :
    (S.formMatrix n t).map (algebraMap k B) * Xᵀ *
        (S.formMatrix n t)⁻¹.map (algebraMap k B) * X = 1 ↔
      Intertwines (rescale (S.gauge n t) X) d.capWord := by
  have hF : IsUnit (S.formMatrix n t).det := isUnit_det_formMatrix hS n t
  have hg := S.gauge_ne_zero n t
  have hε : ((S.formParity : ℤ) : k) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (BMW.intCast_units_mul_self S.formParity)
  have h₁ : (S.formMatrix n t).map (algebraMap k B) * (S.formMatrix n t)⁻¹.map (algebraMap k B)
      = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hF, Matrix.map_one _ (map_zero _) (map_one _)]
  have h₂ : (S.formMatrix n t)⁻¹.map (algebraMap k B) * (S.formMatrix n t).map (algebraMap k B)
      = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hF, Matrix.map_one _ (map_zero _) (map_one _)]
  have step : (S.formMatrix n t).map (algebraMap k B) * Xᵀ *
      (S.formMatrix n t)⁻¹.map (algebraMap k B) * X = 1 ↔
      Xᵀ * (S.formMatrix n t)⁻¹.map (algebraMap k B) * X =
        (S.formMatrix n t)⁻¹.map (algebraMap k B) := by
    constructor <;> intro h
    · have := congrArg ((S.formMatrix n t)⁻¹.map (algebraMap k B) * ·) h
      simpa [← Matrix.mul_assoc, h₂] using this
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, h, h₁]
  rw [step, d.intertwines_capWord_iff, ← Matrix.ext_iff, ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply,
    rescale_apply, formMatrix_inv hS, hd.D_eq, Finset.sum_mul, smul_mul_assoc, mul_smul_comm,
    smul_smul, Algebra.algebraMap_eq_smul_one]
  have key : ∀ x : k, x ≠ 0 → ∀ u v : B, (u = v ↔ x • u = x • v) := fun x hx u v =>
    ⟨fun h => by rw [h], fun h => by
      simpa [smul_smul, inv_mul_cancel₀ hx] using congrArg (x⁻¹ • ·) h⟩
  rw [key (((S.formParity : ℤ) : k)⁻¹ * (S.gauge n t i * S.gauge n t j))
    (mul_ne_zero (inv_ne_zero hε) (mul_ne_zero (hg i) (hg j)))]
  simp only [smul_sum, smul_smul]
  refine Eq.congr (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_) ?_ <;>
    congr 1 <;> field_simp [hg]

end ClassicalSeries
