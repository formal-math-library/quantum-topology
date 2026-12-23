import Canon.Published3.Nichols.SkewDerivation

/-!
# Skew derivations of the free algebra: rules

The product rules of the skew derivations for a braiding matrix, and how they pass a change of scale
of the generators.

## Main results

* `Published3.Nichols.rightDerivation_mul`, `Published3.Nichols.leftDerivation_mul`: the product
  rules.
* `Published3.Nichols.rightDerivation_rescale`: the right skew derivation of a rescaled element.
* `Published3.Nichols.rightDerivation_leftDerivation`: right and left skew derivations commute.
-/

namespace Published3.Nichols

open FreeAlgebra

variable {k I A : Type*} [Field k]

@[simp] theorem rescale_ι (c : I → kˣ) (j : I) : rescale c (ι k j) = (c j : k) • ι k j :=
  lift_ι_apply _ _

/-- A change of scale does not touch the constant term. -/
@[simp] theorem algebraMapInv_rescale (c : I → kˣ) (a : FreeAlgebra k I) :
    algebraMapInv (rescale c a) = algebraMapInv a := by
  have h : (algebraMapInv (R := k)).comp (rescale c) = algebraMapInv := by
    ext j
    simp [algebraMapInv]
  exact DFunLike.congr_fun h a

/-- The entries of a homomorphism from the free algebra to the triangular matrices. -/
theorem triangular_apply [Ring A] [Algebra k A] {f g : FreeAlgebra k I →ₐ[k] A}
    {M : FreeAlgebra k I →ₐ[k] Matrix (Fin 2) (Fin 2) A}
    (h : ∀ j, M (ι k j) 0 0 = f (ι k j) ∧ M (ι k j) 1 0 = 0 ∧ M (ι k j) 1 1 = g (ι k j))
    (a : FreeAlgebra k I) : M a 0 0 = f a ∧ M a 1 0 = 0 ∧ M a 1 1 = g a := by
  induction a with
  | grade0 r => simp [Matrix.algebraMap_matrix_apply]
  | grade1 j => exact h j
  | mul a b ha hb => simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  | add a b ha hb => simp [ha, hb]

variable [DecidableEq I] (q : I → I → kˣ) (i : I)

@[simp] theorem rightDerivation_ι (j : I) :
    rightDerivation q i (ι k j) = if i = j then 1 else 0 := by
  simp [rightDerivation]

@[simp] theorem leftDerivation_ι (j : I) :
    leftDerivation q i (ι k j) = if i = j then 1 else 0 := by
  simp [leftDerivation]

@[simp] theorem rightDerivation_one : rightDerivation q i 1 = 0 := by
  simp [rightDerivation]

@[simp] theorem leftDerivation_one : leftDerivation q i 1 = 0 := by
  simp [leftDerivation]

/-- The product rule of the right skew derivation. -/
theorem rightDerivation_mul (a b : FreeAlgebra k I) : rightDerivation q i (a * b) =
    a * rightDerivation q i b + rightDerivation q i a * rescale (q i) b := by
  have h := triangular_apply (f := AlgHom.id k _) (g := rescale (q i))
    (M := FreeAlgebra.lift k fun j => !![ι k j, if i = j then 1 else 0;
      0, rescale (q i) (ι k j)]) fun j => by simp
  simp only [rightDerivation, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
    Matrix.entryLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two, (h a).1, (h b).2.2,
    AlgHom.id_apply]

/-- The product rule of the left skew derivation. -/
theorem leftDerivation_mul (a b : FreeAlgebra k I) : leftDerivation q i (a * b) =
    leftDerivation q i a * b + rescale (q · i) a * leftDerivation q i b := by
  have h := triangular_apply (f := rescale (q · i)) (g := AlgHom.id k _)
    (M := FreeAlgebra.lift k fun j => !![rescale (q · i) (ι k j), if i = j then 1 else 0;
      0, ι k j]) fun j => by simp
  simp only [leftDerivation, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
    Matrix.entryLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two, (h a).1, (h b).2.2,
    AlgHom.id_apply]
  exact add_comm _ _

@[simp] theorem rightDerivation_algebraMap (r : k) :
    rightDerivation q i (algebraMap k (FreeAlgebra k I) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, rightDerivation_one, smul_zero]

@[simp] theorem leftDerivation_algebraMap (r : k) :
    leftDerivation q i (algebraMap k (FreeAlgebra k I) r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, leftDerivation_one, smul_zero]

omit [DecidableEq I] in
/-- Two changes of scale commute. -/
theorem rescale_comm (c d : I → kˣ) (a : FreeAlgebra k I) :
    rescale c (rescale d a) = rescale d (rescale c a) := by
  have h : (rescale (k := k) c).comp (rescale d) = (rescale d).comp (rescale c) := by
    ext j
    simp [smul_smul, mul_comm]
  exact DFunLike.congr_fun h a

/-- The right skew derivation of a rescaled element. -/
theorem rightDerivation_rescale (c : I → kˣ) (a : FreeAlgebra k I) :
    rightDerivation q i (rescale c a) = (c i : k) • rescale c (rightDerivation q i a) := by
  induction a with
  | grade0 r => simp
  | grade1 j => by_cases h : i = j <;> simp [h]
  | mul a b ha hb =>
    simp only [map_mul, rightDerivation_mul, ha, hb, map_add, smul_add, mul_smul_comm,
      smul_mul_assoc, rescale_comm (q i)]
  | add a b ha hb => simp [ha, hb]

/-- The left skew derivation of a rescaled element. -/
theorem leftDerivation_rescale (c : I → kˣ) (a : FreeAlgebra k I) :
    leftDerivation q i (rescale c a) = (c i : k) • rescale c (leftDerivation q i a) := by
  induction a with
  | grade0 r => simp
  | grade1 j => by_cases h : i = j <;> simp [h]
  | mul a b ha hb =>
    simp only [map_mul, leftDerivation_mul, ha, hb, map_add, smul_add, mul_smul_comm,
      smul_mul_assoc, rescale_comm (q · i)]
  | add a b ha hb => simp [ha, hb]

/-- Right and left skew derivations commute. -/
theorem rightDerivation_leftDerivation (j : I) (a : FreeAlgebra k I) :
    rightDerivation q i (leftDerivation q j a) = leftDerivation q j (rightDerivation q i a) := by
  induction a with
  | grade0 r => simp
  | grade1 l => by_cases h : i = l <;> by_cases h' : j = l <;> simp [h, h']
  | mul a b ha hb =>
    simp only [leftDerivation_mul, rightDerivation_mul, map_add, ha, hb, rightDerivation_rescale,
      leftDerivation_rescale, smul_mul_assoc, mul_smul_comm]
    abel
  | add a b ha hb => simp [ha, hb]

/-! ### Skew derivations along words -/

@[simp] theorem wordDerivation_nil (a : FreeAlgebra k I) : wordDerivation q [] a = a := rfl

theorem wordDerivation_cons (w : List I) (a : FreeAlgebra k I) :
    wordDerivation q (i :: w) a = rightDerivation q i (wordDerivation q w a) := by
  simp [wordDerivation]

theorem wordDerivation_concat (w : List I) (a : FreeAlgebra k I) :
    wordDerivation q (w ++ [i]) a = wordDerivation q w (rightDerivation q i a) := by
  simp [wordDerivation]

/-- The skew derivation along a word of a rescaled element. -/
theorem wordDerivation_rescale (c : I → kˣ) (w : List I) (a : FreeAlgebra k I) :
    wordDerivation q w (rescale c a) =
      (w.map fun i => (c i : k)).prod • rescale c (wordDerivation q w a) := by
  induction w with
  | nil => simp
  | cons i w ih => simp [wordDerivation_cons, ih, rightDerivation_rescale, smul_smul, mul_comm]

variable {q} {a : FreeAlgebra k I}

/-- If the skew derivatives of `a` have no constant term, then neither have those of `a b`. -/
theorem wordDerivation_mul_right (h : ∀ w, algebraMapInv (wordDerivation q w a) = 0)
    (b : FreeAlgebra k I) (w : List I) : algebraMapInv (wordDerivation q w (a * b)) = 0 := by
  induction w using List.reverseRecOn generalizing a b with
  | nil => simpa using Or.inl (h [])
  | append_singleton w i ih =>
    rw [wordDerivation_concat, rightDerivation_mul, map_add, map_add, ih h, ih fun w => ?_,
      add_zero]
    rw [← wordDerivation_concat]
    exact h _

/-- If the skew derivatives of `a` have no constant term, then neither have those of `b a`. -/
theorem wordDerivation_mul_left (h : ∀ w, algebraMapInv (wordDerivation q w a) = 0)
    (b : FreeAlgebra k I) (w : List I) : algebraMapInv (wordDerivation q w (b * a)) = 0 := by
  induction w using List.reverseRecOn generalizing a b with
  | nil => simpa using Or.inr (h [])
  | append_singleton w i ih =>
    rw [wordDerivation_concat, rightDerivation_mul, map_add, map_add, ih fun w => ?_,
      ih fun w => ?_, add_zero]
    · rw [wordDerivation_rescale, map_smul, algebraMapInv_rescale, h, smul_zero]
    · rw [← wordDerivation_concat]
      exact h _

end Published3.Nichols
