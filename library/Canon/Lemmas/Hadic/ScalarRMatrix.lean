/-
Scalars as R-matrices, and the associativity map on the legs of a two-tensor.
-/
import Canon.Hadic.Quasitriangular
import Canon.Lemmas.Hadic.Bialgebra
import Canon.Lemmas.Hadic.Completion

/-!
# Scalar R-matrices and the legs of a two-tensor

Let `A` be an algebra over `k⟦X⟧` with a coproduct `Δ : A → A ⊗̂ A`.

* `Hadic.isUniversalRMatrix_one_of_comm`: for a cocommutative coproduct `1` is a universal
  R-matrix.
* `Hadic.algebraMap_mul_comul_of_comm`, `Hadic.completedTensorAssoc_algebraMap_mul`,
  `Hadic.completedTensorAssoc_one_mul`: a scalar `R` satisfies `R Δ(x) = Δᵒᵖ(x) R` for a
  cocommutative coproduct, and `R₁₂ (Δ ⊗̂ id)(R) = R₂₃ (id ⊗̂ Δ)(R)` for every coproduct.
* `Hadic.algebraMap_mul_comm_of_mul_self`, `Hadic.algebraMap_one_add_X_mul`: a scalar `R = r`
  satisfies `R₁₂ R₂₁ = 1` when `r² = 1`, and the scalar `1 + h d` is `1` modulo `h`.
* `Hadic.completedTensorAssoc_inl`, `Hadic.completedTensorAssoc_map_inl`,
  `Hadic.completedTensorAssoc_map_inr`: the associativity map carries the legs `R₁₂`, `R₁₃`,
  `R₂₃` of a two-tensor in `(A ⊗̂ A) ⊗̂ A` to its legs in `A ⊗̂ (A ⊗̂ A)`.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

section Scalars

variable {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}

/-- For a cocommutative coproduct the element `1` is a universal R-matrix. -/
theorem isUniversalRMatrix_one_of_comm
    (h : ∀ x : A, completedTensorComm k A A (Δ x) = Δ x) : IsUniversalRMatrix k Δ 1 :=
  ⟨isUnit_one, fun x => (one_mul _).trans ((h x).symm.trans (mul_one _).symm),
    (map_one _).trans
      ((mul_one _).symm.trans (congrArg₂ (· * ·) (map_one _).symm (map_one _).symm)),
    (map_one _).trans
      ((mul_one _).symm.trans (congrArg₂ (· * ·) (map_one _).symm (map_one _).symm))⟩

/-- For a cocommutative coproduct every scalar `R` satisfies `R Δ(x) = Δᵒᵖ(x) R`. -/
theorem algebraMap_mul_comul_of_comm
    (h : ∀ x : A, completedTensorComm k A A (Δ x) = Δ x) (r : k⟦X⟧) (x : A) :
    algebraMap k⟦X⟧ (completedTensor k A A) r * Δ x =
      completedTensorComm k A A (Δ x) * algebraMap k⟦X⟧ (completedTensor k A A) r := by
  rw [h x]
  exact Algebra.commutes r (Δ x)

variable (A) in
/-- A scalar `R = r` with `r² = 1` satisfies `R₁₂ R₂₁ = 1`. -/
theorem algebraMap_mul_comm_of_mul_self {r : k⟦X⟧} (hr : r * r = 1) :
    algebraMap k⟦X⟧ (completedTensor k A A) r *
      completedTensorComm k A A (algebraMap k⟦X⟧ (completedTensor k A A) r) = 1 :=
  (congrArg (algebraMap k⟦X⟧ (completedTensor k A A) r * ·)
    (AlgHom.commutes (completedTensorComm k A A) r)).trans
    ((map_mul (algebraMap k⟦X⟧ (completedTensor k A A)) r r).symm.trans
      ((congrArg _ hr).trans (map_one _)))

variable (A) in
/-- The scalar `1 + h d` is `1` modulo `h` in the completed tensor square. -/
theorem algebraMap_one_add_X_mul (d : k⟦X⟧) :
    algebraMap k⟦X⟧ (completedTensor k A A) (1 + X * d) =
      1 + (X : k⟦X⟧) • algebraMap k⟦X⟧ (completedTensor k A A) d := by
  rw [map_add, map_one, map_mul, ← Algebra.smul_def]

variable (Δ) in
/-- Every scalar `R` satisfies `R₁₂ (Δ ⊗̂ id)(R) = R₂₃ (id ⊗̂ Δ)(R)`. -/
theorem completedTensorAssoc_algebraMap_mul (r : k⟦X⟧) :
    completedTensorAssoc k A
        (inl k (completedTensor k A A) A (algebraMap k⟦X⟧ (completedTensor k A A) r) *
          completedTensorMap k Δ (AlgHom.id k⟦X⟧ A)
            (algebraMap k⟦X⟧ (completedTensor k A A) r)) =
      inr k A (completedTensor k A A) (algebraMap k⟦X⟧ (completedTensor k A A) r) *
        completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ
          (algebraMap k⟦X⟧ (completedTensor k A A) r) := by
  have h1 : inl k (completedTensor k A A) A (algebraMap k⟦X⟧ (completedTensor k A A) r) =
      algebraMap k⟦X⟧ (completedTensor k (completedTensor k A A) A) r := AlgHom.commutes _ r
  have h2 : completedTensorMap k Δ (AlgHom.id k⟦X⟧ A)
      (algebraMap k⟦X⟧ (completedTensor k A A) r) =
      algebraMap k⟦X⟧ (completedTensor k (completedTensor k A A) A) r := AlgHom.commutes _ r
  have h3 : inr k A (completedTensor k A A) (algebraMap k⟦X⟧ (completedTensor k A A) r) =
      algebraMap k⟦X⟧ (completedTensor k A (completedTensor k A A)) r := AlgHom.commutes _ r
  have h4 : completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ
      (algebraMap k⟦X⟧ (completedTensor k A A) r) =
      algebraMap k⟦X⟧ (completedTensor k A (completedTensor k A A)) r := AlgHom.commutes _ r
  exact (congrArg (completedTensorAssoc k A) (congrArg₂ (· * ·) h1 h2)).trans
    ((map_mul _ _ _).trans ((congrArg₂ (· * ·) (AlgHom.commutes _ r)
      (AlgHom.commutes _ r)).trans (congrArg₂ (· * ·) h3 h4).symm))

variable (Δ) in
/-- The element `R = 1` satisfies `R₁₂ (Δ ⊗̂ id)(R) = R₂₃ (id ⊗̂ Δ)(R)`. -/
theorem completedTensorAssoc_one_mul :
    completedTensorAssoc k A
        (inl k (completedTensor k A A) A 1 * completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) 1) =
      inr k A (completedTensor k A A) 1 * completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ 1 :=
  (congrArg (completedTensorAssoc k A) (congrArg₂ (· * ·) (map_one _) (map_one _))).trans
    ((congrArg (completedTensorAssoc k A) (mul_one 1)).trans ((map_one _).trans
      ((mul_one 1).symm.trans (congrArg₂ (· * ·) (map_one _).symm (map_one _).symm))))

end Scalars

section Legs

/-- The associativity map carries `R₁₂ = R ⊗̂ 1` to the image of `R` under
`a ⊗̂ b ↦ a ⊗̂ (b ⊗̂ 1)`. -/
theorem completedTensorAssoc_inl (x : completedTensor k A A) :
    completedTensorAssoc k A (inl k (completedTensor k A A) A x) =
      completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) x := by
  have e : ((completedTensorAssoc k A).comp (inl k (completedTensor k A A) A)).toLinearMap =
      (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A)).toLinearMap :=
    completedTensor_linearMap_ext k fun a b => completedTensorAssoc_tmul k A a b 1
  exact LinearMap.congr_fun e x

/-- The associativity map carries `R₁₃`, the image of `R` under `a ⊗̂ b ↦ (a ⊗̂ 1) ⊗̂ b`, to the
image of `R` under `a ⊗̂ b ↦ a ⊗̂ (1 ⊗̂ b)`. -/
theorem completedTensorAssoc_map_inl (x : completedTensor k A A) :
    completedTensorAssoc k A (completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) x) =
      completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) x := by
  have e : ((completedTensorAssoc k A).comp
        (completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A))).toLinearMap =
      (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A)).toLinearMap :=
    completedTensor_linearMap_ext k fun a b => completedTensorAssoc_tmul k A a 1 b
  exact LinearMap.congr_fun e x

/-- The associativity map carries `R₂₃`, the image of `R` under `a ⊗̂ b ↦ (1 ⊗̂ a) ⊗̂ b`, to
`1 ⊗̂ R`. -/
theorem completedTensorAssoc_map_inr (x : completedTensor k A A) :
    completedTensorAssoc k A (completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) x) =
      inr k A (completedTensor k A A) x := by
  have e : ((completedTensorAssoc k A).comp
        (completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A))).toLinearMap =
      (inr k A (completedTensor k A A)).toLinearMap :=
    completedTensor_linearMap_ext k fun a b => completedTensorAssoc_tmul k A 1 a b
  exact LinearMap.congr_fun e x

end Legs

end Hadic
