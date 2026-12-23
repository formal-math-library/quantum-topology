/-
Testing whether a twist built from a group-like element is a cocycle for a completed tensor
product.
-/
import Canon.Lemmas.Hopf.AdicTensor
import Canon.Lemmas.Hopf.AdicUnit
import Canon.Lemmas.Hopf.TensorCubeForm

/-!
# A test for the cocycle condition in a completed tensor product

Let `Δ : H → H ⊗ H` be an algebra map and `g` an element with `Δ g = g ⊗ g`. For `a` in `k` put
`J = 1 - a • (g - 1) ⊗ (g - 1)`. Three algebra maps `φ₁`, `φ₂`, `φ₃` from `H` to a commutative
algebra `P` give the algebra map `Hopf.homThree φ₁ φ₂ φ₃` from `(H ⊗ H) ⊗ H` to `P`, which sends
the four elements `(Δ ⊗ id)(J)`, `J ⊗ 1`, `(id ⊗ Δ)(J)` and `1 ⊗ J` to explicit elements of `P`.
If the image of `J` in the `I`-adic completion of `H ⊗ H` is a cocycle there, that is
`(id ⊗̂ Δ)(J) (1 ⊗̂ J) = (Δ ⊗̂ id)(J) (J ⊗̂ 1)`, the corresponding elements of `P` are congruent
modulo `Iⁿ P` for every `n` (`Hopf.sub_mem_powIdeal_of_comulRight_mul_eq`).
-/

namespace Hopf

open scoped TensorProduct

open AdicAlgebra

variable {k : Type*} [CommRing k] {H : Type*} [Ring H] [Algebra k H] {P : Type*} [CommRing P]
  [Algebra k P]

/-- The algebra map `φ₁ ⊗ φ₂ ⊗ φ₃` from the threefold tensor power `(H ⊗ H) ⊗ H` to a
commutative algebra, for algebra maps `φ₁`, `φ₂`, `φ₃`. -/
noncomputable def homThree (φ₁ φ₂ φ₃ : H →ₐ[k] P) : (H ⊗[k] H) ⊗[k] H →ₐ[k] P :=
  Algebra.TensorProduct.lift
    (Algebra.TensorProduct.lift φ₁ φ₂ fun _ _ => Commute.all _ _) φ₃ fun _ _ => Commute.all _ _

/-- The value of `φ₁ ⊗ φ₂ ⊗ φ₃` on a pure tensor. -/
theorem homThree_tmul (φ₁ φ₂ φ₃ : H →ₐ[k] P) (x y z : H) :
    homThree φ₁ φ₂ φ₃ ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = φ₁ x * φ₂ y * φ₃ z := by
  rw [homThree, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]

/-- The image of `(1 - a • x ⊗ y) ⊗ 1` under `φ₁ ⊗ φ₂ ⊗ φ₃`. -/
theorem homThree_includeLeft (φ₁ φ₂ φ₃ : H →ₐ[k] P) (a : k) (x y : H) :
    homThree φ₁ φ₂ φ₃ ((Algebra.TensorProduct.includeLeft :
      H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) (1 - a • x ⊗ₜ[k] y)) = 1 - a • (φ₁ x * φ₂ y) := by
  rw [map_sub, map_one, map_smul, Algebra.TensorProduct.includeLeft_apply, map_sub, map_one,
    map_smul, homThree_tmul, map_one, mul_one]

/-- The image of `1 ⊗ (1 - a • x ⊗ y)` under `φ₁ ⊗ φ₂ ⊗ φ₃`. -/
theorem homThree_map_includeRight (φ₁ φ₂ φ₃ : H →ₐ[k] P) (a : k) (x y : H) :
    homThree φ₁ φ₂ φ₃ (Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)
      (1 - a • x ⊗ₜ[k] y)) = 1 - a • (φ₂ x * φ₃ y) := by
  rw [map_sub, map_one, map_smul, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.includeRight_apply, AlgHom.coe_id, id_eq, map_sub, map_one, map_smul,
    homThree_tmul, map_one, one_mul]

variable (Δ : H →ₐ[k] H ⊗[k] H) {g : H}

/-- The image of `(Δ ⊗ id)(1 - a • (g - 1) ⊗ y)` under `φ₁ ⊗ φ₂ ⊗ φ₃` when `Δ g = g ⊗ g`. -/
theorem homThree_map_comul (hg : Δ g = g ⊗ₜ[k] g) (φ₁ φ₂ φ₃ : H →ₐ[k] P) (a : k) (y : H) :
    homThree φ₁ φ₂ φ₃ (Algebra.TensorProduct.map Δ (AlgHom.id k H)
      (1 - a • (g - 1) ⊗ₜ[k] y)) = 1 - a • ((φ₁ g * φ₂ g - 1) * φ₃ y) := by
  rw [map_sub, map_one, map_smul, map_comul_sub_one_tmul Δ hg, map_sub, map_one, map_smul,
    map_sub, homThree_tmul, homThree_tmul, map_one, map_one, mul_one, sub_mul]

/-- The image of `(id ⊗ Δ)(1 - a • x ⊗ (g - 1))` under `φ₁ ⊗ φ₂ ⊗ φ₃` when `Δ g = g ⊗ g`. -/
theorem homThree_comulLast (hg : Δ g = g ⊗ₜ[k] g) (φ₁ φ₂ φ₃ : H →ₐ[k] P) (a : k) (x : H) :
    homThree φ₁ φ₂ φ₃ (comulLast H Δ (1 - a • x ⊗ₜ[k] (g - 1))) =
      1 - a • (φ₁ x * (φ₂ g * φ₃ g - 1)) := by
  rw [map_sub, map_one, map_smul, comulLast_tmul_sub_one Δ x hg, map_sub, map_one, map_smul,
    map_sub, homThree_tmul, homThree_tmul, map_one, map_one, mul_one, mul_one, mul_sub, mul_one,
    mul_assoc]

/-- If the image of `J = 1 - a • (g - 1) ⊗ (g - 1)`, with `Δ g = g ⊗ g`, in the `I`-adic
completion of `H ⊗ H` is a cocycle, `(id ⊗̂ Δ)(J) (1 ⊗̂ J) = (Δ ⊗̂ id)(J) (J ⊗̂ 1)`, then for
all algebra maps `φ₁`, `φ₂`, `φ₃` from `H` to a commutative algebra `P` the images of the two
sides under `φ₁ ⊗ φ₂ ⊗ φ₃` are congruent modulo `Iⁿ P` for every `n`. -/
theorem sub_mem_powIdeal_of_comulRight_mul_eq (I : Ideal k) (hg : Δ g = g ⊗ₜ[k] g) (a : k)
    (e : comulRight I H ((of I (H ⊗[k] H)).comp Δ)
          (of I (H ⊗[k] H) (1 - a • (g - 1) ⊗ₜ[k] (g - 1))) *
        oneTensor I H (of I (H ⊗[k] H) (1 - a • (g - 1) ⊗ₜ[k] (g - 1))) =
      comulLeft I ((of I (H ⊗[k] H)).comp Δ)
          (of I (H ⊗[k] H) (1 - a • (g - 1) ⊗ₜ[k] (g - 1))) *
        tensorOne I H (of I (H ⊗[k] H) (1 - a • (g - 1) ⊗ₜ[k] (g - 1))))
    (φ₁ φ₂ φ₃ : H →ₐ[k] P) (n : ℕ) :
    (1 - a • ((φ₁ g - 1) * (φ₂ g * φ₃ g - 1))) * (1 - a • ((φ₂ g - 1) * (φ₃ g - 1))) -
      (1 - a • ((φ₁ g * φ₂ g - 1) * (φ₃ g - 1))) * (1 - a • ((φ₁ g - 1) * (φ₂ g - 1))) ∈
      powIdeal I P n := by
  rw [comulRight_of_comp, comulLeft_of_comp, oneTensor, tensorOne, map_of, map_of, map_of,
    map_of, ← map_mul, ← map_mul] at e
  have h := map_sub_mem_powIdeal_of_of_eq I (homThree φ₁ φ₂ φ₃) e n
  rw [map_mul, map_mul, homThree_comulLast Δ hg, homThree_map_includeRight,
    homThree_map_comul Δ hg, homThree_includeLeft] at h
  simpa only [map_sub, map_one] using h

end Hopf
