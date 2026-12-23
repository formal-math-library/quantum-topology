/-
The quantum Serre relations in a tensor square and in the opposite algebra.
-/
import Canon.Lemmas.FurtherTheorems.PointedHopf.Smash
import Canon.Published3.QuantumGroup.IteratedQCommutator

/-!
# Coproducts and antipodes of iterated q-commutators

A group acts by characters on elements `xᵢ` of an algebra.  If the quantum Serre relation or the
linking relation of two of them holds, then so does that of the elements `xᵢ ⊗ 1 + gᵢ ⊗ xᵢ` of the
tensor square and that of the elements `-gᵢ⁻¹ xᵢ` of the opposite algebra.

## Main results

* `Published3.Links.SerreCoproduct.serre_tensor`, `linking_tensor`: the tensor square.
* `Published3.Links.SerreCoproduct.serre_op`, `linking_op`: the opposite algebra.
-/

noncomputable section

open scoped TensorProduct
open FurtherTheorems.PointedHopf Published3.QuantumGroup

namespace Published3.Links.SerreCoproduct

/-- The iterated q-commutators with `0`. -/
theorem iteratedQCommutator_zero_right {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (p r : k)
    (x : A) (n : ℕ) : iteratedQCommutator p r x 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (_root_.QuantumGroup.qString_succ r p x 0 n).trans ?_
    rw [show _root_.QuantumGroup.qString r p x 0 n = 0 from ih, mul_zero, zero_mul, smul_zero,
      sub_zero]

variable {k Γ I A : Type*} [Field k] [CommGroup Γ] [Ring A] [Algebra k A] {K : Γ →* A} {x : I → A}
  {g : I → Γ} {χ : I → Γ →* kˣ} (h : ∀ a i, K a * x i = (χ i a : k) • (x i * K a))

include h

/-- The action by characters, as a conjugation. -/
theorem conj_eq_smul (a : Γ) (i : I) : K a * x i * K a⁻¹ = (χ i a : k) • x i := by
  rw [h, smul_mul_assoc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

/-- The iterated q-commutators are iterated braided commutators. -/
theorem iteratedQCommutator_eq_iterate (i j : I) (n : ℕ) :
    iteratedQCommutator (χ i (g i) : k) (χ j (g i)) (x i) (x j) n =
      (fun y => x i * y - K (g i) * y * K (g i)⁻¹ * x i)^[n] (x j) := by
  have hK : ∀ n, K (g i) * iteratedQCommutator (χ i (g i) : k) (χ j (g i)) (x i) (x j) n *
      K (g i)⁻¹ = ((χ j (g i) : k) * (χ i (g i) : k) ^ n) •
        iteratedQCommutator (χ i (g i) : k) (χ j (g i)) (x i) (x j) n := by
    intro n
    induction n with
    | zero => simpa [iteratedQCommutator] using conj_eq_smul h (g i) j
    | succ n ih =>
      have hm : ∀ u v : A, K (g i) * (u * v) * K (g i)⁻¹ =
          (K (g i) * u * K (g i)⁻¹) * (K (g i) * v * K (g i)⁻¹) := fun u v => by
        simp only [mul_assoc]
        rw [← mul_assoc (K (g i)⁻¹) (K (g i)), ← map_mul, inv_mul_cancel, map_one, one_mul]
      change K (g i) * (x i * iteratedQCommutator _ _ _ _ n - (_ * _ ^ n) •
        (iteratedQCommutator _ _ _ _ n * x i)) * _ = _ • (x i * iteratedQCommutator _ _ _ _ n -
          (_ * _ ^ n) • (iteratedQCommutator _ _ _ _ n * x i))
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hm, hm, ih, conj_eq_smul h]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
      congr 2 <;> ring
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, hK, smul_mul_assoc]
    rfl

/-- The first iterated q-commutator. -/
theorem mul_sub_smul_eq (i j : I) : x i * x j - (χ j (g i) : k) • (x j * x i) =
    x i * x j - K (g i) * x j * K (g i)⁻¹ * x i := by
  rw [conj_eq_smul h, smul_mul_assoc]

variable [DecidableEq I] {i j : I}

/-- The quantum Serre relation in the tensor square. -/
theorem serre_tensor {a : ℤ} (ha : a ≤ 0) (hc : χ j (g i) * χ i (g j) = χ i (g i) ^ a)
    (h0 : iteratedQCommutator (χ i (g i) : k) (χ j (g i)) (x i) (x j) (1 - a).toNat = 0) :
    iteratedQCommutator (χ i (g i) : k) (χ j (g i)) (x i ⊗ₜ[k] 1 + K (g i) ⊗ₜ x i)
      (x j ⊗ₜ 1 + K (g j) ⊗ₜ x j) (1 - a).toNat = 0 :=
  (iteratedQCommutator_eq_iterate (K := tensorSquare k K) (g := g)
    (x := fun i => x i ⊗ₜ[k] 1 + K (g i) ⊗ₜ x i) (χ := χ)
    (tensorSquare_mul (D := ⟨g, χ⟩) h) i j _).trans
    (FurtherTheorems.PointedHopf.serre_tensor (conj_eq_smul h) ha hc
      ((iteratedQCommutator_eq_iterate h i j _).symm.trans h0))

/-- The quantum Serre relation in the opposite algebra. -/
theorem serre_op {a : ℤ} (ha : a ≤ 0) (hc : χ j (g i) * χ i (g j) = χ i (g i) ^ a)
    (h0 : iteratedQCommutator (χ i (g i) : k) (χ j (g i)) (x i) (x j) (1 - a).toNat = 0) :
    iteratedQCommutator (χ i (g i) : k) (χ j (g i)) (MulOpposite.op (-(K (g i)⁻¹ * x i)))
      (MulOpposite.op (-(K (g j)⁻¹ * x j))) (1 - a).toNat = 0 :=
  (iteratedQCommutator_eq_iterate (K := opInv K) (g := g)
    (x := fun i => MulOpposite.op (-(K (g i)⁻¹ * x i))) (χ := χ)
    (opInv_mul (D := ⟨g, χ⟩) h) i j _).trans
    (FurtherTheorems.PointedHopf.serre_op (conj_eq_smul h) ha hc
      ((iteratedQCommutator_eq_iterate h i j _).symm.trans h0))

/-- The linking relation in the tensor square. -/
theorem linking_tensor (hc : χ j (g i) * χ i (g j) = 1) {c : k}
    (h0 : x i * x j - (χ j (g i) : k) • (x j * x i) = c • (1 - K (g i * g j))) :
    (x i ⊗ₜ[k] 1 + K (g i) ⊗ₜ x i) * (x j ⊗ₜ 1 + K (g j) ⊗ₜ x j) -
      (χ j (g i) : k) • ((x j ⊗ₜ 1 + K (g j) ⊗ₜ x j) * (x i ⊗ₜ 1 + K (g i) ⊗ₜ x i)) =
        c • (1 - tensorSquare k K (g i * g j)) :=
  (mul_sub_smul_eq (K := tensorSquare k K) (g := g) (x := fun i => x i ⊗ₜ[k] 1 + K (g i) ⊗ₜ x i)
    (χ := χ) (tensorSquare_mul (D := ⟨g, χ⟩) h) i j).trans
    (link_tensor (conj_eq_smul h) hc ((mul_sub_smul_eq h i j).symm.trans h0))

/-- The linking relation in the opposite algebra. -/
theorem linking_op (hc : χ j (g i) * χ i (g j) = 1) {c : k}
    (h0 : x i * x j - (χ j (g i) : k) • (x j * x i) = c • (1 - K (g i * g j))) :
    MulOpposite.op (-(K (g i)⁻¹ * x i)) * MulOpposite.op (-(K (g j)⁻¹ * x j)) -
      (χ j (g i) : k) • (MulOpposite.op (-(K (g j)⁻¹ * x j)) *
        MulOpposite.op (-(K (g i)⁻¹ * x i))) = c • (1 - opInv K (g i * g j)) :=
  (mul_sub_smul_eq (K := opInv K) (g := g) (x := fun i => MulOpposite.op (-(K (g i)⁻¹ * x i)))
    (χ := χ) (opInv_mul (D := ⟨g, χ⟩) h) i j).trans
    (link_op (conj_eq_smul h) hc ((mul_sub_smul_eq h i j).symm.trans h0))

end Published3.Links.SerreCoproduct
