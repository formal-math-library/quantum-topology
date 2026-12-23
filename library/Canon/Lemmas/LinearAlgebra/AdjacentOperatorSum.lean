import Canon.Lemmas.LinearAlgebra.AdjacentOperatorBraid
import Mathlib.Algebra.BigOperators.Fin

/-!
# Coproduct sums on a tensor power commute with neighbouring operators

Let `X`, `P`, `Q` be endomorphisms of `W`. An operator of `W^{⊗n}` which sends a pure tensor to the
sum over `i` of the tensor with `P` on the factors before `i`, `X` on the factor `i` and `Q` on the
factors after `i` is the action of a skew-primitive element of a bialgebra, with `P` and `Q` the
actions of the two group-like elements. If an operator on `W ⊗ W` commutes with `X ⊗ Q + P ⊗ X`,
`P ⊗ P` and `Q ⊗ Q`, then its actions on neighbouring factors commute with that operator
(`TensorPower.adjacentOperator_commute_sum`).
-/

open scoped TensorProduct

namespace TensorPower

variable {k : Type*} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W] {n : ℕ}

/-- A sum over the factors of `P` before, `X` at and `Q` after the factor commutes with the
neighbouring actions of an operator on `W ⊗ W` that commutes with its two-factor version and with
`P ⊗ P` and `Q ⊗ Q`. -/
theorem adjacentOperator_commute_sum (X P Q : Module.End k W) (Z : Module.End k (⨂[k]^n W))
    (hZ : ∀ f : Fin n → W, Z (PiTensorProduct.tprod k f) = ∑ l : Fin n, PiTensorProduct.tprod k
      fun m => (if m < l then P else if m = l then X else Q) (f m))
    (B : Module.End k (W ⊗[k] W))
    (hX : ∀ z, B ((TensorProduct.map X Q + TensorProduct.map P X) z) =
      (TensorProduct.map X Q + TensorProduct.map P X) (B z))
    (hP : ∀ z, B (TensorProduct.map P P z) = TensorProduct.map P P (B z))
    (hQ : ∀ z, B (TensorProduct.map Q Q z) = TensorProduct.map Q Q (B z)) (i : Fin (n - 1)) :
    adjacentOperator k W n i B * Z = Z * adjacentOperator k W n i B := by
  let a : Fin n := ⟨i, by omega⟩
  let b : Fin n := ⟨i + 1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply]
  let g : Fin n → Fin n → W := fun l m => (if m < l then P else if m = l then X else Q) (f m)
  let R : Fin n → Module.End k (W ⊗[k] W) := fun l =>
    if a < l then TensorProduct.map P P else TensorProduct.map Q Q
  let h : Fin n → W := fun m => (if m < a then P else Q) (f m)
  -- the operator on a tensor with a given pair
  let Ψ : W ⊗[k] W →ₗ[k] ⨂[k]^n W :=
    (∑ l ∈ (Finset.univ.erase a).erase b, insertTwo hab (g l) ∘ₗ R l) +
      insertTwo hab h ∘ₗ (TensorProduct.map X Q + TensorProduct.map P X)
  have hins : ∀ z, Z (insertTwo hab f z) = Ψ z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x y =>
      rw [insertTwo_tmul, hZ, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)]
      simp only [Ψ, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
        TensorProduct.map_tmul, map_add, insertTwo_tmul]
      rw [← add_assoc, add_comm]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l hl => ?_) (congrArg₂ (· + ·) ?_ ?_)
      · rw [Finset.mem_erase, Finset.mem_erase] at hl
        have hla : (l : ℕ) ≠ i := fun e => hl.2.1 (Fin.ext e)
        have hlb : (l : ℕ) ≠ i + 1 := fun e => hl.1 (Fin.ext e)
        simp only [R]
        split_ifs with hal <;> rw [TensorProduct.map_tmul, insertTwo_tmul] <;> congr 1 <;>
          funext m <;> simp only [g, Function.update_apply]
        · have hal' : (i : ℕ) < l := hal
          by_cases hmb : m = b
          · rw [if_pos hmb, if_pos hmb, if_pos (by rw [hmb]; exact Fin.lt_def.2 (by simp [b]; omega))]
          · by_cases hma : m = a
            · rw [if_neg hmb, if_neg hmb, if_pos hma, if_pos hma,
                if_pos (by rw [hma]; exact hal)]
            · rw [if_neg hmb, if_neg hmb, if_neg hma, if_neg hma]
        · have hal' : (l : ℕ) ≤ i := Nat.le_of_not_lt hal
          have hl1 : ∀ j : Fin n, (i : ℕ) ≤ j → ¬ j < l ∧ j ≠ l := fun j hj =>
            ⟨fun hc => by rw [Fin.lt_def] at hc; omega, fun hc => by
              rw [hc] at hj; omega⟩
          by_cases hmb : m = b
          · rw [if_pos hmb, if_pos hmb, if_neg (hl1 m (by simp [hmb, b])).1,
              if_neg (hl1 m (by simp [hmb, b])).2]
          · by_cases hma : m = a
            · rw [if_neg hmb, if_neg hmb, if_pos hma, if_pos hma,
                if_neg (hl1 m (by simp [hma, a])).1, if_neg (hl1 m (by simp [hma, a])).2]
            · rw [if_neg hmb, if_neg hmb, if_neg hma, if_neg hma]
      · congr 1
        funext m
        simp only [h, Function.update_apply, Fin.lt_def, Fin.ext_iff, a, b]
        split_ifs <;> first | rfl | omega
      · congr 1
        funext m
        simp only [h, Function.update_apply, Fin.lt_def, Fin.ext_iff, a, b]
        split_ifs <;> first | rfl | omega
  have hB : ∀ z, adjacentOperator k W n i B (Ψ z) = Ψ (B z) := by
    intro z
    have key : ∀ (φ : Fin n → W) (w : W ⊗[k] W),
        adjacentOperator k W n i B (insertTwo hab φ w) = insertTwo hab φ (B w) := by
      intro φ w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul x y =>
        rw [insertTwo_tmul, adjacentOperator_tprod i hab rfl rfl]
        simp only [Function.update_of_ne hab, Function.update_self]
        induction B (x ⊗ₜ[k] y) using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul u v =>
          rw [insertTwo_tmul, insertTwo_tmul]
          congr 1
          funext m
          simp only [Function.update_apply]
          split_ifs <;> rfl
    simp only [Ψ, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_add, map_sum,
      key]
    have hX' := hX z
    simp only [LinearMap.add_apply, map_add] at hX'
    rw [← map_add, hX', map_add]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [R]
    split_ifs
    · rw [hP]
    · rw [hQ]
  have hf : insertTwo hab f (f a ⊗ₜ[k] f b) = PiTensorProduct.tprod k f := by
    rw [insertTwo_tmul]
    simp
  rw [adjacentOperator_tprod i hab rfl rfl, hins, ← hB, ← hins, hf]

end TensorPower
