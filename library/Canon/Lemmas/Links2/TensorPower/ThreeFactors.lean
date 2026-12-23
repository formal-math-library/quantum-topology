import Canon.Lemmas.LinearAlgebra.AdjacentOperatorBraid

/-!
# Operators on three neighbouring factors of a tensor power

Operators on the factors `i, i + 1` and `i + 1, i + 2` of `W^{⊗n}` act on the tensor of three
vectors put into the places `i`, `i + 1`, `i + 2` as they do on `W ⊗ (W ⊗ W)`.  So an equation
between words of length three in such operators needs to be checked on `W ⊗ (W ⊗ W)` only.
-/

open scoped TensorProduct

namespace Published2.TensorPowerThree

open TensorPower

variable {k : Type*} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W] {n : ℕ}

/-- An operator on the first two of three neighbouring places. -/
theorem adjacentOperator_insertThree_left (i : Fin (n - 1)) {a b c : Fin n} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (ha : (a : ℕ) = i) (hb : (b : ℕ) = i + 1)
    (X : Module.End k (W ⊗[k] W)) (f : Fin n → W) (z : W ⊗[k] (W ⊗[k] W)) :
    adjacentOperator k W n i X (insertThree hab hac hbc f z) =
      insertThree hab hac hbc f ((TensorProduct.assoc k W W W).conj (X.rTensor W) z) := by
  obtain ⟨z, rfl⟩ := (TensorProduct.assoc k W W W).surjective z
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul p w =>
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
    | tmul x y =>
      rw [TensorProduct.assoc_tmul, insertThree_tmul, adjacentOperator_tprod i hab ha hb,
        LinearMap.rTensor_tmul]
      simp only [Function.update_of_ne hac, Function.update_of_ne hbc, Function.update_of_ne hab,
        Function.update_self]
      induction X (x ⊗ₜ[k] y) using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
      | tmul u v =>
        rw [TensorProduct.assoc_tmul, insertThree_tmul, insertTwo_tmul]
        congr 1
        funext l
        simp only [Function.update_apply]
        split_ifs <;> simp_all

/-- An operator on the last two of three neighbouring places. -/
theorem adjacentOperator_insertThree_right (j : Fin (n - 1)) {a b c : Fin n} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hb : (b : ℕ) = j) (hc : (c : ℕ) = j + 1)
    (X : Module.End k (W ⊗[k] W)) (f : Fin n → W) (z : W ⊗[k] (W ⊗[k] W)) :
    adjacentOperator k W n j X (insertThree hab hac hbc f z) =
      insertThree hab hac hbc f (X.lTensor W z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x p =>
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
    | tmul y w =>
      rw [insertThree_tmul, adjacentOperator_tprod j hbc hb hc, LinearMap.lTensor_tmul]
      simp only [Function.update_of_ne hbc, Function.update_self]
      induction X (y ⊗ₜ[k] w) using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
      | tmul u v =>
        rw [insertThree_tmul, insertTwo_tmul]
        congr 1
        funext l
        simp only [Function.update_apply]
        split_ifs <;> simp_all

/-- A word of length three in operators on the places `i, i + 1` and `i + 1, i + 2` that agrees
with an operator on the first two places in `W ⊗ (W ⊗ W)` agrees with it in `W^{⊗n}`. -/
theorem adjacentOperator_left_right_left (i j : Fin (n - 1)) (hij : (j : ℕ) = i + 1)
    (X Y Z T : Module.End k (W ⊗[k] W))
    (h : (TensorProduct.assoc k W W W).conj (X.rTensor W) * Y.lTensor W *
        (TensorProduct.assoc k W W W).conj (Z.rTensor W) =
      (TensorProduct.assoc k W W W).conj (T.rTensor W)) :
    adjacentOperator k W n i X * adjacentOperator k W n j Y * adjacentOperator k W n i Z =
      adjacentOperator k W n i T := by
  have hj := j.isLt
  let a : Fin n := ⟨i, by omega⟩
  let b : Fin n := ⟨i + 1, by omega⟩
  let c : Fin n := ⟨i + 2, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  have hb : (b : ℕ) = j := by simp [b, hij]
  have hc : (c : ℕ) = j + 1 := by simp [c, hij]
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply]
  have hf : PiTensorProduct.tprod k f =
      insertThree hab hac hbc f (f a ⊗ₜ[k] (f b ⊗ₜ[k] f c)) := by
    simp [insertThree_tmul]
  rw [hf, adjacentOperator_insertThree_left i hab hac hbc rfl rfl,
    adjacentOperator_insertThree_right j hab hac hbc hb hc,
    adjacentOperator_insertThree_left i hab hac hbc rfl rfl,
    adjacentOperator_insertThree_left i hab hac hbc rfl rfl, ← h]
  rfl

/-- A word of length three in operators on the places `i + 1, i + 2` and `i, i + 1` that agrees
with an operator on the last two places in `W ⊗ (W ⊗ W)` agrees with it in `W^{⊗n}`. -/
theorem adjacentOperator_right_left_right (i j : Fin (n - 1)) (hij : (j : ℕ) = i + 1)
    (X Y Z T : Module.End k (W ⊗[k] W))
    (h : X.lTensor W * (TensorProduct.assoc k W W W).conj (Y.rTensor W) * Z.lTensor W =
      T.lTensor W) :
    adjacentOperator k W n j X * adjacentOperator k W n i Y * adjacentOperator k W n j Z =
      adjacentOperator k W n j T := by
  have hj := j.isLt
  let a : Fin n := ⟨i, by omega⟩
  let b : Fin n := ⟨i + 1, by omega⟩
  let c : Fin n := ⟨i + 2, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  have hb : (b : ℕ) = j := by simp [b, hij]
  have hc : (c : ℕ) = j + 1 := by simp [c, hij]
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply]
  have hf : PiTensorProduct.tprod k f =
      insertThree hab hac hbc f (f a ⊗ₜ[k] (f b ⊗ₜ[k] f c)) := by
    simp [insertThree_tmul]
  rw [hf, adjacentOperator_insertThree_right j hab hac hbc hb hc,
    adjacentOperator_insertThree_left i hab hac hbc rfl rfl,
    adjacentOperator_insertThree_right j hab hac hbc hb hc,
    adjacentOperator_insertThree_right j hab hac hbc hb hc, ← h]
  rfl

end Published2.TensorPowerThree
