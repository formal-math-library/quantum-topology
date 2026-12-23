import Canon.LinearAlgebra.TensorPowerSite
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Neighbouring operators on a tensor power

An operator `X` on `W ⊗ W` acts on a pure tensor of `W^{⊗n}` through two neighbouring entries
(`TensorPower.adjacentOperator_tprod`). If `X` satisfies the Yang–Baxter equation on
`W ⊗ (W ⊗ W)`, the operators `id^{⊗i} ⊗ X ⊗ id^{⊗(n-i-2)}` satisfy the braid relations
(`TensorPower.adjacentOperator_braid`, `TensorPower.adjacentOperator_comm`).
-/

open scoped TensorProduct

namespace TensorPower

variable {k : Type*} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W] {n : ℕ}

/-- The tensor of two vectors put into the places `a` and `b` of a pure tensor. -/
noncomputable def insertTwo {a b : Fin n} (h : a ≠ b) (f : Fin n → W) :
    W ⊗[k] W →ₗ[k] ⨂[k]^n W :=
  TensorProduct.lift <| LinearMap.mk₂ k
    (fun x y => PiTensorProduct.tprod k (Function.update (Function.update f a x) b y))
    (fun x x' y => by
      simp only [Function.update_comm (β := fun _ => W) h]
      exact MultilinearMap.map_update_add _ _ _ _ _)
    (fun c x y => by
      simp only [Function.update_comm (β := fun _ => W) h]
      exact MultilinearMap.map_update_smul _ _ _ _ _)
    (fun x y y' => MultilinearMap.map_update_add _ _ _ _ _)
    (fun c x y => MultilinearMap.map_update_smul _ _ _ _ _)

/-- The value of `insertTwo` on a pure tensor. -/
theorem insertTwo_tmul {a b : Fin n} (h : a ≠ b) (f : Fin n → W) (x y : W) :
    insertTwo (k := k) h f (x ⊗ₜ[k] y) =
      PiTensorProduct.tprod k (Function.update (Function.update f a x) b y) := by
  simp [insertTwo]

omit [AddCommGroup W] in
/-- Three updates at distinct places, the first moved outwards. -/
theorem update_update_update {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (f : Fin n → W)
    (x u v : W) :
    Function.update (Function.update (Function.update f a x) b u) c v =
      Function.update (Function.update (Function.update f b u) c v) a x := by
  rw [Function.update_comm hab x u f, Function.update_comm hac]

/-- `insertTwo` is additive in the other entries of the pure tensor. -/
theorem insertTwo_update_add {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Fin n → W) (x x' : W) :
    insertTwo (k := k) hbc (Function.update f a (x + x')) =
      insertTwo hbc (Function.update f a x) + insertTwo hbc (Function.update f a x') := by
  refine TensorProduct.ext' fun u v => ?_
  simp only [LinearMap.add_apply, insertTwo_tmul, update_update_update hab hac]
  exact MultilinearMap.map_update_add _ _ _ _ _

/-- `insertTwo` is homogeneous in the other entries of the pure tensor. -/
theorem insertTwo_update_smul {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Fin n → W) (r : k) (x : W) :
    insertTwo (k := k) hbc (Function.update f a (r • x)) =
      r • insertTwo hbc (Function.update f a x) := by
  refine TensorProduct.ext' fun u v => ?_
  simp only [LinearMap.smul_apply, insertTwo_tmul, update_update_update hab hac]
  exact MultilinearMap.map_update_smul _ _ _ _ _

/-- The tensor of three vectors put into three places of a pure tensor. -/
noncomputable def insertThree {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Fin n → W) : W ⊗[k] (W ⊗[k] W) →ₗ[k] ⨂[k]^n W :=
  TensorProduct.lift
    { toFun := fun x => insertTwo (k := k) hbc (Function.update f a x)
      map_add' := insertTwo_update_add hab hac hbc f
      map_smul' := insertTwo_update_smul hab hac hbc f }

/-- The value of `insertThree` on a pure tensor. -/
theorem insertThree_tmul {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Fin n → W) (x y z : W) :
    insertThree (k := k) hab hac hbc f (x ⊗ₜ[k] (y ⊗ₜ[k] z)) = PiTensorProduct.tprod k
      (Function.update (Function.update (Function.update f a x) b y) c z) := by
  simp [insertThree, insertTwo_tmul]

/-- An operator on two neighbouring factors, on a pure tensor. -/
theorem adjacentOperator_tprod (i : Fin (n - 1)) {a b : Fin n} (h : a ≠ b) (ha : (a : ℕ) = i)
    (hb : (b : ℕ) = i + 1) (X : Module.End k (W ⊗[k] W)) (f : Fin n → W) :
    adjacentOperator k W n i X (PiTensorProduct.tprod k f) =
      insertTwo h f (X (f a ⊗ₜ[k] f b)) := by
  have hi : i.val + 1 < n := Nat.add_lt_of_lt_sub i.isLt
  obtain rfl : a = ⟨i.val, Nat.lt_of_succ_lt hi⟩ := Fin.ext ha
  obtain rfl : b = ⟨i.val + 1, hi⟩ := Fin.ext hb
  have hsplit : ∀ g : Fin n → W, PiTensorProduct.pairSplit k W (⟨i.val, Nat.lt_of_succ_lt hi⟩ :
      Fin n) ⟨i.val + 1, hi⟩ h (PiTensorProduct.tprod k g) =
      (g ⟨i.val, Nat.lt_of_succ_lt hi⟩ ⊗ₜ[k] g ⟨i.val + 1, hi⟩) ⊗ₜ[k]
        PiTensorProduct.tprod k (fun j : {j : Fin n // j ≠ ⟨i.val, Nat.lt_of_succ_lt hi⟩ ∧
          j ≠ ⟨i.val + 1, hi⟩} => g j) := by
    intro g
    unfold PiTensorProduct.pairSplit
    simp only [LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod,
      PiTensorProduct.tmulEquiv_symm_apply, TensorProduct.congr_tmul,
      PiTensorProduct.subsingletonEquiv_apply_tprod, LinearEquiv.refl_apply, Equiv.symm_symm]
    rfl
  have hins : ∀ z : W ⊗[k] W, PiTensorProduct.pairSplit k W (⟨i.val, Nat.lt_of_succ_lt hi⟩ :
      Fin n) ⟨i.val + 1, hi⟩ h (insertTwo h f z) = z ⊗ₜ[k]
        PiTensorProduct.tprod k (fun j : {j : Fin n // j ≠ ⟨i.val, Nat.lt_of_succ_lt hi⟩ ∧
          j ≠ ⟨i.val + 1, hi⟩} => f j) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy, TensorProduct.add_tmul]
    | tmul x y =>
      rw [insertTwo_tmul, hsplit]
      congr 1
      · simp
      · congr 1
        funext j
        simp [Function.update_of_ne j.2.1, Function.update_of_ne j.2.2]
  simp only [adjacentOperator, LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearEquiv.symm_symm]
  rw [LinearEquiv.symm_apply_eq, hsplit, TensorProduct.map_tmul, LinearMap.id_apply, hins]

/-- Operators on disjoint pairs of neighbouring factors commute. -/
theorem adjacentOperator_comm (i j : Fin (n - 1)) (hij : (i : ℕ) + 2 ≤ j)
    (X Y : Module.End k (W ⊗[k] W)) :
    adjacentOperator k W n i X * adjacentOperator k W n j Y =
      adjacentOperator k W n j Y * adjacentOperator k W n i X := by
  have hj := j.isLt
  let a : Fin n := ⟨i, by omega⟩
  let b : Fin n := ⟨i + 1, by omega⟩
  let c : Fin n := ⟨j, by omega⟩
  let d : Fin n := ⟨j + 1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hcd : c ≠ d := by simp [c, d, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]; omega
  have had : a ≠ d := by simp [a, d, Fin.ext_iff]; omega
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]; omega
  have hbd : b ≠ d := by simp [b, d, Fin.ext_iff]; omega
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply,
    adjacentOperator_tprod i hab rfl rfl X f, adjacentOperator_tprod j hcd rfl rfl Y f]
  -- the tensor of two pairs of vectors put into the four places
  let Θ : W ⊗[k] W →ₗ[k] W ⊗[k] W →ₗ[k] ⨂[k]^n W :=
    TensorProduct.lift <| LinearMap.mk₂ k
      (fun x y => insertTwo (k := k) hab (Function.update (Function.update f c x) d y))
      (fun x x' y => by
        simp only [Function.update_comm (β := fun _ => W) hcd]
        exact insertTwo_update_add hac.symm hbc.symm hab _ x x')
      (fun r x y => by
        simp only [Function.update_comm (β := fun _ => W) hcd]
        exact insertTwo_update_smul hac.symm hbc.symm hab _ r x)
      (fun x y y' => insertTwo_update_add had.symm hbd.symm hab _ y y')
      (fun r x y => insertTwo_update_smul had.symm hbd.symm hab _ r y)
  have h₁ : ∀ z, adjacentOperator k W n i X (insertTwo hcd f z) =
      Θ z (X (f a ⊗ₜ[k] f b)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | tmul x y =>
      rw [insertTwo_tmul, adjacentOperator_tprod i hab rfl rfl]
      simp [Θ, Function.update_of_ne hac, Function.update_of_ne had, Function.update_of_ne hbc,
        Function.update_of_ne hbd]
  have h₂ : ∀ z w, adjacentOperator k W n j Y (insertTwo hab f w) = z →
      Θ (Y (f c ⊗ₜ[k] f d)) w = z := by
    intro z w hz
    subst hz
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | tmul x y =>
      rw [insertTwo_tmul, adjacentOperator_tprod j hcd rfl rfl,
        Function.update_of_ne hbc.symm, Function.update_of_ne hac.symm,
        Function.update_of_ne hbd.symm, Function.update_of_ne had.symm]
      induction Y (f c ⊗ₜ[k] f d) using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp [hu, hv]
      | tmul u v =>
        simp only [Θ, TensorProduct.lift.tmul, LinearMap.mk₂_apply, insertTwo_tmul]
        rw [update_update_update had.symm hbd.symm, update_update_update hac.symm hbc.symm]
  rw [h₁]
  exact h₂ _ _ rfl

/-- **The braid relation.** An operator on `W ⊗ W` that satisfies the Yang–Baxter equation on
`W ⊗ (W ⊗ W)` gives operators on neighbouring factors that satisfy the braid relation. -/
theorem adjacentOperator_braid (i j : Fin (n - 1)) (hij : (j : ℕ) = i + 1)
    (X : Module.End k (W ⊗[k] W))
    (hX : (TensorProduct.assoc k W W W).conj (X.rTensor W) * X.lTensor W *
        (TensorProduct.assoc k W W W).conj (X.rTensor W) =
      X.lTensor W * (TensorProduct.assoc k W W W).conj (X.rTensor W) * X.lTensor W) :
    adjacentOperator k W n i X * adjacentOperator k W n j X * adjacentOperator k W n i X =
      adjacentOperator k W n j X * adjacentOperator k W n i X * adjacentOperator k W n j X := by
  have hj := j.isLt
  let a : Fin n := ⟨i, by omega⟩
  let b : Fin n := ⟨i + 1, by omega⟩
  let c : Fin n := ⟨i + 2, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply]
  let L := insertThree (k := k) hab hac hbc f
  have hf : PiTensorProduct.tprod k f = L (f a ⊗ₜ[k] (f b ⊗ₜ[k] f c)) := by
    simp [L, insertThree_tmul]
  have h₁ : ∀ z, adjacentOperator k W n i X (L z) =
      L ((TensorProduct.assoc k W W W).conj (X.rTensor W) z) := by
    intro z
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
        rw [TensorProduct.assoc_tmul, insertThree_tmul,
          adjacentOperator_tprod i hab rfl rfl, LinearMap.rTensor_tmul]
        simp only [Function.update_of_ne hac, Function.update_of_ne hbc,
          Function.update_of_ne hab, Function.update_self]
        induction X (x ⊗ₜ[k] y) using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
        | tmul u v =>
          rw [TensorProduct.assoc_tmul, insertThree_tmul, insertTwo_tmul]
          congr 1
          funext l
          simp only [Function.update_apply]
          split_ifs <;> first
            | rfl
            | simp_all [a, b, c, Fin.ext_iff]
  have h₂ : ∀ z, adjacentOperator k W n j X (L z) = L (X.lTensor W z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x p =>
      induction p using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
      | tmul y w =>
        rw [insertThree_tmul, adjacentOperator_tprod j hbc (by simp [b, hij])
          (by simp [c, hij]), LinearMap.lTensor_tmul]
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
  rw [hf, h₁, h₂, h₁, h₂, h₁, h₂]
  exact congrArg L (LinearMap.congr_fun hX _)

end TensorPower
