/-
A snake of bimodules through tensor products over the ground field.
-/
import Canon.Morita.Companion
import Canon.Morita.ExternalTensor
import Canon.Morita.TensorAssoc

/-!
# Snakes of bimodules

Let `M` be a right module over `A ⊗ A'` and `N` a left module over `A' ⊗ A`.  The snake made from
them, `(M ⊗ A) ⊗ (A ⊗ A' ⊗ A) ⊗ (A ⊗ N) ⊗ (A ⊗ k)`, receives `A ⊗ N` by insertion at the place of
an element of `M`, and maps back to `A ⊗ N` along a right linear map out of `M` into `A ⊗ A'`.  A
finite dual basis of `M` writes the identity of the snake as a sum of such composites.

* `HandleCalculus.Snake.sum_insert_readSnake`: this decomposition.
-/

open MulOpposite
open scoped TensorProduct

universe u

namespace HandleCalculus.Snake

open Morita Morita.Bimodule

variable {k : Type u} [CommRing k]

section Collapse

variable {B P Q : Type u} [Ring B] [Algebra k B] [Ring P] [Algebra k P] [Ring Q] [Algebra k Q]
  {X : Type u} [AddCommGroup X] [Module k X] (e : P ≃ₐ[k] Q)

/-- The algebra `P` between `P` and, through `e`, `Q`. -/
abbrev across : Bimodule k P Q P :=
  (Bimodule.regular k P).restrict (AlgHom.id k P) (AlgHom.op e.symm.toAlgHom)

/-- The map `y ⊗ z ↦ y · z` from a product with an algebra. -/
noncomputable def collapseRight (s : Bimodule k B P X) : Tensor s (across e) →ₗ[k] X :=
  Tensor.lift (s.rsmul.toLinearMap.comp (opLinearEquiv k).toLinearMap).flip fun b y z => by
    show s.rsmul (op z) (s.rsmul (op b) y) = s.rsmul (op (b * z)) y
    rw [op_mul, map_mul]
    rfl

/-- The map `w ⊗ y ↦ e w · y` from a product with an algebra. -/
noncomputable def collapseLeft (t : Bimodule k Q B X) : Tensor (across e) t →ₗ[k] X :=
  Tensor.lift (t.lsmul.toLinearMap.comp e.toLinearMap) fun b w y => by
    show t.lsmul (e (w * e.symm b)) y = t.lsmul (e w) (t.lsmul b y)
    rw [map_mul, AlgEquiv.apply_symm_apply, map_mul]
    rfl

theorem collapseRight_lsmul (s : Bimodule k B P X) (b : B) (z : Tensor s (across e)) :
    collapseRight e s ((s.tensor (across e)).lsmul b z) = s.lsmul b (collapseRight e s z) := by
  induction z using Tensor.induction_on with
  | zero => simp only [map_zero]
  | tmul y z => exact (s.lsmul_rsmul b (op z) y).symm
  | add z w hz hw => simp only [map_add, hz, hw]

theorem tmul_collapseRight (s : Bimodule k B P X) (z : Tensor s (across e)) :
    tmul s (across e) (collapseRight e s z) 1 = z := by
  induction z using Tensor.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul y z => exact (tmul_rsmul z y 1).trans (congrArg (tmul _ _ y) (mul_one _))
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]

theorem collapseLeft_lsmul (t : Bimodule k Q B X) (b : P) (z : Tensor (across e) t) :
    collapseLeft e t (((across e).tensor t).lsmul b z) = t.lsmul (e b) (collapseLeft e t z) := by
  induction z using Tensor.induction_on with
  | zero => simp only [map_zero]
  | tmul w y =>
    show t.lsmul (e (b * w)) y = t.lsmul (e b) (t.lsmul (e w) y)
    rw [map_mul, map_mul]
    rfl
  | add z w hz hw => simp only [map_add, hz, hw]

theorem tmul_collapseLeft (t : Bimodule k Q B X) (z : Tensor (across e) t) :
    tmul (across e) t 1 (collapseLeft e t z) = z := by
  induction z using Tensor.induction_on with
  | zero => simp only [map_zero]
  | tmul w y =>
    refine (tmul_rsmul (e w) (1 : P) y).symm.trans (congrArg (fun v => tmul _ _ v y) ?_)
    show 1 * e.symm (e w) = w
    rw [AlgEquiv.symm_apply_apply, one_mul]
  | add z w hz hw => simp only [map_add, hz, hw]

end Collapse

section Snake

variable {A A' : Type u} [Ring A] [Algebra k A] [Ring A'] [Algebra k A'] {M N : Type u}
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  (sM : Bimodule k k (A ⊗[k] A') M) (sN : Bimodule k (A' ⊗[k] A) k N)

/-- The reassociation of the three algebras. -/
abbrev reassoc : (A ⊗[k] A') ⊗[k] A ≃ₐ[k] A ⊗[k] (A' ⊗[k] A) :=
  Algebra.TensorProduct.assoc k k k A A' A

/-- `A ⊗ N` between `A ⊗ (A' ⊗ A)` and `A ⊗ k`. -/
abbrev evSide : Bimodule k (A ⊗[k] (A' ⊗[k] A)) (A ⊗[k] k) (A ⊗[k] N) :=
  (Bimodule.regular k A).extTensor sN

/-- The last two factors of the snake. -/
abbrev lastTwo :=
  (evSide sN).tensor (across (Algebra.TensorProduct.rid k k A))

/-- The last three factors of the snake. -/
abbrev lastThree :=
  (across (reassoc (k := k) (A := A) (A' := A'))).tensor (lastTwo sN)

/-- The snake. -/
abbrev snake :=
  (sM.extTensor (Bimodule.regular k A)).tensor (lastThree sN)

/-- `A ⊗ N`, on which `A` acts from the left on `N` and from the right on `A`. -/
abbrev core : Bimodule k A A (A ⊗[k] N) :=
  (evSide sN).restrict
    (Algebra.TensorProduct.includeRight.comp
      (Algebra.TensorProduct.includeRight : A →ₐ[k] A' ⊗[k] A))
    (AlgHom.op (Algebra.TensorProduct.rid k k A).symm.toAlgHom)

/-- The insertion of `A ⊗ N` into the snake at `m ⊗ 1`. -/
noncomputable def insert (m : M) :
    A ⊗[k] N →ₗ[k] Tensor (sM.extTensor (Bimodule.regular k A)) (lastThree sN) :=
  (tmul _ (lastThree sN) (m ⊗ₜ[k] 1)).comp
    ((tmul _ (lastTwo sN) 1).comp ((tmul (evSide sN) _).flip 1))

theorem insert_apply (m : M) (y : A ⊗[k] N) :
    insert sM sN m y =
      tmul _ (lastThree sN) (m ⊗ₜ[k] 1)
        (tmul _ (lastTwo sN) 1 (tmul (evSide sN) _ y 1)) :=
  rfl

theorem insert_rsmul (m : M) (a : Aᵐᵒᵖ) (y : A ⊗[k] N) :
    insert sM sN m ((core sN).rsmul a y) = (snake sM sN).rsmul a (insert sM sN m y) := by
  simp only [insert_apply, tensor_rsmul_tmul]
  refine congrArg (tmul _ _ _) (congrArg (tmul _ _ _) ?_)
  exact (tmul_rsmul _ y _).trans (congrArg (tmul _ _ y) ((mul_one _).trans (one_mul _).symm))

theorem insert_lsmul (m : M) (a : A) (y : A ⊗[k] N) :
    insert sM sN m ((core sN).lsmul a y) =
      (snake sM sN).lsmul (1 ⊗ₜ[k] a) (insert sM sN m y) := by
  have h : (lastThree sN).lsmul ((1 ⊗ₜ[k] 1) ⊗ₜ[k] a)
      (tmul (across (reassoc (k := k) (A := A) (A' := A'))) (lastTwo sN) 1
        (tmul (evSide sN) _ y 1)) =
      tmul _ (lastTwo sN) 1 (tmul (evSide sN) _ ((core sN).lsmul a y) 1) := by
    refine (tmul_collapseLeft _ (lastTwo sN) _).symm.trans (congrArg (tmul _ _ _) ?_)
    refine (collapseLeft_lsmul _ (lastTwo sN) _ _).trans ?_
    show tmul (evSide sN) _
      ((evSide sN).lsmul (reassoc ((1 ⊗ₜ[k] 1) ⊗ₜ[k] a))
        ((evSide sN).lsmul (reassoc (k := k) (A := A) (A' := A') 1) y)) _ = _
    rw [map_one, map_one]
    rfl
  rw [insert_apply, insert_apply, ← h, ← tmul_rsmul, tensor_lsmul_tmul]
  refine congrArg (fun v => tmul _ _ v _) ?_
  show sM.rsmul (op (1 ⊗ₜ[k] 1)) m ⊗ₜ[k] (1 * a) = sM.lsmul 1 m ⊗ₜ[k] (a * 1)
  rw [← Algebra.TensorProduct.one_def, op_one, map_one, map_one, one_mul, mul_one]

variable {sM}

theorem rTensor_rsmul (ξ : M →ₗ[k] A ⊗[k] A') (hξ : ∀ b m, ξ (sM.rsmul (op b) m) = ξ m * b)
    (b : (A ⊗[k] A') ⊗[k] A) (x : M ⊗[k] A) :
    ξ.rTensor A ((sM.extTensor (Bimodule.regular k A)).rsmul (op b) x) = ξ.rTensor A x * b := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add b b' hb hb' => simp only [op_add, map_add, LinearMap.add_apply, hb, hb', mul_add]
  | tmul b a =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, hx, hx', add_mul]
    | tmul m a0 => simp [hξ]

/-- The reading of the snake along a right linear map out of `M` into `A ⊗ A'`. -/
noncomputable def readSnake (ξ : M →ₗ[k] A ⊗[k] A')
    (hξ : ∀ b m, ξ (sM.rsmul (op b) m) = ξ m * b) :
    Tensor (sM.extTensor (Bimodule.regular k A)) (lastThree sN) →ₗ[k] A ⊗[k] N :=
  Tensor.lift
    (((evSide sN).lsmul.toLinearMap.comp
      ((reassoc (k := k) (A := A) (A' := A')).toLinearMap.comp (ξ.rTensor A))).compl₂
        ((collapseRight (Algebra.TensorProduct.rid k k A) (evSide sN)).comp
          (collapseLeft (reassoc (k := k) (A := A) (A' := A')) (lastTwo sN))))
    fun b x Y => by
      show (evSide sN).lsmul (reassoc (ξ.rTensor A _)) _ =
        (evSide sN).lsmul (reassoc (ξ.rTensor A x))
          (collapseRight _ (evSide sN) (collapseLeft _ (lastTwo sN) ((lastThree sN).lsmul b Y)))
      rw [collapseLeft_lsmul, collapseRight_lsmul, rTensor_rsmul ξ hξ, map_mul, map_mul]
      rfl

theorem readSnake_lsmul (ξ : M →ₗ[k] A ⊗[k] A') (hξ : ∀ b m, ξ (sM.rsmul (op b) m) = ξ m * b)
    (a : A) (z : Tensor (sM.extTensor (Bimodule.regular k A)) (lastThree sN)) :
    readSnake sN ξ hξ ((snake sM sN).lsmul (1 ⊗ₜ[k] a) z) =
      (core sN).lsmul a (readSnake sN ξ hξ z) := by
  induction z using Tensor.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x Y =>
    have hx : ξ.rTensor A ((sM.extTensor (Bimodule.regular k A)).lsmul (1 ⊗ₜ[k] a) x) =
        (1 ⊗ₜ[k] 1) ⊗ₜ[k] a * ξ.rTensor A x := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' hx hx' => simp only [map_add, hx, hx', mul_add]
      | tmul m a0 => simp [← Algebra.TensorProduct.one_def]
    show (evSide sN).lsmul (reassoc (ξ.rTensor A _)) _ =
      (evSide sN).lsmul (reassoc ((1 ⊗ₜ[k] 1) ⊗ₜ[k] a))
        ((evSide sN).lsmul (reassoc (ξ.rTensor A x)) _)
    rw [hx, map_mul, map_mul]
    rfl

theorem readSnake_rsmul (ξ : M →ₗ[k] A ⊗[k] A') (hξ : ∀ b m, ξ (sM.rsmul (op b) m) = ξ m * b)
    (a : Aᵐᵒᵖ) (z : Tensor (sM.extTensor (Bimodule.regular k A)) (lastThree sN)) :
    readSnake sN ξ hξ ((snake sM sN).rsmul a z) = (core sN).rsmul a (readSnake sN ξ hξ z) := by
  induction z using Tensor.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x Y =>
    have hY : collapseRight (Algebra.TensorProduct.rid k k A) (evSide sN)
        (collapseLeft (reassoc (k := k) (A := A) (A' := A')) (lastTwo sN)
          ((lastThree sN).rsmul a Y)) =
        (core sN).rsmul a (collapseRight (Algebra.TensorProduct.rid k k A) (evSide sN)
          (collapseLeft (reassoc (k := k) (A := A) (A' := A')) (lastTwo sN) Y)) := by
      induction Y using Tensor.induction_on with
      | zero => simp only [map_zero]
      | add Y Y' hY hY' => simp only [map_add, hY, hY']
      | tmul w V =>
        show collapseRight _ (evSide sN)
            ((lastTwo sN).lsmul (reassoc w) ((lastTwo sN).rsmul a V)) =
          (core sN).rsmul a (collapseRight _ (evSide sN) ((lastTwo sN).lsmul (reassoc w) V))
        rw [collapseRight_lsmul, collapseRight_lsmul]
        refine Eq.trans (congrArg _ ?_) ((evSide sN).lsmul_rsmul _ _ _)
        induction V using Tensor.induction_on with
        | zero => simp only [map_zero]
        | add V V' hV hV' => simp only [map_add, hV, hV']
        | tmul y v =>
          show (evSide sN).rsmul (op (v * (Algebra.TensorProduct.rid k k A).symm a.unop)) y =
            (evSide sN).rsmul (op ((Algebra.TensorProduct.rid k k A).symm a.unop))
              ((evSide sN).rsmul (op v) y)
          rw [op_mul, map_mul]
          rfl
    show (evSide sN).lsmul (reassoc (ξ.rTensor A x)) (collapseRight _ _ (collapseLeft _ _ _)) =
      (core sN).rsmul a ((evSide sN).lsmul (reassoc (ξ.rTensor A x)) _)
    rw [hY]
    exact (evSide sN).lsmul_rsmul _ _ _

/-- A finite dual basis of `M` writes the identity of the snake as a sum of readings followed by
insertions. -/
theorem sum_insert_readSnake {ι : Type} [Fintype ι] (m : ι → M) (ξ : ι → M →ₗ[k] A ⊗[k] A')
    (hξ : ∀ i b x, ξ i (sM.rsmul (op b) x) = ξ i x * b)
    (hm : ∀ x, ∑ i, sM.rsmul (op (ξ i x)) (m i) = x)
    (z : Tensor (sM.extTensor (Bimodule.regular k A)) (lastThree sN)) :
    ∑ i, insert sM sN (m i) (readSnake sN (ξ i) (hξ i) z) = z := by
  induction z using Tensor.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, Finset.sum_add_distrib, hz, hz']
  | tmul x Y =>
    have hY : ∀ i, insert sM sN (m i) (readSnake sN (ξ i) (hξ i) (tmul _ _ x Y)) =
        tmul _ (lastThree sN)
          ((sM.extTensor (Bimodule.regular k A)).rsmul (op ((ξ i).rTensor A x)) (m i ⊗ₜ[k] 1))
          Y := fun i => by
      rw [tmul_rsmul, insert_apply]
      refine congrArg (tmul _ _ _) ?_
      refine Eq.trans (congrArg (tmul _ _ _) ?_)
        (tmul_collapseLeft _ (lastTwo sN) ((lastThree sN).lsmul _ Y))
      refine Eq.trans ?_ (tmul_collapseRight _ (evSide sN) _)
      rw [collapseLeft_lsmul, collapseRight_lsmul]
      rfl
    simp only [hY]
    rw [← LinearMap.sum_apply, ← map_sum]
    refine congrArg (fun v => tmul _ _ v Y) ?_
    clear hY
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' =>
      simp only [map_add, op_add, LinearMap.add_apply, Finset.sum_add_distrib, hx, hx']
    | tmul x a => simp [← TensorProduct.sum_tmul, hm]

end Snake

end HandleCalculus.Snake
