/-
Tensoring the strands beside a box with a crossing inside it.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.BesideBox

/-!
# Strands beside a box through a crossing inside it

If `Y` below the box is the crossing `B` of the box followed by strands beside it, then the strands
beside the box tensored with `Y` are `B` tensored with the strands beside it, so for a right module
`T` of the box, `(T ⊗ strands) ⊗ Y` is `(T ⊗ B) ⊗ strands`.

## Main definitions

* `FloerLinks.Webster.CrossBeside.placedEquiv`: `B ⊗ strands` as `strands ⊗ Y`.
* `FloerLinks.Webster.CrossBeside.crossEquiv`: the same behind a module of the box.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct RightGradedModuleCat

namespace FloerLinks.Webster

variable {k : Type v} [Field k] {P P' R R' : Type u} [Ring P] [Algebra k P] [Ring P'] [Algebra k P']
  [Ring R] [Algebra k R] [Ring R'] [Algebra k R']

attribute [local instance] tensorLeftModule tensorRightModule

namespace BesideStrip

/-- The unit of the box, below itself. -/
def one (ι : P →ₙₐ[k] R) : BesideStrip ι := mk (ι 1) (by rw [← map_mul, one_mul])

@[simp] theorem val_one (ι : P →ₙₐ[k] R) : (one ι).val = ι 1 := rfl

variable {ι : P →ₙₐ[k] R}

/-- An element commuting with the box acts on the strands beside it. -/
def mulLeft (c : R) (hc : ∀ x, c * ι x = ι x * c) : BesideStrip ι →ₗ[P] BesideStrip ι where
  toFun y := mk (c * y.val) (by rw [← mul_assoc, ← hc, mul_assoc, y.one_mul_val])
  map_add' x y := ext (mul_add _ _ _)
  map_smul' a y := ext (by
    show c * (ι a * y.val) = ι a * (c * y.val)
    rw [← mul_assoc, hc, mul_assoc])

@[simp] theorem val_mulLeft (c : R) (hc : ∀ x, c * ι x = ι x * c) (y : BesideStrip ι) :
    (mulLeft c hc y).val = c * y.val := rfl

end BesideStrip

section BoxTensor

variable {ι : P →ₙₐ[k] R} {L X : Type u} [AddCommGroup L] [Module Pᵐᵒᵖ L] [AddCommGroup X]
  [Module Rᵐᵒᵖ X] {pr : L →+ X} {h : ∀ a l, pr (op a • l) = op (ι a) • pr l}

/-- Placing commutes with the action of the strands. -/
theorem boxTensor_op_smul (b : Rᵐᵒᵖ) (z : BalancedTensorProduct P L (BesideStrip ι)) :
    boxTensor pr h (b • z) = b • boxTensor pr h z := by
  induction z using tmul_induction with
  | zero => simp
  | tmul l y =>
    rw [smul_tmul_right, boxTensor_tmul, boxTensor_tmul, BesideStrip.val_op_smul, op_mul, mul_smul,
      op_unop]
  | add z w hz hw => rw [smul_add, map_add, map_add, smul_add, hz, hw]

variable {A : Type u} [Ring A] [Module A L] [SMulCommClass A Pᵐᵒᵖ L] [Module R' X]
  [SMulCommClass R' Rᵐᵒᵖ X]

omit [Algebra k R'] in
/-- Placing commutes with an action on the box. -/
theorem boxTensor_smul {f : A → R'} (hf : ∀ a l, pr (a • l) = f a • pr l) (a : A)
    (z : BalancedTensorProduct P L (BesideStrip ι)) :
    boxTensor pr h (a • z) = f a • boxTensor pr h z := by
  induction z using tmul_induction with
  | zero => simp
  | tmul l y =>
    rw [smul_tmul_left, boxTensor_tmul, boxTensor_tmul, hf, smul_comm (f a) (op y.val)]
  | add z w hz hw => rw [smul_add, map_add, map_add, smul_add, hz, hw]

end BoxTensor

/-- The strands beside the box acting on a left module. -/
def besideAct (ι : P →ₙₐ[k] R) (Y : Type u) [AddCommGroup Y] [Module R Y] :
    BalancedTensorProduct R (BesideStrip ι) Y →+ Y :=
  lift (AddMonoidHom.mk' (fun j => DistribSMul.toAddMonoidHom Y j.val) fun i j =>
      AddMonoidHom.ext fun y => add_smul i.val j.val y)
    fun j b y => mul_smul j.val b y

/-- The value on a tensor. -/
@[simp] theorem besideAct_tmul (ι : P →ₙₐ[k] R) (Y : Type u) [AddCommGroup Y] [Module R Y]
    (j : BesideStrip ι) (y : Y) : besideAct ι Y (tmulHom R _ Y j y) = j.val • y := rfl

/-- A tensor with the strands beside the box is one with the unit of the box. -/
theorem one_tmul_besideAct {ι : P →ₙₐ[k] R} {Y : Type u} [AddCommGroup Y] [Module R Y]
    (z : BalancedTensorProduct R (BesideStrip ι) Y) :
    tmulHom R _ Y (BesideStrip.one ι) (besideAct ι Y z) = z := by
  induction z using tmul_induction with
  | zero => simp
  | tmul j y =>
    rw [besideAct_tmul, ← tmulHom_balanced]
    exact congrArg (fun i => tmulHom R _ Y i y) (BesideStrip.ext j.one_mul_val)
  | add z w hz hw => rw [map_add, map_add, hz, hw]

variable {𝒟 : ℤ → Submodule k P} {𝒟' : ℤ → Submodule k P'} {ℛ : ℤ → Submodule k R}
  {ℛ' : ℤ → Submodule k R'} {ι : P →ₙₐ[k] R} {ι' : P' →ₙₐ[k] R'} {B : GradedBimodule 𝒟 𝒟' ℤ}
  {Y : GradedBimodule ℛ ℛ' ℤ}

namespace CrossBeside

variable (hY : CrossBeside ι ι' B Y)

/-- What comes from the crossing lies below the box. -/
theorem one_smul_boxTensor (z : BalancedTensorProduct P' B.carrier (BesideStrip ι')) :
    ι 1 • boxTensor hY.κ hY.κ_op_smul z = boxTensor hY.κ hY.κ_op_smul z := by
  induction z using tmul_induction with
  | zero => simp
  | tmul b j => rw [boxTensor_tmul, smul_comm, ← hY.κ_smul, one_smul]
  | add z w hz hw => rw [map_add, smul_add, hz, hw]

/-- `b ⊗ j` as the unit of the box times the crossing followed by the strands. -/
def placed : BalancedTensorProduct P' B.carrier (BesideStrip ι') →ₗ[P]
    BalancedTensorProduct R (BesideStrip ι) Y.carrier where
  toFun z := tmulHom R _ Y.carrier (BesideStrip.one ι) (boxTensor hY.κ hY.κ_op_smul z)
  map_add' z w := by rw [map_add, map_add]
  map_smul' a z := by
    rw [RingHom.id_apply, smul_tmul_left, boxTensor_smul hY.κ_smul, ← tmulHom_balanced]
    exact congrArg (fun i => tmulHom R _ Y.carrier i _) (BesideStrip.ext (by
      show ι 1 * ι a = ι a * ι 1
      rw [← map_mul, ← map_mul, one_mul, mul_one]))

/-- Nothing else is in the strands tensored with `Y`. -/
theorem placed_bijective : Function.Bijective hY.placed := by
  have hact : ∀ z, besideAct ι Y.carrier (hY.placed z) = boxTensor hY.κ hY.κ_op_smul z :=
    fun z => (besideAct_tmul ι Y.carrier _ _).trans (hY.one_smul_boxTensor z)
  refine ⟨fun z w h => hY.injective ?_, fun x => ?_⟩
  · rw [← hact, ← hact, h]
  · obtain ⟨z, hz⟩ := hY.exists_eq (besideAct ι Y.carrier x) (by
      induction x using tmul_induction with
      | zero => simp
      | tmul j y => rw [besideAct_tmul, ← mul_smul, j.one_mul_val]
      | add z w hz hw => rw [map_add, smul_add, hz, hw])
    exact ⟨z, (congrArg (tmulHom R _ Y.carrier (BesideStrip.one ι)) hz).trans
      (one_tmul_besideAct x)⟩

/-- The crossing followed by the strands beside it is the strands beside the box tensored with
`Y`. -/
def placedEquiv : BalancedTensorProduct P' B.carrier (BesideStrip ι') ≃ₗ[P]
    BalancedTensorProduct R (BesideStrip ι) Y.carrier :=
  LinearEquiv.ofBijective hY.placed hY.placed_bijective

variable (T : Type u) [AddCommGroup T] [Module Pᵐᵒᵖ T]

/-- `(T ⊗ B) ⊗ strands` as `(T ⊗ strands) ⊗ Y`. -/
def crossEquiv : BalancedTensorProduct P' (BalancedTensorProduct P T B.carrier) (BesideStrip ι') ≃+
    BalancedTensorProduct R (BalancedTensorProduct P T (BesideStrip ι)) Y.carrier :=
  ((tensorAssoc P P' T B.carrier (BesideStrip ι')).trans
    (AddEquiv.ofBijective (map (LinearMap.id : T →ₗ[Pᵐᵒᵖ] T) hY.placedEquiv.toLinearMap)
      ⟨Function.LeftInverse.injective (g := map LinearMap.id hY.placedEquiv.symm.toLinearMap)
          fun z => by rw [map_map, LinearMap.id_comp, LinearEquiv.symm_comp, map_id],
        map_surjective Function.surjective_id hY.placedEquiv.surjective⟩)).trans
    (tensorAssoc P R T (BesideStrip ι) Y.carrier).symm

/-- The value on a tensor. -/
@[simp] theorem crossEquiv_tmul (r : T) (b : B.carrier) (j : BesideStrip ι') :
    hY.crossEquiv T (tmulHom P' _ _ (tmulHom P T B.carrier r b) j) =
      tmulHom R _ Y.carrier (tmulHom P T (BesideStrip ι) r (BesideStrip.one ι))
        (op j.val • hY.κ b) :=
  rfl

variable {T} {T' : Type u} [AddCommGroup T'] [Module Pᵐᵒᵖ T']

/-- It is natural in the module of the box. -/
theorem crossEquiv_map (f : T →ₗ[Pᵐᵒᵖ] T')
    (z : BalancedTensorProduct P' (BalancedTensorProduct P T B.carrier) (BesideStrip ι')) :
    hY.crossEquiv T' (map (mapRightLinear f) LinearMap.id z) =
      map (mapRightLinear f) LinearMap.id (hY.crossEquiv T z) := by
  induction z using tmul_induction with
  | zero => simp
  | tmul w j =>
    induction w using tmul_induction with
    | zero => simp
    | tmul r b => rfl
    | add a b ha hb => simp only [map_add, AddMonoidHom.add_apply] at ha hb ⊢; rw [ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Diagrams passing through the crossing act alike on both sides. -/
theorem crossEquiv_mulLeft {c : R} {c' : R'} (hc : ∀ x, c * ι x = ι x * c)
    (hc' : ∀ x, c' * ι' x = ι' x * c') (hκ : ∀ b, c • hY.κ b = op c' • hY.κ b)
    (z : BalancedTensorProduct P' (BalancedTensorProduct P T B.carrier) (BesideStrip ι'))
    (f : BalancedTensorProduct P T (BesideStrip ι) →ₗ[Rᵐᵒᵖ]
      BalancedTensorProduct P T (BesideStrip ι))
    (hf : ∀ r j, f (tmulHom P T _ r j) = tmulHom P T _ r (BesideStrip.mulLeft c hc j)) :
    hY.crossEquiv T (map LinearMap.id (BesideStrip.mulLeft c' hc') z) =
      map f LinearMap.id (hY.crossEquiv T z) := by
  induction z using tmul_induction with
  | zero => simp
  | tmul w j =>
    induction w using tmul_induction with
    | zero => simp
    | tmul r b =>
      rw [map_tmulHom, LinearMap.id_apply, crossEquiv_tmul, crossEquiv_tmul, map_tmulHom,
        LinearMap.id_apply, hf, BesideStrip.val_mulLeft, op_mul, mul_smul, ← hκ,
        ← smul_comm c (op j.val), ← tmulHom_balanced, smul_tmul_right]
      exact congrArg (fun i => tmulHom R _ Y.carrier (tmulHom P T _ r i) (op j.val • hY.κ b))
        (BesideStrip.ext (hc 1).symm)
    | add a b ha hb =>
      simp only [map_add, AddMonoidHom.add_apply] at ha hb ⊢; rw [ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

end CrossBeside

end FloerLinks.Webster

end
