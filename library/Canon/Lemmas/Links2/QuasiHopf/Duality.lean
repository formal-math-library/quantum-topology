/-
Evaluation and coevaluation for representations of a quasi-bialgebra with an antipode.
-/
import Canon.Lemmas.Hopf.RepCoevaluation
import Canon.Published2.QuasiHopf.Dual
import Canon.Published2.QuasiHopf.Tensor

/-!
# Evaluation and coevaluation changed by elements of the algebra

Let an algebra `H` act on a vector space `V`, and on the dual `V*` through an anti-endomorphism `S`.
For elements `α` and `β` of `H` there are the evaluation `φ ⊗ v ↦ φ(α v)` on `V* ⊗ V` and the
coevaluation `1 ↦ ∑ β vᵢ ⊗ φᵢ` in `V ⊗ V*`. This file computes what an element of a tensor power of
`H` does between them. The second half does the same on the other side, with an inverse `T` of `S`.
-/

open TensorProduct

namespace Published2.QuasiHopf

variable {k H : Type*} [Field k] [Ring H] [Algebra k H]
variable {V : Type*} [AddCommGroup V] [Module k V] (ρ : H →ₐ[k] Module.End k V)

/-- The evaluation `φ ⊗ v ↦ φ(α v)`. -/
noncomputable def evalBy (α : H) : Module.Dual k V ⊗[k] V →ₗ[k] k :=
  contractLeft k V ∘ₗ TensorProduct.map LinearMap.id (ρ α)

/-- The coevaluation `1 ↦ ∑ β vᵢ ⊗ φᵢ`, for a basis `vᵢ` with dual basis `φᵢ`. -/
noncomputable def coevalBy [Module.Finite k V] (β : H) :
    k →ₗ[k] V ⊗[k] Module.Dual k V :=
  TensorProduct.map (ρ β) LinearMap.id ∘ₗ coevaluation k V

variable {S : H →ₗ[k] H} (one : S 1 = 1) (mul : ∀ a b : H, S (a * b) = S b * S a)

/-- The evaluation by `α`, after the action of `x = ∑ a ⊗ b` on `V* ⊗ V`, is the evaluation by
`∑ S(a) α b`. -/
theorem evalBy_outerRep (α : H) (x : H ⊗[k] H) :
    evalBy ρ α ∘ₗ outerRep (dualRep S one mul ρ) ρ x =
      evalBy ρ (Hopf.mulInsertTwo S α LinearMap.id x) := by
  induction x with
  | zero =>
    simp only [evalBy, map_zero, LinearMap.comp_zero, TensorProduct.map_zero_right]
  | tmul a b =>
    refine TensorProduct.ext' fun φ v => ?_
    show φ (ρ (S a) (ρ α (ρ b v))) = φ (ρ (Hopf.mulInsertTwo S α LinearMap.id (a ⊗ₜ b)) v)
    rw [Hopf.mulInsertTwo_tmul, map_mul, map_mul]
    rfl
  | add x y hx hy =>
    rw [map_add, LinearMap.comp_add, hx, hy]
    simp only [evalBy, map_add, LinearMap.comp_add, TensorProduct.map_add_right]

/-- The endomorphism that belongs to the coevaluation by `β` is the action of `β`. -/
theorem tensorDualToEnd_coevalBy [Module.Finite k V] (β : H) :
    LinearMap.tensorDualToEnd k V (coevalBy ρ β 1) = ρ β := by
  refine (LinearMap.tensorDualToEnd_map (ρ β) LinearMap.id (coevaluation k V 1)).trans ?_
  rw [LinearMap.tensorDualToEnd_coevaluation]
  rfl

/-- The action of `x = ∑ a ⊗ b` on the coevaluation by `β` is the coevaluation by `∑ a β S(b)`. -/
theorem outerRep_coevalBy [Module.Finite k V] (β : H) (x : H ⊗[k] H) :
    outerRep ρ (dualRep S one mul ρ) x ∘ₗ coevalBy ρ β =
      coevalBy ρ (Hopf.mulInsertTwo LinearMap.id β S x) := by
  refine LinearMap.ext_ring (LinearMap.tensorDualToEnd_injective ?_)
  rw [tensorDualToEnd_coevalBy, LinearMap.comp_apply]
  induction x with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul a b =>
    refine (LinearMap.tensorDualToEnd_map (ρ a) (ρ (S b)) _).trans ?_
    rw [tensorDualToEnd_coevalBy, Hopf.mulInsertTwo_tmul, map_mul, map_mul]
    rfl
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- The evaluation of the last two factors of `t ⊗ v`, where `t` is in `V ⊗ V*`: the endomorphism
that belongs to `t`, applied to `α v`. -/
theorem map_evalBy_assoc (α : H) (t : V ⊗[k] Module.Dual k V) (v : V) :
    TensorProduct.map LinearMap.id (evalBy ρ α)
        (TensorProduct.assoc k V (Module.Dual k V) V (t ⊗ₜ v)) =
      LinearMap.tensorDualToEnd k V t (ρ α v) ⊗ₜ 1 := by
  induction t with
  | zero => simp only [zero_tmul, map_zero, LinearMap.zero_apply]
  | tmul w φ =>
    show w ⊗ₜ φ (ρ α v) = (φ (ρ α v) • w) ⊗ₜ 1
    rw [smul_tmul, smul_eq_mul, mul_one]
  | add t t' h h' => simp only [add_tmul, map_add, LinearMap.add_apply, h, h']

/-- Coevaluation on the left of `V`, the action of `x = ∑ a ⊗ b ⊗ c` and evaluation on the right:
the action of `∑ a β S(b) α c`. -/
theorem evalBy_coevalBy_right [Module.Finite k V] (α β : H) (x : (H ⊗[k] H) ⊗[k] H) :
    TensorProduct.map LinearMap.id (evalBy ρ α) ∘ₗ
        (TensorProduct.assoc k V (Module.Dual k V) V).toLinearMap ∘ₗ
          outerRep (outerRep ρ (dualRep S one mul ρ)) ρ x ∘ₗ
            TensorProduct.map (coevalBy ρ β) LinearMap.id =
      (TensorProduct.rid k V).symm.toLinearMap ∘ₗ
        ρ (Hopf.mulInsertThree LinearMap.id β S α LinearMap.id x) ∘ₗ
          (TensorProduct.lid k V).toLinearMap := by
  induction x with
  | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | tmul y c =>
    refine TensorProduct.ext (LinearMap.ext_ring (LinearMap.ext fun v => ?_))
    show TensorProduct.map LinearMap.id (evalBy ρ α) (TensorProduct.assoc k V _ V
        (outerRep ρ (dualRep S one mul ρ) y (coevalBy ρ β 1) ⊗ₜ ρ c v)) =
      ρ (Hopf.mulInsertThree LinearMap.id β S α LinearMap.id (y ⊗ₜ c)) ((1 : k) • v) ⊗ₜ 1
    rw [map_evalBy_assoc, ← LinearMap.comp_apply (outerRep ρ _ y), outerRep_coevalBy,
      tensorDualToEnd_coevalBy, Hopf.mulInsertThree_tmul_right, one_smul, map_mul, map_mul]
    rfl
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]

/-- The evaluation of the first two factors of `φ ⊗ t`, where `t` is in `V ⊗ V*`: the form `φ` after
`α` and the endomorphism that belongs to `t`. -/
theorem map_evalBy_assoc_symm (α : H) (φ : Module.Dual k V)
    (t : V ⊗[k] Module.Dual k V) :
    TensorProduct.map (evalBy ρ α) LinearMap.id
        ((TensorProduct.assoc k (Module.Dual k V) V (Module.Dual k V)).symm (φ ⊗ₜ t)) =
      1 ⊗ₜ (φ ∘ₗ ρ α ∘ₗ LinearMap.tensorDualToEnd k V t) := by
  induction t with
  | zero => simp only [tmul_zero, map_zero, LinearMap.comp_zero]
  | tmul w ψ =>
    show φ (ρ α w) ⊗ₜ ψ = 1 ⊗ₜ _
    rw [← mul_one (φ (ρ α w)), ← smul_eq_mul, smul_tmul]
    refine congrArg _ (LinearMap.ext fun v => ?_)
    show φ (ρ α w) * ψ v = φ (ρ α (ψ v • w))
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  | add t t' h h' => simp only [tmul_add, map_add, LinearMap.comp_add, h, h']

/-- Coevaluation on the right of `V*`, the action of `x = ∑ a ⊗ b ⊗ c` and evaluation on the left:
the transpose of the action of `∑ S(a) α b β S(c)`. -/
theorem evalBy_coevalBy_left [Module.Finite k V] (α β : H) (x : (H ⊗[k] H) ⊗[k] H) :
    TensorProduct.map (evalBy ρ α) LinearMap.id ∘ₗ
        outerRep (outerRep (dualRep S one mul ρ) ρ) (dualRep S one mul ρ) x ∘ₗ
          (TensorProduct.assoc k (Module.Dual k V) V (Module.Dual k V)).symm.toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id (coevalBy ρ β) =
      (TensorProduct.lid k (Module.Dual k V)).symm.toLinearMap ∘ₗ
        Module.Dual.transpose (R := k) (ρ (Hopf.mulInsertThree S α LinearMap.id β S x)) ∘ₗ
          (TensorProduct.rid k (Module.Dual k V)).toLinearMap := by
  induction x with
  | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | tmul y c =>
    induction y with
    | zero => simp only [zero_tmul, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    | tmul a b =>
      refine TensorProduct.ext (LinearMap.ext fun φ => LinearMap.ext_ring ?_)
      have h (t : V ⊗[k] Module.Dual k V) :
          outerRep (outerRep (dualRep S one mul ρ) ρ) (dualRep S one mul ρ) ((a ⊗ₜ b) ⊗ₜ c)
            ((TensorProduct.assoc k _ V _).symm (φ ⊗ₜ t)) =
          (TensorProduct.assoc k _ V _).symm
            (dualRep S one mul ρ a φ ⊗ₜ outerRep ρ (dualRep S one mul ρ) (b ⊗ₜ c) t) := by
        induction t with
        | zero => simp only [tmul_zero, map_zero]
        | tmul v ψ => rfl
        | add t t' h h' => simp only [tmul_add, map_add, h, h']
      refine (congrArg (TensorProduct.map (evalBy ρ α) LinearMap.id)
        (h (coevalBy ρ β 1))).trans ?_
      rw [map_evalBy_assoc_symm, ← LinearMap.comp_apply (outerRep ρ _ _),
        outerRep_coevalBy, tensorDualToEnd_coevalBy]
      refine congrArg (TensorProduct.mk k k (Module.Dual k V) 1) (LinearMap.ext fun v => ?_)
      show φ (ρ (S a) (ρ α (ρ (Hopf.mulInsertTwo LinearMap.id β S (b ⊗ₜ c)) v))) =
        (1 : k) • φ (ρ (Hopf.mulInsertThree S α LinearMap.id β S ((a ⊗ₜ b) ⊗ₜ c)) v)
      rw [one_smul, Hopf.mulInsertTwo_tmul, Hopf.mulInsertThree_tmul]
      simp only [map_mul, Module.End.mul_apply, LinearMap.id_apply]
    | add y y' hy hy' =>
      simp only [add_tmul, map_add, LinearMap.comp_add, LinearMap.add_comp, hy, hy']
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]

/-- The evaluation `v ⊗ φ ↦ φ(α v)`. -/
noncomputable def evalFlip (α : H) : V ⊗[k] Module.Dual k V →ₗ[k] k :=
  evalBy ρ α ∘ₗ (TensorProduct.comm k V (Module.Dual k V)).toLinearMap

/-- The coevaluation `1 ↦ ∑ φᵢ ⊗ β vᵢ`, for a basis `vᵢ` with dual basis `φᵢ`. -/
noncomputable def coevalFlip [Module.Finite k V] (β : H) :
    k →ₗ[k] Module.Dual k V ⊗[k] V :=
  (TensorProduct.comm k V (Module.Dual k V)).toLinearMap ∘ₗ coevalBy ρ β

variable {T : H →ₗ[k] H} (one' : T 1 = 1) (mul' : ∀ a b : H, T (a * b) = T b * T a)
  (hT : ∀ a, T (S a) = a)

include hT in
/-- The evaluation by `T(α)` on `V ⊗ V*`, after the action of `x = ∑ a ⊗ b`, is the evaluation by
`T(∑ S(a) α b)`. -/
theorem evalFlip_outerRep (α : H) (x : H ⊗[k] H) :
    evalFlip ρ (T α) ∘ₗ outerRep ρ (dualRep T one' mul' ρ) x =
      evalFlip ρ (T (Hopf.mulInsertTwo S α LinearMap.id x)) := by
  induction x with
  | zero =>
    simp only [evalFlip, evalBy, map_zero, LinearMap.comp_zero, LinearMap.zero_comp,
      TensorProduct.map_zero_right]
  | tmul a b =>
    refine TensorProduct.ext' fun v φ => ?_
    show φ (ρ (T b) (ρ (T α) (ρ a v))) =
      φ (ρ (T (Hopf.mulInsertTwo S α LinearMap.id (a ⊗ₜ b))) v)
    rw [Hopf.mulInsertTwo_tmul, mul', mul', hT, map_mul, map_mul]
    rfl
  | add x y hx hy =>
    rw [map_add, LinearMap.comp_add, hx, hy]
    simp only [evalFlip, evalBy, map_add, LinearMap.comp_add, LinearMap.add_comp,
      TensorProduct.map_add_right]

include hT in
/-- The action of `x = ∑ a ⊗ b` on the coevaluation by `T(β)` in `V* ⊗ V` is the coevaluation by
`T(∑ a β S(b))`. -/
theorem outerRep_coevalFlip [Module.Finite k V] (β : H) (x : H ⊗[k] H) :
    outerRep (dualRep T one' mul' ρ) ρ x ∘ₗ coevalFlip ρ (T β) =
      coevalFlip ρ (T (Hopf.mulInsertTwo LinearMap.id β S x)) := by
  refine LinearMap.ext_ring ((TensorProduct.comm k V (Module.Dual k V)).symm.injective
    (LinearMap.tensorDualToEnd_injective ?_))
  refine Eq.trans ?_ ((congrArg (LinearMap.tensorDualToEnd k V) ((TensorProduct.comm k V
    (Module.Dual k V)).symm_apply_apply _)).trans (tensorDualToEnd_coevalBy ρ _)).symm
  induction x with
  | zero => simp only [map_zero, LinearMap.comp_apply, LinearMap.zero_apply]
  | tmul a b =>
    have h (t : V ⊗[k] Module.Dual k V) : (TensorProduct.comm k V (Module.Dual k V)).symm
        (outerRep (dualRep T one' mul' ρ) ρ (a ⊗ₜ b) (TensorProduct.comm k V _ t)) =
        TensorProduct.map (ρ b) (Module.Dual.transpose (R := k) (ρ (T a))) t := by
      induction t with
      | zero => simp only [map_zero]
      | tmul v φ => rfl
      | add t t' h h' => simp only [map_add, h, h']
    refine (congrArg (LinearMap.tensorDualToEnd k V) (h _)).trans
      ((LinearMap.tensorDualToEnd_map _ _ _).trans ?_)
    rw [tensorDualToEnd_coevalBy, Hopf.mulInsertTwo_tmul, mul', mul', hT, map_mul, map_mul]
    rfl
  | add x y hx hy =>
    simp only [map_add, LinearMap.comp_apply, LinearMap.add_apply] at hx hy ⊢
    rw [hx, hy]

/-- The evaluation of the first two factors of `v ⊗ t`, where `t` is in `V* ⊗ V`: the endomorphism
that belongs to `t`, applied to `α v`. -/
theorem map_evalFlip_assoc_symm (α : H) (v : V) (t : V ⊗[k] Module.Dual k V) :
    TensorProduct.map (evalFlip ρ α) LinearMap.id ((TensorProduct.assoc k V (Module.Dual k V)
        V).symm (v ⊗ₜ TensorProduct.comm k V (Module.Dual k V) t)) =
      1 ⊗ₜ LinearMap.tensorDualToEnd k V t (ρ α v) := by
  induction t with
  | zero => simp only [map_zero, tmul_zero, LinearMap.zero_apply]
  | tmul w φ =>
    show φ (ρ α v) ⊗ₜ w = 1 ⊗ₜ (φ (ρ α v) • w)
    rw [← smul_tmul, smul_eq_mul, mul_one]
  | add t t' h h' => simp only [tmul_add, map_add, LinearMap.add_apply, h, h']

/-- The evaluation of the last two factors of `t ⊗ φ`, where `t` is in `V* ⊗ V`: the form `φ` after
`α` and the endomorphism that belongs to `t`. -/
theorem map_evalFlip_assoc (α : H) (φ : Module.Dual k V) (t : V ⊗[k] Module.Dual k V) :
    TensorProduct.map LinearMap.id (evalFlip ρ α) (TensorProduct.assoc k (Module.Dual k V) V
        (Module.Dual k V) (TensorProduct.comm k V (Module.Dual k V) t ⊗ₜ φ)) =
      (φ ∘ₗ ρ α ∘ₗ LinearMap.tensorDualToEnd k V t) ⊗ₜ 1 := by
  induction t with
  | zero => simp only [map_zero, zero_tmul, LinearMap.comp_zero]
  | tmul w ψ =>
    show ψ ⊗ₜ φ (ρ α w) = _ ⊗ₜ 1
    rw [← mul_one (φ (ρ α w)), ← smul_eq_mul, ← smul_tmul]
    refine congrArg (fun χ : Module.Dual k V => χ ⊗ₜ[k] (1 : k)) (LinearMap.ext fun v => ?_)
    show φ (ρ α w) * ψ v = φ (ρ α (ψ v • w))
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  | add t t' h h' => simp only [add_tmul, map_add, LinearMap.comp_add, h, h']

include hT in
/-- Coevaluation on the right of `V`, the action of `x = ∑ a ⊗ b ⊗ c` and evaluation on the left:
the action of `T(∑ S(a) α b β S(c))`. -/
theorem evalFlip_coevalFlip_left [Module.Finite k V] (α β : H)
    (x : (H ⊗[k] H) ⊗[k] H) :
    TensorProduct.map (evalFlip ρ (T α)) LinearMap.id ∘ₗ
        outerRep (outerRep ρ (dualRep T one' mul' ρ)) ρ x ∘ₗ
          (TensorProduct.assoc k V (Module.Dual k V) V).symm.toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id (coevalFlip ρ (T β)) =
      (TensorProduct.lid k V).symm.toLinearMap ∘ₗ
        ρ (T (Hopf.mulInsertThree S α LinearMap.id β S x)) ∘ₗ
          (TensorProduct.rid k V).toLinearMap := by
  induction x with
  | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | tmul y c =>
    induction y with
    | zero => simp only [zero_tmul, map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    | tmul a b =>
      refine TensorProduct.ext (LinearMap.ext fun v => LinearMap.ext_ring ?_)
      have h (t : Module.Dual k V ⊗[k] V) :
          outerRep (outerRep ρ (dualRep T one' mul' ρ)) ρ ((a ⊗ₜ b) ⊗ₜ c)
            ((TensorProduct.assoc k V _ V).symm (v ⊗ₜ t)) =
          (TensorProduct.assoc k V _ V).symm
            (ρ a v ⊗ₜ outerRep (dualRep T one' mul' ρ) ρ (b ⊗ₜ c) t) := by
        induction t with
        | zero => simp only [tmul_zero, map_zero]
        | tmul φ w => rfl
        | add t t' h h' => simp only [tmul_add, map_add, h, h']
      refine (congrArg (TensorProduct.map (evalFlip ρ (T α)) LinearMap.id)
        (h (coevalFlip ρ (T β) 1))).trans ?_
      rw [← LinearMap.comp_apply (outerRep _ ρ _), outerRep_coevalFlip ρ one' mul' hT]
      refine (map_evalFlip_assoc_symm ρ _ _ _).trans ?_
      rw [tensorDualToEnd_coevalBy]
      show 1 ⊗ₜ _ = 1 ⊗ₜ ρ (T (Hopf.mulInsertThree S α LinearMap.id β S ((a ⊗ₜ b) ⊗ₜ c)))
        ((1 : k) • v)
      rw [one_smul, Hopf.mulInsertTwo_tmul, Hopf.mulInsertThree_tmul]
      simp only [mul', hT, map_mul, Module.End.mul_apply, LinearMap.id_apply]
    | add y y' hy hy' =>
      simp only [add_tmul, map_add, LinearMap.comp_add, LinearMap.add_comp, hy, hy']
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]

include hT in
/-- Coevaluation on the left of `V*`, the action of `x = ∑ a ⊗ b ⊗ c` and evaluation on the right:
the transpose of the action of `T(∑ a β S(b) α c)`. -/
theorem evalFlip_coevalFlip_right [Module.Finite k V] (α β : H)
    (x : (H ⊗[k] H) ⊗[k] H) :
    TensorProduct.map LinearMap.id (evalFlip ρ (T α)) ∘ₗ
        (TensorProduct.assoc k (Module.Dual k V) V (Module.Dual k V)).toLinearMap ∘ₗ
          outerRep (outerRep (dualRep T one' mul' ρ) ρ) (dualRep T one' mul' ρ) x ∘ₗ
            TensorProduct.map (coevalFlip ρ (T β)) LinearMap.id =
      (TensorProduct.rid k (Module.Dual k V)).symm.toLinearMap ∘ₗ
        Module.Dual.transpose (R := k)
          (ρ (T (Hopf.mulInsertThree LinearMap.id β S α LinearMap.id x))) ∘ₗ
          (TensorProduct.lid k (Module.Dual k V)).toLinearMap := by
  induction x with
  | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  | tmul y c =>
    refine TensorProduct.ext (LinearMap.ext_ring (LinearMap.ext fun φ => ?_))
    show TensorProduct.map LinearMap.id (evalFlip ρ (T α)) (TensorProduct.assoc k _ V _
        (outerRep (dualRep T one' mul' ρ) ρ y (coevalFlip ρ (T β) 1) ⊗ₜ
          dualRep T one' mul' ρ c φ)) =
      (((1 : k) • φ) ∘ₗ
        ρ (T (Hopf.mulInsertThree LinearMap.id β S α LinearMap.id (y ⊗ₜ c)))) ⊗ₜ 1
    rw [← LinearMap.comp_apply (outerRep _ ρ _), outerRep_coevalFlip ρ one' mul' hT]
    refine (map_evalFlip_assoc ρ _ _ _).trans ?_
    rw [tensorDualToEnd_coevalBy, Hopf.mulInsertThree_tmul_right, one_smul, mul', mul', map_mul,
      map_mul]
    rfl
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]

section Antipode

variable [Module.Finite k V] {Q : Hopf.QuasiBialgebra k H} {α β : H} (h : Q.IsAntipode S α β)

/-- For an antipode `(S, α, β)` the coevaluation by `β` is a homomorphism of representations. -/
theorem coevalBy_isRepHom :
    Hopf.IsRepHom ((Algebra.lmul k k).comp Q.counit) (tensorRep Q ρ (dualRep S h.1 h.2.1 ρ))
      (coevalBy ρ β) := by
  intro a
  refine Eq.trans ?_ (outerRep_coevalBy ρ h.1 h.2.1 β (Q.comul a)).symm
  rw [h.2.2.2.1]
  refine LinearMap.ext_ring ?_
  show coevalBy ρ β (Q.counit a • 1) = coevalBy ρ (Q.counit a • β) 1
  rw [map_smul, coevalBy, coevalBy, map_smul, TensorProduct.map_smul_left]
  rfl

omit [Module.Finite k V] in
/-- For an antipode `(S, α, β)` the evaluation by `α` is a homomorphism of representations. -/
theorem evalBy_isRepHom :
    Hopf.IsRepHom (tensorRep Q (dualRep S h.1 h.2.1 ρ) ρ) ((Algebra.lmul k k).comp Q.counit)
      (evalBy ρ α) := by
  intro a
  refine (evalBy_outerRep ρ h.1 h.2.1 α (Q.comul a)).trans ?_
  rw [h.2.2.1]
  refine TensorProduct.ext' fun φ v => ?_
  show φ (ρ (Q.counit a • α) v) = Q.counit a • φ (ρ α v)
  rw [map_smul, LinearMap.smul_apply, map_smul]

/-- For an antipode `(S, α, β)` the zigzag identity holds on `V*`. -/
theorem evalBy_coevalBy_dual :
    TensorProduct.map (evalBy ρ α) LinearMap.id ∘ₗ
        (assoc Q (dualRep S h.1 h.2.1 ρ) ρ (dualRep S h.1 h.2.1 ρ)).symm.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (coevalBy ρ β) =
      (TensorProduct.lid k (Module.Dual k V)).symm.toLinearMap ∘ₗ
        (TensorProduct.rid k (Module.Dual k V)).toLinearMap := by
  refine (evalBy_coevalBy_left ρ h.1 h.2.1 α β Q.associator⁻¹.val).trans ?_
  rw [h.2.2.2.2.2, map_one]
  rfl

/-- For an antipode `(S, α, β)` the zigzag identity holds on `V`. -/
theorem evalBy_coevalBy :
    TensorProduct.map LinearMap.id (evalBy ρ α) ∘ₗ
        (assoc Q ρ (dualRep S h.1 h.2.1 ρ) ρ).toLinearMap ∘ₗ
          TensorProduct.map (coevalBy ρ β) LinearMap.id =
      (TensorProduct.rid k V).symm.toLinearMap ∘ₗ (TensorProduct.lid k V).toLinearMap := by
  refine (evalBy_coevalBy_right ρ h.1 h.2.1 α β Q.associator.val).trans ?_
  rw [h.2.2.2.2.1, map_one]
  rfl

include hT h

/-- For an antipode `(S, α, β)` and the inverse `T` of `S` the coevaluation by `T(β)` is a
homomorphism of representations. -/
theorem coevalFlip_isRepHom :
    Hopf.IsRepHom ((Algebra.lmul k k).comp Q.counit) (tensorRep Q (dualRep T one' mul' ρ) ρ)
      (coevalFlip ρ (T β)) := by
  intro a
  refine Eq.trans ?_ (outerRep_coevalFlip ρ one' mul' hT β (Q.comul a)).symm
  rw [h.2.2.2.1]
  refine LinearMap.ext_ring ?_
  show coevalFlip ρ (T β) (Q.counit a • 1) = coevalFlip ρ (T (Q.counit a • β)) 1
  rw [map_smul, map_smul, coevalFlip, coevalFlip, coevalBy, coevalBy, map_smul,
    TensorProduct.map_smul_left, LinearMap.smul_comp, LinearMap.comp_smul]
  rfl

omit [Module.Finite k V] in
/-- For an antipode `(S, α, β)` and the inverse `T` of `S` the evaluation by `T(α)` is a
homomorphism of representations. -/
theorem evalFlip_isRepHom :
    Hopf.IsRepHom (tensorRep Q ρ (dualRep T one' mul' ρ)) ((Algebra.lmul k k).comp Q.counit)
      (evalFlip ρ (T α)) := by
  intro a
  refine (evalFlip_outerRep ρ one' mul' hT α (Q.comul a)).trans ?_
  rw [h.2.2.1]
  refine TensorProduct.ext' fun v φ => ?_
  show φ (ρ (T (Q.counit a • α)) v) = Q.counit a • φ (ρ (T α) v)
  rw [map_smul, map_smul, LinearMap.smul_apply, map_smul]

/-- For an antipode `(S, α, β)` and the inverse `T` of `S` the zigzag identity holds on `V`. -/
theorem evalFlip_coevalFlip :
    TensorProduct.map (evalFlip ρ (T α)) LinearMap.id ∘ₗ
        (assoc Q ρ (dualRep T one' mul' ρ) ρ).symm.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (coevalFlip ρ (T β)) =
      (TensorProduct.lid k V).symm.toLinearMap ∘ₗ (TensorProduct.rid k V).toLinearMap := by
  refine (evalFlip_coevalFlip_left ρ one' mul' hT α β Q.associator⁻¹.val).trans ?_
  rw [h.2.2.2.2.2, one', map_one]
  rfl

/-- For an antipode `(S, α, β)` and the inverse `T` of `S` the zigzag identity holds on `V*`. -/
theorem evalFlip_coevalFlip_dual :
    TensorProduct.map LinearMap.id (evalFlip ρ (T α)) ∘ₗ
        (assoc Q (dualRep T one' mul' ρ) ρ (dualRep T one' mul' ρ)).toLinearMap ∘ₗ
          TensorProduct.map (coevalFlip ρ (T β)) LinearMap.id =
      (TensorProduct.rid k (Module.Dual k V)).symm.toLinearMap ∘ₗ
        (TensorProduct.lid k (Module.Dual k V)).toLinearMap := by
  refine (evalFlip_coevalFlip_right ρ one' mul' hT α β Q.associator.val).trans ?_
  rw [h.2.2.2.2.1, one', map_one]
  rfl

end Antipode

end Published2.QuasiHopf
