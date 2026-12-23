import Canon.Algebra.PDG.Tensor
import Canon.Lemmas.Soergel.Internal
import Canon.Published3.PDG.Bimodule

/-!
# Bimodules as modules over a tensor product

A p-DG `(A, B)`-bimodule is the same as a p-DG module over `A ⊗ Bᵒᵖ`.
-/

noncomputable section

open MulOpposite TensorProduct

namespace Published3.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ}

/-- The opposite of a p-DG algebra. -/
def opAlg (B : PDG.Alg k p δ) : PDG.Alg k p δ where
  carrier := B.carrierᵐᵒᵖ
  grading i := (B.grading i).comap (opLinearEquiv k).symm.toLinearMap
  d := (opLinearEquiv k).toLinearMap ∘ₗ B.d ∘ₗ (opLinearEquiv k).symm.toLinearMap
  isPDGAlgebra :=
    { graded :=
        { one_mem := B.isPDGAlgebra.graded.one_mem
          mul_mem := fun i j a b ha hb => by
            rw [add_comm]
            exact B.isPDGAlgebra.graded.mul_mem hb ha }
      isInternal := by
        classical
        have h := Soergel.Internal.isInternal_map B.grading B.isPDGAlgebra.isInternal
          (opLinearEquiv k).toLinearMap (opLinearEquiv k).surjective fun i v hv => by
            rw [show v = 0 from (opLinearEquiv k).injective (hv.trans (map_zero _).symm), map_zero]
            exact zero_mem _
        refine (funext fun i => ?_ : (fun i => (B.grading i).map (opLinearEquiv k).toLinearMap) =
          fun i => (B.grading i).comap (opLinearEquiv k).symm.toLinearMap) ▸ h
        exact Submodule.map_equiv_eq_comap_symm _ _
      leibniz := fun a b => unop_injective <| by
        show B.d (unop b * unop a) = unop b * B.d (unop a) + B.d (unop b) * unop a
        rw [B.isPDGAlgebra.leibniz, add_comm]
      map_mem := fun i a ha => B.isPDGAlgebra.map_mem i _ ha
      pow_eq_zero := by
        have h : ∀ (n : ℕ) (a : B.carrierᵐᵒᵖ), (((opLinearEquiv k).toLinearMap ∘ₗ B.d ∘ₗ
            (opLinearEquiv k).symm.toLinearMap : Module.End k B.carrierᵐᵒᵖ) ^ n) a =
              op ((B.d ^ n) (unop a)) := fun n a => by
          induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; rfl
        refine LinearMap.ext fun a => (h p a).trans ?_
        rw [B.isPDGAlgebra.pow_eq_zero]
        rfl }

variable [Fact p.Prime] [CharP k p] {A B : PDG.Alg k p δ}

/-- The action of `A ⊗ Bᵒᵖ` on a bimodule. -/
def Bimodule.opAction (X : Bimodule A B) :
    A.carrier ⊗[k] B.carrierᵐᵒᵖ →ₐ[k] Module.End k X.carrier :=
  Algebra.TensorProduct.lift (Algebra.lsmul k k X.carrier) (Algebra.lsmul k k X.carrier)
    fun a b => LinearMap.ext fun x => smul_comm a b x

/-- A p-DG bimodule as a p-DG module over `A ⊗ Bᵒᵖ`. -/
def Bimodule.toTensorOp (X : Bimodule A B) : PDG.Mod (PDG.Alg.tensor A (opAlg B)) :=
  letI : Module (PDG.Alg.tensor A (opAlg B)).carrier X.carrier :=
    Module.compHom _ X.opAction.toRingHom
  haveI : IsScalarTower k (PDG.Alg.tensor A (opAlg B)).carrier X.carrier :=
    ⟨fun c (t : A.carrier ⊗[k] B.carrierᵐᵒᵖ) x => by
      show X.opAction (c • t) x = c • X.opAction t x
      rw [map_smul]; rfl⟩
  { carrier := X.carrier
    grading := X.grading
    d := X.d
    isInternal := X.isInternal
    smul_mem := fun i j (t : A.carrier ⊗[k] B.carrierᵐᵒᵖ) x ht hx => by
      show X.opAction t x ∈ X.grading (i + j)
      refine Submodule.tensorGrading_induction (p := fun t => X.opAction t x ∈ X.grading (i + j))
        (by rw [map_zero]; exact zero_mem _) (fun r s hrs a ha b hb => ?_)
        (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
        (fun c t ht => by rw [map_smul]; exact Submodule.smul_mem _ c ht) ht
      have h := X.smul_mem ha (X.op_smul_mem hx hb)
      rwa [show r + (j + s) = i + j by rw [← hrs]; ring] at h
    map_mem := X.map_mem
    leibniz := fun (t : A.carrier ⊗[k] B.carrierᵐᵒᵖ) x => by
      let D : Module.End k (A.carrier ⊗[k] B.carrierᵐᵒᵖ) :=
        TensorProduct.map A.d LinearMap.id + TensorProduct.map LinearMap.id (opAlg B).d
      show X.d (X.opAction t x) = X.opAction (D t) x + X.opAction t (X.d x)
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        show X.d (a • b • x) = X.opAction (A.d a ⊗ₜ[k] b + a ⊗ₜ[k] op (B.d (unop b))) x +
          a • b • X.d x
        rw [map_add, LinearMap.add_apply]
        show _ = A.d a • b • x + a • op (B.d (unop b)) • x + a • b • X.d x
        rw [X.leibniz, show b = op (unop b) from rfl, X.leibniz_op, smul_add]
        abel
      | add s t hs ht =>
        rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
          LinearMap.add_apply, map_add, hs, ht]
        abel
    pow_eq_zero := X.pow_eq_zero }

/-- A p-DG module over `A ⊗ Bᵒᵖ` as a p-DG bimodule. -/
def Bimodule.ofTensorOp (Y : PDG.Mod (PDG.Alg.tensor A (opAlg B))) : Bimodule A B :=
  let l : A.carrier →ₐ[k] A.carrier ⊗[k] B.carrierᵐᵒᵖ := Algebra.TensorProduct.includeLeft
  let r : B.carrierᵐᵒᵖ →ₐ[k] A.carrier ⊗[k] B.carrierᵐᵒᵖ := Algebra.TensorProduct.includeRight
  letI : Module (A.carrier ⊗[k] B.carrierᵐᵒᵖ) Y.carrier :=
    inferInstanceAs (Module (PDG.Alg.tensor A (opAlg B)).carrier Y.carrier)
  haveI : IsScalarTower k (A.carrier ⊗[k] B.carrierᵐᵒᵖ) Y.carrier :=
    inferInstanceAs (IsScalarTower k (PDG.Alg.tensor A (opAlg B)).carrier Y.carrier)
  letI : Module A.carrier Y.carrier := Module.compHom _ l.toRingHom
  letI : Module B.carrierᵐᵒᵖ Y.carrier := Module.compHom _ r.toRingHom
  haveI : IsScalarTower k A.carrier Y.carrier := ⟨fun c a y => by
    show l (c • a) • y = c • l a • y
    rw [map_smul, smul_assoc]⟩
  haveI : IsScalarTower k B.carrierᵐᵒᵖ Y.carrier := ⟨fun c b y => by
    show r (c • b) • y = c • r b • y
    rw [map_smul, smul_assoc]⟩
  { carrier := Y.carrier
    grading := Y.grading
    d := Y.d
    isInternal := Y.isInternal
    smul_mem := fun i j a y ha hy => by
      have h := Submodule.tmul_mem_tensorGrading (k := k) ha (opAlg B).isPDGAlgebra.graded.one_mem
      rw [add_zero] at h
      exact Y.smul_mem h hy
    map_mem := Y.map_mem
    leibniz := fun a y => by
      have h : B.d 1 = 0 := by simpa using B.isPDGAlgebra.leibniz 1 1
      refine (Y.leibniz (a ⊗ₜ[k] (1 : B.carrierᵐᵒᵖ) : A.carrier ⊗[k] B.carrierᵐᵒᵖ) y).trans ?_
      refine congrArg (· + l a • Y.d y) (congrArg (fun t : A.carrier ⊗[k] B.carrierᵐᵒᵖ => t • y) ?_)
      show A.d a ⊗ₜ[k] (1 : B.carrierᵐᵒᵖ) + a ⊗ₜ[k] op (B.d 1) = A.d a ⊗ₜ[k] (1 : B.carrierᵐᵒᵖ)
      rw [h, op_zero, tmul_zero, add_zero]
    pow_eq_zero := Y.pow_eq_zero
    smulCommClass := ⟨fun a b y => by
      show l a • r b • y = r b • l a • y
      rw [smul_smul, smul_smul]
      exact congrArg (fun t : A.carrier ⊗[k] B.carrierᵐᵒᵖ => t • y)
        ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by
          rw [mul_one, one_mul]
          exact ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans
            (by rw [mul_one, one_mul])).symm))⟩
    op_smul_mem := fun i j y b hy hb => by
      have h := Submodule.tmul_mem_tensorGrading (k := k) A.isPDGAlgebra.graded.one_mem
        (show op b ∈ (opAlg B).grading j from hb)
      rw [zero_add] at h
      rw [add_comm]
      exact Y.smul_mem h hy
    leibniz_op := fun y b => by
      have h : A.d 1 = 0 := by simpa using A.isPDGAlgebra.leibniz 1 1
      refine ((Y.leibniz ((1 : A.carrier) ⊗ₜ[k] op b : A.carrier ⊗[k] B.carrierᵐᵒᵖ) y).trans
        (add_comm _ _)).trans ?_
      refine congrArg (r (op b) • Y.d y + ·)
        (congrArg (fun t : A.carrier ⊗[k] B.carrierᵐᵒᵖ => t • y) ?_)
      show A.d 1 ⊗ₜ[k] op b + (1 : A.carrier) ⊗ₜ[k] op (B.d b) = (1 : A.carrier) ⊗ₜ[k] op (B.d b)
      rw [h, zero_tmul, zero_add] }

end Published3.PDG
