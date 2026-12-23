import Canon.Lemmas.FurtherNotions.ModuliAlgebra.LoopMap
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Matrices

/-!
# The operators of the matrices of the loops

A matrix with entries in an algebra `A` acts on `E ⊗ M` for every `A`-module `M`.  For the moduli
algebra and the matrix of a loop on an object `V` of finite rank this is the operator on `V ⊗ A`
that the entries of the matrix have in the category `Rep_q(G)`.  Carried past an object, it is
conjugated by the R-matrix, so the matrices of loops of different handles have operators that
commute after this.

## Main results

* `FurtherNotions.ModuliAlgebra.mulOperator_loopLeg`: the operator of the matrix of a loop.
* `FurtherNotions.ModuliAlgebra.conjLeft_mulOperator`: the operator carried past an object.
* `FurtherNotions.ModuliAlgebra.mulOperator_exchange`: the operators of loops of different handles.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open scoped MonObj

noncomputable section

namespace FurtherNotions.ModuliAlgebra

section Action

variable {A M : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup M] [Module ℂ M]
  (a : A →ₐ[ℂ] Module.End ℂ M) (E : Type*) [AddCommGroup E] [Module ℂ E]

/-- The action of the matrices with entries in an algebra on `E ⊗ M`, for a module `M`. -/
def matrixAction : Module.End ℂ E ⊗[ℂ] A →ₐ[ℂ] Module.End ℂ (E ⊗[ℂ] M) :=
  Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id ℂ _) a)

/-- A pure tensor `e ⊗ x` acts by `e` on the first factor and by `x` on the second. -/
theorem matrixAction_tmul (e : Module.End ℂ E) (x : A) :
    matrixAction a E (e ⊗ₜ[ℂ] x) = TensorProduct.map e (a x) :=
  rfl

/-- The contraction of a matrix acting on a vector is its coefficient acting. -/
theorem contract_matrixAction (X : Module.End ℂ E ⊗[ℂ] A) (v : E) (m : M)
    (φ : Module.Dual ℂ E) :
    TensorProduct.lid ℂ M (φ.rTensor M (matrixAction a E X (v ⊗ₜ[ℂ] m))) = a (coef X v φ) m := by
  induction X using TensorProduct.induction_on with
  | zero => simp [coef]
  | tmul e x => simp [matrixAction_tmul, entriesOf_tmul]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht, coef]

variable {E} in
/-- A vector of `E ⊗ M` is known by its contractions. -/
theorem eq_of_contract [Module.Finite ℂ E] {s t : E ⊗[ℂ] M}
    (h : ∀ φ : Module.Dual ℂ E, φ.rTensor M s = φ.rTensor M t) : s = t := by
  let b := Module.finBasis ℂ E
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)
  have key : ∀ s : E ⊗[ℂ] M, TensorProduct.equivFinsuppOfBasisLeft b s i =
      TensorProduct.lid ℂ M ((b.coord i).rTensor M s) := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul e m => simp
    | add s t hs ht => simp only [map_add, Finsupp.add_apply, hs, ht]
  rw [key, key, h]

end Action

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q) {g : ℕ}

variable (g) in
/-- The moduli algebra acts on its object by multiplication. -/
def leftMul : moduliAlgebra D g →ₐ[ℂ] Module.End ℂ (moduliRep D g).V :=
  ((toRep D g).conjAlgEquiv ℂ).toAlgHom.comp (Algebra.lmul ℂ (moduliAlgebra D g))

/-- Left multiplication by `a` sends the vector of `b` to the vector of `a b`. -/
theorem leftMul_toRep (a b : moduliAlgebra D g) :
    leftMul D g a (toRep D g b) = toRep D g (a * b) := by
  simp [leftMul, LinearEquiv.conjAlgEquiv]

/-- The entries of the matrix of a loop on an object of finite rank. -/
theorem loopLeg_ofFree_tmul (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q)
    (φ : Module.Dual ℂ V.obj.V) (v : V.obj.V) : (loopLeg D l (ofFree V)).hom.1 (φ ⊗ₜ[ℂ] v) =
      toRep D g (coef (loopMatrix D g l V) v φ) :=
  loopLeg_tmul D l (ofFree V) φ v

/-- **The operator of the matrix of a loop** in the category is the action of the matrix. -/
theorem mulOperator_loopLeg (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) :
    (mulOperator (loopLeg D l (ofFree V))).hom.1 =
      matrixAction (leftMul D g) V.obj.V (loopMatrix D g l V) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  refine TensorProduct.ext' fun (v : V.obj.V) m => ?_
  obtain ⟨a, rfl⟩ := (toRep D g).surjective m
  refine eq_of_contract (E := V.obj.V) fun φ =>
    (TensorProduct.lid ℂ (moduliRep D g).V).injective ?_
  refine Eq.trans ?_ (contract_matrixAction (leftMul D g) V.obj.V (loopMatrix D g l V) v
    (toRep D g a) φ).symm
  have h := congrArg (fun f => f.hom.1 (φ ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] toRep D g a)))
    (AGS.dualEval_matrixOperator μ[moduliObject D g] (loopLeg D l (ofFree V)))
  have key : ∀ s : V.obj.V ⊗[ℂ] (moduliRep D g).V,
      TensorProduct.lid ℂ _ (φ.rTensor _ s) = TensorProduct.lid ℂ _
        ((contractLeft ℂ V.obj.V).rTensor _ ((TensorProduct.assoc ℂ _ _ _).symm (φ ⊗ₜ[ℂ] s))) :=
    fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul v m => simp
      | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
  refine (key _).trans (h.trans ?_)
  exact (congrArg (fun x => repMul D g (x ⊗ₜ[ℂ] toRep D g a)) (loopLeg_ofFree_tmul D l V φ v)).trans
    ((repMul_tmul D g _ _).trans (leftMul_toRep D _ _).symm)

section Factors

variable {A M U V : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] (a : A →ₐ[ℂ] Module.End ℂ M)

/-- A matrix on the second factor acts on the last two factors. -/
theorem assoc_matrixAction_rightFactor (X : Module.End ℂ V ⊗[ℂ] A) (t : (U ⊗[ℂ] V) ⊗[ℂ] M) :
    TensorProduct.assoc ℂ U V M (matrixAction a (U ⊗[ℂ] V) (rightFactor U X) t) =
      (matrixAction a V X).lTensor U (TensorProduct.assoc ℂ U V M t) := by
  refine LinearMap.congr_fun (f := (TensorProduct.assoc ℂ U V M).toLinearMap ∘ₗ
    matrixAction a (U ⊗[ℂ] V) (rightFactor U X)) (g := (matrixAction a V X).lTensor U ∘ₗ
      (TensorProduct.assoc ℂ U V M).toLinearMap) (TensorProduct.ext_threefold fun u v m => ?_) t
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul e x => rfl
  | add s t hs ht => simp_all [map_add, LinearMap.lTensor_add]

/-- A matrix on the first factor acts on the last two factors after an exchange. -/
theorem assoc_comm_matrixAction_leftFactor (X : Module.End ℂ U ⊗[ℂ] A) (t : (U ⊗[ℂ] V) ⊗[ℂ] M) :
    TensorProduct.assoc ℂ V U M ((TensorProduct.comm ℂ U V).toLinearMap.rTensor M
        (matrixAction a (U ⊗[ℂ] V) (leftFactor V X) t)) =
      (matrixAction a U X).lTensor V (TensorProduct.assoc ℂ V U M
        ((TensorProduct.comm ℂ U V).toLinearMap.rTensor M t)) := by
  refine LinearMap.congr_fun (f := (TensorProduct.assoc ℂ V U M).toLinearMap ∘ₗ
    (TensorProduct.comm ℂ U V).toLinearMap.rTensor M ∘ₗ
      matrixAction a (U ⊗[ℂ] V) (leftFactor V X)) (g := (matrixAction a U X).lTensor V ∘ₗ
      (TensorProduct.assoc ℂ V U M).toLinearMap ∘ₗ
        (TensorProduct.comm ℂ U V).toLinearMap.rTensor M) (TensorProduct.ext_threefold
          fun u v m => ?_) t
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul e x => rfl
  | add s t hs ht => simp_all [map_add, LinearMap.lTensor_add]

/-- A constant matrix acts on the factor `E` alone. -/
theorem matrixAction_const (f : Module.End ℂ U) (t : U ⊗[ℂ] M) :
    matrixAction a U (f ⊗ₜ[ℂ] 1) t = f.rTensor M t := by
  rw [matrixAction_tmul, map_one]
  rfl

end Factors

section Exchange

open BraidedCategory

variable [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)] (hβ : IsRBraiding D)

include hβ

/-- A matrix carried past an object is conjugated by the R-matrix. -/
theorem conjLeft_mulOperator (m : SurfaceLoop g) (U V : FreeLusztigRep G ℂ q)
    (t : (U.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] (moduliRep D g).V) :
    (conjLeft (ofFree V) (mulOperator (loopLeg D m (ofFree U)))).hom.1
        (TensorProduct.assoc ℂ _ _ _ t) =
      TensorProduct.assoc ℂ _ _ _ (matrixAction (leftMul D g) (U.obj.V ⊗[ℂ] V.obj.V)
        (rMatrixInv D U V ⊗ₜ[ℂ] 1 * leftFactor V.obj.V (loopMatrix D g m U) *
          rMatrix D U V ⊗ₜ[ℂ] 1) t) := by
  let M := (moduliRep D g).V
  let c := (TensorProduct.comm ℂ U.obj.V V.obj.V).toLinearMap.rTensor M
  let b : (U.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] M →ₗ[ℂ] (V.obj.V ⊗[ℂ] U.obj.V) ⊗[ℂ] M :=
    ((β_ (ofFree U) (ofFree V)).hom ▷ moduliObject D g).hom.1
  let b' : (V.obj.V ⊗[ℂ] U.obj.V) ⊗[ℂ] M →ₗ[ℂ] (U.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] M :=
    ((β_ (ofFree U) (ofFree V)).inv ▷ moduliObject D g).hom.1
  let B : U.obj.V ⊗[ℂ] M →ₗ[ℂ] U.obj.V ⊗[ℂ] M := (mulOperator (loopLeg D m (ofFree U))).hom.1
  have h0 : ∀ t, b' (b t) = t := fun t => congrArg (fun f => f.hom.1 t)
    (hom_inv_whiskerRight (β_ (ofFree U) (ofFree V)) (moduliObject D g))
  have h1 : ∀ t, b t = c ((rMatrix D U V).rTensor M t) := fun t =>
    (congrArg (fun f => f.rTensor M t) (hβ U V)).trans (LinearMap.rTensor_comp_apply _ _ _ _)
  have h2 : ∀ t, b' (c t) = (rMatrixInv D U V).rTensor M t := fun t => by
    have e : (rMatrix D U V).rTensor M ((rMatrixInv D U V).rTensor M t) = t := by
      rw [← LinearMap.rTensor_comp_apply, ← Module.End.mul_eq_comp, rMatrix_mul_rMatrixInv]
      exact LinearMap.rTensor_id_apply _ _ t
    rw [← h0 ((rMatrixInv D U V).rTensor M t), h1, e]
  have h3 := assoc_comm_matrixAction_leftFactor (V := V.obj.V) (leftMul D g) (loopMatrix D g m U)
    ((rMatrix D U V).rTensor M t)
  have h4 : (conjLeft (ofFree V) (mulOperator (loopLeg D m (ofFree U)))).hom.1
      (TensorProduct.assoc ℂ U.obj.V V.obj.V M t) = TensorProduct.assoc ℂ U.obj.V V.obj.V M
        (b' ((TensorProduct.assoc ℂ V.obj.V U.obj.V M).symm (B.lTensor V.obj.V
          (TensorProduct.assoc ℂ V.obj.V U.obj.V M (b
            ((TensorProduct.assoc ℂ U.obj.V V.obj.V M).symm
              (TensorProduct.assoc ℂ U.obj.V V.obj.V M t))))))) :=
    rfl
  have h5 : B = matrixAction (leftMul D g) U.obj.V (loopMatrix D g m U) :=
    mulOperator_loopLeg D m U
  refine h4.trans (congrArg (TensorProduct.assoc ℂ U.obj.V V.obj.V M) ?_)
  rw [LinearEquiv.symm_apply_apply, h1, h5, ← h3, LinearEquiv.symm_apply_apply, h2, map_mul,
    map_mul, Module.End.mul_apply, Module.End.mul_apply, matrixAction_const, matrixAction_const]

/-- The matrices of a loop of an earlier handle and of one of a later handle exchange by the
braiding. -/
theorem mulOperator_exchange {l m : SurfaceLoop g} (hl : l ∈ ModuliGenerators.positiveLoops g)
    (hm : m ∈ ModuliGenerators.positiveLoops g) (h : l.handle < m.handle)
    (U V : FreeLusztigRep G ℂ q) :
    ofFree U ◁ mulOperator (loopLeg D l (ofFree V)) ≫
        conjLeft (ofFree V) (mulOperator (loopLeg D m (ofFree U))) =
      conjLeft (ofFree V) (mulOperator (loopLeg D m (ofFree U))) ≫
        ofFree U ◁ mulOperator (loopLeg D l (ofFree V)) := by
  refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext (LinearMap.ext fun t => ?_))
  obtain ⟨t, rfl⟩ := (TensorProduct.assoc ℂ U.obj.V V.obj.V (moduliRep D g).V).surjective t
  have hc := (handles_commute D U V hl hm h).1
  let M := (moduliRep D g).V
  let Θ := matrixAction (leftMul D g) (U.obj.V ⊗[ℂ] V.obj.V)
  let A : V.obj.V ⊗[ℂ] M →ₗ[ℂ] V.obj.V ⊗[ℂ] M := (mulOperator (loopLeg D l (ofFree V))).hom.1
  let P : U.obj.V ⊗[ℂ] (V.obj.V ⊗[ℂ] M) →ₗ[ℂ] U.obj.V ⊗[ℂ] (V.obj.V ⊗[ℂ] M) :=
    (conjLeft (ofFree V) (mulOperator (loopLeg D m (ofFree U)))).hom.1
  have hA : ∀ t, A.lTensor U.obj.V (TensorProduct.assoc ℂ _ _ _ t) =
      TensorProduct.assoc ℂ _ _ _ (Θ (rightFactor U.obj.V (loopMatrix D g l V)) t) := fun t => by
    rw [show A = _ from mulOperator_loopLeg D l V]
    exact (assoc_matrixAction_rightFactor _ _ t).symm
  have hP : ∀ t, P (TensorProduct.assoc ℂ _ _ _ t) = _ := conjLeft_mulOperator D hβ m U V
  change P (A.lTensor U.obj.V (TensorProduct.assoc ℂ _ _ _ t)) =
    A.lTensor U.obj.V (P (TensorProduct.assoc ℂ _ _ _ t))
  rw [hA, hP, hP, hA]
  refine congrArg _ ?_
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
  have e := congrArg (fun s => (rUnit D U V)⁻¹.val * s * (rUnit D U V).val) hc.eq
  simp only [pushed, mul_assoc, Units.inv_mul, _root_.mul_one, Units.inv_mul_cancel_left] at e
  refine congrArg (fun s => Θ s t) ?_
  simp only [mul_assoc]
  exact e

end Exchange

end FurtherNotions.ModuliAlgebra
