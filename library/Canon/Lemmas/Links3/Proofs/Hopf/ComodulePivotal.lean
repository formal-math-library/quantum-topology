import Canon.Lemmas.SharedLemmasB.Proofs.PivotalLoops
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.TensorCat.PivotalOfDuals
import Mathlib.LinearAlgebra.Trace

/-!
# Pivotal structures on comodules

Let `A` be a Hopf algebra over a field. The double dual of a finite-dimensional comodule is the same
space, with the square of the antipode applied to the coefficients. Invertible operators on the
comodules that intertwine each comodule with its double dual, and are compatible with morphisms and
tensor products, give a pivotal structure. The right trace of an endomorphism `f` of a comodule `X`
is then the trace of `K f`, where `K` is the operator of `X`.

## Main definitions

* `Published3.Links.ComodulePivotal.Pivot`: the families of operators.
* `Published3.Links.ComodulePivotal.pivotal`: the pivotal structure.

## Main results

* `Published3.Links.ComodulePivotal.rightTrace_pivotal`: the right trace.
* `Published3.Links.ComodulePivotal.exists_pivotalCategory`: the same for left duals.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory FDComod

namespace Published3.Links.ComodulePivotal

universe u v

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [HopfAlgebra k A]

variable (k A) in
/-- Invertible operators on the finite-dimensional comodules of a Hopf algebra that intertwine each
comodule with its double dual and are compatible with morphisms and tensor products. -/
structure Pivot where
  /-- The operator on a comodule. -/
  op (X : FDComod k A) : X →ₗ[k] X
  /-- The operators are invertible. -/
  bijective (X : FDComod k A) : Function.Bijective (op X)
  /-- The operators commute with the morphisms. -/
  natural {X Y : FDComod k A} (f : X ⟶ Y) :
    op Y ∘ₗ Hom.toLinearMap f = Hom.toLinearMap f ∘ₗ op X
  /-- The operator of a tensor product is the tensor product of the operators. -/
  tensor (X Y : FDComod k A) : op (X ⊗ Y) = TensorProduct.map (op X) (op Y)
  /-- The coaction, followed by the square of the antipode, is carried to the coaction. -/
  antipode (X : FDComod k A) (x : X) :
    (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k).lTensor X (X.coact (op X x)) =
      (op X).rTensor A (X.coact x)

variable (K : Pivot k A)

section Matrix

variable {d : ℕ} {C : Fin d → Fin d → A}

/-- The coaction of a matrix to whose entries a linear map has been applied. -/
theorem matrixCoact_map (σ : A →ₗ[k] A) (v : Fin d → k) :
    matrixCoact (k := k) (fun i j => σ (C i j)) v = σ.lTensor (Fin d → k) (matrixCoact C v) := by
  have h : matrixCoact (k := k) (fun i j => σ (C i j)) =
      σ.lTensor (Fin d → k) ∘ₗ matrixCoact C := by
    refine (Pi.basisFun k (Fin d)).ext fun j => ?_
    rw [Pi.basisFun_apply, matrixCoact_single, LinearMap.comp_apply, matrixCoact_single,
      map_sum]
    rfl
  rw [h, LinearMap.comp_apply]

/-- The operator on the comodule of a matrix. -/
noncomputable def pivotEquiv (hC : IsComatrix (k := k) C) : (Fin d → k) ≃ₗ[k] (Fin d → k) :=
  LinearEquiv.ofBijective (K.op (ofMatrix C hC)) (K.bijective _)

/-- The operator on the comodule of a matrix carries the coaction of the double dual to the
coaction. -/
theorem matrixCoact_pivotEquiv (hC : IsComatrix (k := k) C) (v : Fin d → k) :
    matrixCoact (k := k) (fun i j => HopfAlgebra.antipode k (HopfAlgebra.antipode k (C i j)))
      (pivotEquiv K hC v) = (pivotEquiv K hC).toLinearMap.rTensor A (matrixCoact C v) :=
  (matrixCoact_map (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k) _).trans
    (K.antipode (ofMatrix C hC) v)

/-- The operator on the comodule of a matrix is an isomorphism to the comodule of the matrix with
the square of the antipode applied to its entries. -/
noncomputable def pivotIso (hC : IsComatrix (k := k) C)
    (hC' : IsComatrix (k := k) fun i j => HopfAlgebra.antipode k (HopfAlgebra.antipode k (C i j))) :
    ofMatrix C hC ≅ ofMatrix _ hC' :=
  isoOfLinearEquiv (M := ofMatrix C hC) (N := ofMatrix _ hC') (pivotEquiv K hC)
    (LinearMap.ext (matrixCoact_pivotEquiv K hC))

omit [HopfAlgebra k A] [Semiring A] in
/-- The standard form is symmetric. -/
theorem evLin_comm (v w : Fin d → k) : evLin k d (v ⊗ₜ[k] w) = evLin k d (w ⊗ₜ[k] v) := by
  have h : evLin k d = evLin k d ∘ₗ (TensorProduct.comm k (Fin d → k) (Fin d → k)).toLinearMap := by
    apply ext_single_tmul_single
    intro i j
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      evLin_single_tmul_single, evLin_single_tmul_single]
    exact if_congr eq_comm rfl rfl
  exact LinearMap.congr_fun h (v ⊗ₜ[k] w)

end Matrix

/-- A right dual `Y` of a comodule `X` is a left dual of `X` as well: its evaluation on `x ⊗ y` is
the evaluation of the right dual on `y ⊗ K x`. -/
theorem exists_exactPairing {X Y : FDComod k A} (p : ExactPairing X Y) :
    ∃ p' : ExactPairing Y X, ∀ (x : X) (y : Y), Hom.toLinearMap p'.evaluation' (x ⊗ₜ[k] y) =
      Hom.toLinearMap p.evaluation' (y ⊗ₜ[k] K.op X x) := by
  let b := Module.finBasis k X
  have hC := isComatrix_coeff X b
  have hC' := hC.transpose_antipode
  have hC'' : IsComatrix (k := k) fun i j =>
    HopfAlgebra.antipode k (HopfAlgebra.antipode k (coeff X b i j)) := hC'.transpose_antipode
  let u : X ≅ ofMatrix (coeff X b) hC := isoOfMatrix X b
  let pM : ExactPairing (ofMatrix (coeff X b) hC) (ofMatrix _ hC') :=
    exactPairingOfMatrix _ _ hC hC' hC.sum_mul_antipode hC.sum_antipode_mul
  let pX : ExactPairing X (ofMatrix _ hC') := exactPairingCongrLeft u
  let e : Y ≅ ofMatrix _ hC' := rightDualIso p pX
  let pM' : ExactPairing (ofMatrix _ hC') (ofMatrix _ hC'') :=
    exactPairingOfMatrix _ _ hC' hC'' hC'.sum_mul_antipode hC'.sum_antipode_mul
  refine ⟨exactPairingCongr e (u ≪≫ pivotIso K hC hC''), fun x y => ?_⟩
  have h1 : Hom.toLinearMap (exactPairingCongr e (u ≪≫ pivotIso K hC hC'')).evaluation'
      (x ⊗ₜ[k] y) =
        evLin k _ (pivotEquiv K hC (Hom.toLinearMap u.hom x) ⊗ₜ[k] Hom.toLinearMap e.hom y) := rfl
  have h2 : e.hom ▷ X ≫ pX.evaluation' = p.evaluation' :=
    PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation p pX
  have h3 : Hom.toLinearMap p.evaluation' (y ⊗ₜ[k] K.op X x) =
      evLin k _ (Hom.toLinearMap e.hom y ⊗ₜ[k] Hom.toLinearMap u.hom (K.op X x)) := by
    rw [← h2]
    rfl
  have h4 : Hom.toLinearMap u.hom (K.op X x) = pivotEquiv K hC (Hom.toLinearMap u.hom x) :=
    (LinearMap.congr_fun (K.natural u.hom) x).symm
  rw [h1, h3, h4, evLin_comm]

omit k A [Field k] [Semiring A] [HopfAlgebra k A] in
/-- The evaluation of a tensor product of dual pairs, with all associators. -/
theorem tensor_evaluation_eq {D : Type*} [Category* D] [MonoidalCategory D] (X₁ X₂ Y₁ Y₂ : D)
    [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫ Y₂ ◁ (α_ Y₁ X₁ X₂).inv ≫
      Y₂ ◁ (ε_ X₁ Y₁ ▷ X₂) ≫ Y₂ ◁ (λ_ X₂).hom ≫ ε_ X₂ Y₂ := by
  rw [ExactPairing.tensor_evaluation]
  monoidal

/-- The evaluation of a tensor product of dual pairs on vectors. -/
theorem tensor_evaluation_tmul {X₁ X₂ Y₁ Y₂ : FDComod k A} [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] (y₂ : Y₂) (y₁ : Y₁) (x₁ : X₁) (x₂ : X₂) :
    Hom.toLinearMap (ε_ (X₁ ⊗ X₂ : FDComod k A) (Y₂ ⊗ Y₁ : FDComod k A))
      ((y₂ ⊗ₜ[k] y₁) ⊗ₜ[k] (x₁ ⊗ₜ[k] x₂)) =
      Hom.toLinearMap (ε_ X₂ Y₂)
        (y₂ ⊗ₜ[k] ((Hom.toLinearMap (ε_ X₁ Y₁) (y₁ ⊗ₜ[k] x₁) : k) • x₂)) := by
  rw [tensor_evaluation_eq]
  rfl

section Trace

variable (X Y : FDComod k A) [ExactPairing X Y]

/-- The evaluation of a dual pair as a map to the linear forms. -/
noncomputable def evaluationForm : Y →ₗ[k] X →ₗ[k] k :=
  TensorProduct.curry (Hom.toLinearMap (ε_ X Y) : Y ⊗[k] X →ₗ[k] k)

/-- The operator `v ↦ ε (y ⊗ v) x` of a tensor `x ⊗ y` in a dual pair. -/
noncomputable def rankOne : X ⊗[k] Y →ₗ[k] X →ₗ[k] X :=
  dualTensorHom k X X ∘ₗ (evaluationForm X Y).rTensor X ∘ₗ (TensorProduct.comm k X Y).toLinearMap

theorem rankOne_tmul_apply (x v : X) (y : Y) :
    rankOne X Y (x ⊗ₜ[k] y) v = evaluationForm X Y y v • x :=
  rfl

/-- The operator of the coevaluation is the identity. -/
theorem rankOne_coevaluation :
    rankOne X Y (Hom.toLinearMap (η_ X Y) (1 : k)) = LinearMap.id := by
  ext v
  have h1 (t : X ⊗[k] Y) : TensorProduct.rid k X ((Hom.toLinearMap (ε_ X Y)).lTensor X
      (TensorProduct.assoc k X Y X (t ⊗ₜ[k] v))) = rankOne X Y t v := by
    induction t using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero, map_zero]; rfl
    | tmul x y => exact TensorProduct.rid_tmul _ _
    | add s t hs ht =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, hs, ht]; rfl
  have h := LinearMap.congr_fun (congrArg Hom.toLinearMap
    (ExactPairing.evaluation_coevaluation X Y)) ((1 : k) ⊗ₜ[k] v)
  have h2 := congrArg (TensorProduct.rid k X) h
  refine (h1 _).symm.trans (h2.trans ?_)
  exact ((TensorProduct.rid k X).apply_symm_apply _).trans (one_smul k v)

/-- The trace of an operator after the operator of a tensor. -/
theorem trace_comp_rankOne (B : X →ₗ[k] X) (x : X) (y : Y) :
    LinearMap.trace k X (B ∘ₗ rankOne X Y (x ⊗ₜ[k] y)) = evaluationForm X Y y (B x) := by
  have h : B ∘ₗ rankOne X Y (x ⊗ₜ[k] y) = dualTensorHom k X X (evaluationForm X Y y ⊗ₜ[k] B x) := by
    ext v
    simp [rankOne_tmul_apply]
  rw [h, LinearMap.trace_eq_contract_apply, contractLeft_apply]

end Trace

section Pivotal

variable [RightRigidCategory (FDComod k A)]

/-- The right dual of a comodule as a left dual. -/
@[instance_reducible]
noncomputable def leftPairing (X : FDComod k A) : ExactPairing (Xᘁ : FDComod k A) X :=
  (exists_exactPairing K (HasRightDual.exact (X := X))).choose

theorem leftPairing_evaluation (X : FDComod k A) (x : X) (y : (Xᘁ : FDComod k A)) :
    Hom.toLinearMap (leftPairing K X).evaluation' (x ⊗ₜ[k] y) =
      Hom.toLinearMap (ε_ X (Xᘁ : FDComod k A)) (y ⊗ₜ[k] K.op X x) :=
  (exists_exactPairing K (HasRightDual.exact (X := X))).choose_spec x y

/-- The left and the right dual of a morphism agree. -/
theorem leftPairing_natural {X Y : FDComod k A} (f : X ⟶ Y) :
    f ▷ (Yᘁ : FDComod k A) ≫ (leftPairing K Y).evaluation' =
      X ◁ fᘁ ≫ (leftPairing K X).evaluation' := by
  apply hom_ext
  apply TensorProduct.ext'
  intro x y
  refine (leftPairing_evaluation K Y (Hom.toLinearMap f x) y).trans ?_
  refine Eq.trans ?_ (leftPairing_evaluation K X x (Hom.toLinearMap (rightAdjointMate f) y)).symm
  have h := LinearMap.congr_fun (congrArg Hom.toLinearMap (rightAdjointMate_comp_evaluation f))
    (y ⊗ₜ[k] K.op X x)
  refine Eq.trans ?_ h.symm
  exact congrArg (fun z => Hom.toLinearMap (ε_ Y (Yᘁ : FDComod k A)) (y ⊗ₜ[k] z))
    (LinearMap.congr_fun (K.natural f) x)

/-- The left dual of a tensor product is the tensor product of the left duals. -/
theorem leftPairing_tensor (X Y : FDComod k A) :
    (X ⊗ Y : FDComod k A) ◁ (rightDualTensorIso X Y).inv ≫
        (leftPairing K (X ⊗ Y : FDComod k A)).evaluation' =
      (@ExactPairing.tensor (FDComod k A) _ _ (Yᘁ : FDComod k A) (Xᘁ : FDComod k A) Y X
        (leftPairing K Y) (leftPairing K X)).evaluation' := by
  apply hom_ext
  apply TensorProduct.ext_fourfold'
  intro x y ψ φ
  have h1 := leftPairing_evaluation K (X ⊗ Y : FDComod k A) (x ⊗ₜ[k] y)
    (Hom.toLinearMap (rightDualTensorIso X Y).inv (ψ ⊗ₜ[k] φ))
  refine h1.trans ?_
  rw [K.tensor]
  have h2 : (rightDualTensorIso X Y).inv ▷ (X ⊗ Y : FDComod k A) ≫
      ε_ (X ⊗ Y : FDComod k A) ((X ⊗ Y : FDComod k A)ᘁ : FDComod k A) =
      ε_ (X ⊗ Y : FDComod k A) ((Yᘁ : FDComod k A) ⊗ (Xᘁ : FDComod k A) : FDComod k A) :=
    PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation ExactPairing.tensor
      HasRightDual.exact
  have h3 := LinearMap.congr_fun (congrArg Hom.toLinearMap h2)
    ((ψ ⊗ₜ[k] φ) ⊗ₜ[k] (K.op X x ⊗ₜ[k] K.op Y y))
  refine h3.trans ?_
  rw [tensor_evaluation_tmul]
  have h4 := @tensor_evaluation_tmul k A _ _ _ (Yᘁ : FDComod k A) (Xᘁ : FDComod k A) Y X
    (leftPairing K Y) (leftPairing K X) x y ψ φ
  refine Eq.trans ?_ h4.symm
  rw [TensorProduct.tmul_smul, map_smul, TensorProduct.tmul_smul, map_smul]
  have h5 := leftPairing_evaluation K X x φ
  have h6 := leftPairing_evaluation K Y y ψ
  exact (congrArg₂ (· * ·) h5.symm h6.symm).trans (mul_comm _ _)

/-- The pivotal structure on the finite-dimensional comodules given by the operators. -/
@[instance_reducible]
noncomputable def pivotal : PivotalCategoryB (FDComod k A) :=
  PivotalCategoryB.ofLeftDualPairings (leftPairing K) (leftPairing_natural K)
    (leftPairing_tensor K)

/-- The right trace of an endomorphism `f` is the trace of `K f`. -/
theorem rightTrace_pivotal {X : FDComod k A} (f : X ⟶ X) :
    letI := pivotal K
    PivotalCategoryB.rightTrace f =
      LinearMap.trace k X (K.op X ∘ₗ Hom.toLinearMap f) • 𝟙 (𝟙_ (FDComod k A)) := by
  refine (PivotalCategoryB.rightTrace_ofLeftDualPairings (leftPairing K) (leftPairing_natural K)
    (leftPairing_tensor K) f).trans ?_
  apply hom_ext
  apply LinearMap.ext_ring
  have h (t : X ⊗[k] (Xᘁ : FDComod k A)) :
      Hom.toLinearMap (f ▷ (Xᘁ : FDComod k A) ≫ (leftPairing K X).evaluation') t =
        LinearMap.trace k X ((K.op X ∘ₗ Hom.toLinearMap f) ∘ₗ rankOne X (Xᘁ : FDComod k A) t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      exact (leftPairing_evaluation K X (Hom.toLinearMap f x) y).trans
        (trace_comp_rankOne X (Xᘁ : FDComod k A) (K.op X ∘ₗ Hom.toLinearMap f) x y).symm
    | add s t hs ht => rw [map_add, hs, ht, map_add, LinearMap.comp_add, map_add]
  refine (h (Hom.toLinearMap (η_ X (Xᘁ : FDComod k A)) (1 : k))).trans ?_
  rw [rankOne_coevaluation, LinearMap.comp_id]
  exact (mul_one _).symm

end Pivotal

/-- The finite-dimensional comodules have right duals. -/
theorem nonempty_rightRigidCategory : Nonempty (RightRigidCategory (FDComod k A)) :=
  ⟨{ rightDual := fun X => (nonempty_hasRightDual X).some }⟩

include K in
/-- If there are such operators, the finite-dimensional comodules have left duals as well. -/
theorem nonempty_leftRigidCategory : Nonempty (LeftRigidCategory (FDComod k A)) := by
  obtain ⟨_⟩ := nonempty_rightRigidCategory (k := k) (A := A)
  exact ⟨{ leftDual := fun X => { leftDual := (Xᘁ : FDComod k A), exact := leftPairing K X } }⟩

/-- For all left duals of the comodules there is a pivotal structure for which the right trace of
an endomorphism `f` is the trace of `K f`. -/
theorem exists_pivotalCategory [LeftRigidCategory (FDComod k A)] :
    ∃ _ : PivotalCategory (FDComod k A), ∀ (X : FDComod k A) (f : X ⟶ X),
      PivotalCategory.rightTrace f =
        LinearMap.trace k X (K.op X ∘ₗ Hom.toLinearMap f) • 𝟙 (𝟙_ (FDComod k A)) := by
  obtain ⟨_⟩ := nonempty_rightRigidCategory (k := k) (A := A)
  let _ := pivotal K
  exact ⟨_, fun X f => (SharedLemmasB.PivotalLoops.rightTrace_eq f).trans (rightTrace_pivotal K f)⟩

end Published3.Links.ComodulePivotal
