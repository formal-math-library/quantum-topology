import Canon.Lemmas.DefectTQFT.AGS.ModuliConjugation
import Canon.Lemmas.FurtherTheory.AGS.JointlyFaithful

/-!
# The flat part of a graph algebra has trivial holonomy

When an algebra acts jointly faithfully and the matrices of a monodromy `N` by the double braiding,
the projection `χ⁰` of `N` makes it trivial: `χ⁰ N^V = χ⁰ e^V` for every object `V`.

## Main definitions

* `FurtherTheory.AGS.scalarFamily x`: the scalar matrices `x e^V`.

## Main results

* `FurtherTheory.AGS.characterProjection_scalarFamily_mul`: the projections of `x N` are those of
  `N`, multiplied by `x`.
* `FurtherTheory.AGS.scalarFamily_mul`: the relation `χ⁰ N = χ⁰`.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory BraidedCategory TensorCat MonObj
open _root_.AGS

namespace FurtherTheory.AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The scalar matrices `x e^V` with an invariant element `x` on the diagonal. -/
def scalarFamily [RightRigidCategory C] {A : C} (x : 𝟙_ C ⟶ A) : Monodromy A :=
  fun V => ε_ V (Vᘁ : C) ≫ x

section Scalar

variable {A : C} [MonObj A]

/-- The product of invariant elements is linear in the second factor. -/
theorem isLinearMap_invariantMul (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (x : 𝟙_ C ⟶ A) :
    IsLinearMap k (invariantMul x) where
  map_add y z := by
    simp only [invariantMul, MonoidalPreadditive.tensor_add, Preadditive.add_comp,
      Preadditive.comp_add]
  map_smul c y := by
    simp only [invariantMul, MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul]

variable [RightRigidCategory C]

/-- A scalar matrix multiplies every entry. -/
theorem scalarFamily_mul_apply (x : 𝟙_ C ⟶ A) (N : Monodromy A) (V : C) :
    (scalarFamily x * N) V =
      (λ_ ((Vᘁ : C) ⊗ V)).inv ≫ (x ⊗ₘ (show (Vᘁ : C) ⊗ V ⟶ A from N V)) ≫ μ[A] := by
  let _ := matrixComonoid V
  show ComonObj.comul ≫ (ComonObj.counit ≫ x) ▷ _ ≫
    _ ◁ (show (Vᘁ : C) ⊗ V ⟶ A from N V) ≫ μ[A] = _
  rw [comp_whiskerRight, Category.assoc, ComonObj.counit_comul_assoc,
    MonoidalCategory.tensorHom_def, Category.assoc]

/-- Scalar matrices multiply as their entries. -/
theorem scalarFamily_invariantMul (x y : 𝟙_ C ⟶ A) :
    scalarFamily (invariantMul x y) = scalarFamily x * scalarFamily y := by
  funext V
  rw [scalarFamily_mul_apply]
  show ε_ V (Vᘁ : C) ≫ (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ μ[A] =
    (λ_ ((Vᘁ : C) ⊗ V)).inv ≫ (x ⊗ₘ (ε_ V (Vᘁ : C) ≫ y)) ≫ μ[A]
  rw [leftUnitor_inv_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp]

variable [BraidedCategory C]

/-- The q-trace takes an invariant factor out. -/
theorem quantumTrace_scalarFamily_mul (θ : 𝟭 C ≅ 𝟭 C) (x : 𝟙_ C ⟶ A) (N : Monodromy A) (V : C) :
    quantumTrace θ (scalarFamily x * N) V = invariantMul x (quantumTrace θ N V) := by
  rw [quantumTrace, quantumTrace, scalarFamily_mul_apply, invariantMul,
    leftUnitor_inv_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp]

/-- The projections take an invariant factor out. -/
theorem characterProjection_scalarFamily_mul (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [Finite (TensorCat.SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)
    (x : 𝟙_ C ⟶ A) (N : Monodromy A) (a : TensorCat.SimpleClass C) :
    DefectTQFT.characterProjection k θ (scalarFamily x * N) a =
      invariantMul x (DefectTQFT.characterProjection k θ N a) := by
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  have hx := isLinearMap_invariantMul k x
  have hs : ∀ f : TensorCat.SimpleClass C → (𝟙_ C ⟶ A),
      invariantMul x (∑ b, f b) = ∑ b, invariantMul x (f b) :=
    fun f => map_sum (IsLinearMap.mk' _ hx) f _
  simp only [DefectTQFT.characterProjection, quantumTrace_scalarFamily_mul,
    finsum_eq_sum_of_fintype, hx.map_smul, hs]

end Scalar

/-- The operator of a scalar matrix is that of its entry. -/
theorem matrixOperator_evaluation {A W : C} (act : A ⊗ W ⟶ W) (x : 𝟙_ C ⟶ A) (V : C)
    [HasRightDual V] :
    matrixOperator act (ε_ V (Vᘁ : C) ≫ x) = V ◁ invariantOperator act x := by
  refine matrixOperator_eq _ _ ?_
  rw [dualEval_eq, comp_whiskerRight_assoc]
  simp only [invariantOperator, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  monoidal

variable {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [Fintype (TensorCat.SimpleClass C)]

/-- **On the flat part the holonomy is trivial**: `χ⁰ N^V = χ⁰ e^V`. -/
theorem scalarFamily_mul {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) {ι : Type*} {A : C} [MonObj A]
    {W : ι → C} {act : ∀ i, A ⊗ W i ⟶ W i}
    (hmul : ∀ i, μ[A] ▷ W i ≫ act i = (α_ A A (W i)).hom ≫ A ◁ act i ≫ act i)
    (hact : IsJointlyFaithful act) (N : Monodromy A)
    (hN : ∀ i (V : C), matrixOperator (act i) (N V) = (β_ V (W i)).hom ≫ (β_ (W i) V).hom) :
    scalarFamily (traceProjection k θ N) * N = scalarFamily (traceProjection k θ N) := by
  funext V
  refine (hact _).1 (funext fun i => ?_)
  obtain ⟨-, -, -, -, n, p, q, hpq⟩ := exists_loopProjection h (W i)
  have hP := DefectTQFT.invariantOperator_traceProjection (k := k) (θ := θ) N (hN i)
  suffices e : matrixOperator (act i) ((scalarFamily (traceProjection k θ N) * N) V) =
      matrixOperator (act i) (ε_ V (Vᘁ : C) ≫ traceProjection k θ N) by
    have e' : ∀ x : (Vᘁ : C) ⊗ V ⟶ A, x ▷ W i ≫ act i =
        (α_ (Vᘁ : C) V (W i)).hom ≫ dualEval V (matrixOperator (act i) x) := fun x => by
      rw [dualEval_matrixOperator, Iso.hom_inv_id_assoc]
    exact (e' _).trans ((congrArg (fun f => _ ≫ dualEval V f) e).trans (e' _).symm)
  rw [matrixOperator_monodromy_mul (act i) (hmul i), hN]
  show ((β_ V (W i)).hom ≫ (β_ (W i) V).hom) ≫
    matrixOperator (act i) (ε_ V (Vᘁ : C) ≫ traceProjection k θ N) = _
  rw [matrixOperator_evaluation, hP, hpq, whiskerLeft_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← braiding_naturality_left_assoc,
    ← braiding_naturality_right_assoc]
  simp

end FurtherTheory.AGS
