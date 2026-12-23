import Canon.Lemmas.AGS.BoundaryCorner
import Canon.Lemmas.FurtherTheory.AGS.GraphStar
import Canon.Lemmas.FurtherTheory.AGS.LoopUnit
import Canon.Lemmas.TensorCat.ModularUnitary
import Canon.Lemmas.TensorCat.Unitary.NaturalUnitary
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The `*` of the graph algebra from a unitary action

Let the graph algebra over a unitary category act without kernel in such a way that the loops have
unitary operators.  Then the adjoint of the operator of a matrix is the operator of a matrix, and so
the matrices with entries in the graph algebra have a `*`.

## Main definitions

* `FurtherTheory.AGS.operator act x`: the operator of a matrix `x`.
* `FurtherTheory.AGS.IsUnitaryAction`: an action without kernel in which the loops are unitary.

## Main results

* `FurtherTheory.AGS.dagger_root`: the roots of the twist are unitary.
* `FurtherTheory.AGS.IsUnitaryAction.exists_isGraphStar`: the `*` of such an action.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BraidedCategory TensorCat DaggerCategory MonObj
open _root_.AGS

namespace FurtherTheory.AGS

section Operator

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A W X Y Z : C}

/-- The operator on `X ⊗ W` of a matrix with entries in an object that acts on `W`. -/
def operator (act : A ⊗ W ⟶ W) (x : X ⟶ Y ⊗ A) : X ⊗ W ⟶ Y ⊗ W :=
  x ▷ W ≫ (α_ Y A W).hom ≫ Y ◁ act

variable {act : A ⊗ W ⟶ W}

/-- The operator of a matrix after a morphism. -/
theorem operator_comp (f : X ⟶ Y) (x : Y ⟶ Z ⊗ A) :
    operator act (f ≫ x) = f ▷ W ≫ operator act x := by
  simp [operator]

/-- The operator of a matrix before a morphism. -/
theorem operator_comp_whiskerRight (x : X ⟶ Y ⊗ A) (f : Y ⟶ Z) :
    operator act (x ≫ f ▷ A) = operator act x ≫ f ▷ W := by
  simp only [operator, comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
    whisker_exchange]

/-- The operator of the tensor product of a matrix with an object. -/
theorem operator_whiskerLeft (V : C) (x : X ⟶ Y ⊗ A) :
    operator act (V ◁ x ≫ (α_ V Y A).inv) =
      (α_ V X W).hom ≫ V ◁ operator act x ≫ (α_ V Y W).inv := by
  simp only [operator]
  monoidal

/-- The operator of the matrix of a loop. -/
theorem operator_loop {V : C} [HasRightDual V] (M : (Vᘁ : C) ⊗ V ⟶ A) :
    operator act (tensorLeftHomEquiv V V (Vᘁ : C) A M) = matrixOperator act M := by
  simp only [operator, matrixOperator, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  monoidal

/-- Matrices with the same operator are equal when the action has no kernel. -/
theorem operator_injective [HasRightDual Y]
    (hact : ∀ Z : C, Function.Injective fun x : Z ⟶ A => x ▷ W ≫ act) :
    Function.Injective fun x : X ⟶ Y ⊗ A => operator act x := fun x y hxy => by
  refine (tensorLeftHomEquiv X Y (Yᘁ : C) A).symm.injective (hact _ ?_)
  have key : ∀ z : X ⟶ Y ⊗ A, (tensorLeftHomEquiv X Y (Yᘁ : C) A).symm z ▷ W ≫ act =
      (α_ _ _ _).hom ≫ (Yᘁ : C) ◁ operator act z ≫ (α_ _ _ _).inv ≫ ε_ Y (Yᘁ : C) ▷ W ≫
        (λ_ W).hom := fun z => by
    show ((Yᘁ : C) ◁ z ≫ (α_ _ _ _).inv ≫ ε_ _ _ ▷ _ ≫ (λ_ _).hom) ▷ W ≫ act = _
    simp only [operator]
    calc _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ z ▷ W ⊗≫ (ε_ Y (Yᘁ : C) ▷ (A ⊗ W) ≫ 𝟙_ C ◁ act) ⊗≫ 𝟙 W := by
          monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  show _ ▷ W ≫ act = _ ▷ W ≫ act
  rw [key, key]
  exact congrArg (fun m => (α_ _ _ _).hom ≫ (Yᘁ : C) ◁ m ≫ _) hxy

variable [MonObj A]

/-- The operator of a constant matrix. -/
theorem operator_constMatrix (hone : η[A] ▷ W ≫ act = (λ_ W).hom) (f : X ⟶ Y) :
    operator act (constMatrix A f) = f ▷ W := by
  have h := congrArg (Y ◁ ·) hone
  simp only [MonoidalCategory.whiskerLeft_comp] at h
  simp [operator, constMatrix, h]

/-- The operator of a product is the composite. -/
theorem operator_matrixMul (hmul : μ[A] ▷ W ≫ act = (α_ A A W).hom ≫ A ◁ act ≫ act)
    (x : X ⟶ Y ⊗ A) (y : Y ⟶ Z ⊗ A) :
    operator act (matrixMul x y) = operator act x ≫ operator act y := by
  simp only [operator, matrixMul]
  calc _ = x ▷ W ≫ y ▷ A ▷ W ⊗≫ Z ◁ (μ[A] ▷ W ≫ act) := by monoidal
    _ = x ▷ W ⊗≫ (y ▷ (A ⊗ W) ≫ (Z ⊗ A) ◁ act) ⊗≫ Z ◁ act := by rw [hmul]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

omit [MonObj A] in
/-- The operator of a matrix is linear in the matrix. -/
theorem isLinearMap_operator (k : Type*) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] :
    IsLinearMap k fun x : X ⟶ Y ⊗ A => operator act x where
  map_add x y := by simp [operator, MonoidalPreadditive.add_whiskerRight]
  map_smul c x := by simp [operator, MonoidalLinear.smul_whiskerRight]

end Operator

section Unitary

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
  [IsUnitaryBraidedFusion C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [HasFiniteBiproducts C]
  [Fintype (TensorCat.SimpleClass C)] [∀ X : C, (tensorLeft X).IsLeftAdjoint] {κ : 𝟭 C ≅ 𝟭 C}

omit [IsUnitaryBraidedFusion C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [HasFiniteBiproducts C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- A root of the inverse twist of a unitary modular category is unitary. -/
theorem dagger_root (h : IsModular ℂ (κ ≪≫ κ).symm) (V : C) :
    dagger (κ.hom.app V) = κ.inv.app V := by
  classical
  refine dagger_app_eq_inv κ (fun S hS => ?_) V
  obtain ⟨a, ⟨i⟩⟩ := SimpleClass.exists_nonempty_iso_out S hS
  have hb := IsLocallyFinite.bijective_algebraMap_end ℂ a.out
  obtain ⟨n, hn, ht⟩ := h.exists_twistScalar_pow_eq_one ℂ a
  have hc := twistScalar_smul_id ℂ κ hb
  have hθ := twistScalar_smul_id ℂ (κ ≪≫ κ).symm hb
  generalize twistScalar ℂ (κ ≪≫ κ).symm a.out = t at ht hθ
  generalize twistScalar ℂ κ a.out = c at hc
  refine ⟨c, ?_, app_eq_smul_id_of_iso κ.hom i hc.symm⟩
  have e : (κ ≪≫ κ).symm.hom.app a.out ≫ κ.hom.app a.out ≫ κ.hom.app a.out = 𝟙 a.out := by simp
  rw [← hθ, ← hc] at e
  have h1 : t * c ^ 2 = 1 := smul_id_injective ℂ (id_nonzero a.out) (by
    simpa [smul_smul, pow_two, mul_assoc, mul_comm, mul_left_comm] using e)
  have h2 := congrArg norm h1
  rw [norm_mul, norm_pow, norm_one, Complex.norm_eq_one_of_pow_eq_one ht hn.ne',
    _root_.one_mul] at h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 h2

/-- An action of the graph algebra without kernel in which the loops have unitary operators. -/
structure IsUnitaryAction (κ : 𝟭 C ≅ 𝟭 C) (F : CoendAlgebra C) (g m : ℕ) {W : C}
    (act : (graphAlgebra F g m).X ⊗ W ⟶ W) : Prop where
  mul : μ[(graphAlgebra F g m).X] ▷ W ≫ act = (α_ _ _ W).hom ≫ _ ◁ act ≫ act
  one : η[(graphAlgebra F g m).X] ▷ W ≫ act = (λ_ W).hom
  injective : ∀ Z : C, Function.Injective fun x : Z ⟶ (graphAlgebra F g m).X => x ▷ W ≫ act
  unitary : ∀ i V, matrixOperator act (loopMonodromy κ (graphPattern g m) F i V) ≫
    dagger (matrixOperator act (loopMonodromy κ (graphPattern g m) F i V)) = 𝟙 _

variable {F : CoendAlgebra C} {g m : ℕ} {W : C} {act : (graphAlgebra F g m).X ⊗ W ⟶ W}

omit [IsFusion ℂ C] [IsUnitaryBraidedFusion C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [HasFiniteBiproducts C] [Fintype (TensorCat.SimpleClass C)] in
/-- The adjoint of the operator of a loop is the operator of a matrix, inverse to it. -/
theorem IsUnitaryAction.exists_inverse (h : IsUnitaryAction κ F g m act) (i V) :
    ∃ y : V ⟶ V ⊗ (graphAlgebra F g m).X, operator act y =
      dagger (matrixOperator act (loopMonodromy κ (graphPattern g m) F i V)) ∧
        operator act y ≫ matrixOperator act (loopMonodromy κ (graphPattern g m) F i V) = 𝟙 _ := by
  obtain ⟨u, hu⟩ := isUnit_loopMonodromy κ (graphPattern g m) F i
  let N : (Vᘁ : C) ⊗ V ⟶ (graphAlgebra F g m).X := u⁻¹.1 V
  have h1 : matrixOperator act N ≫
      matrixOperator act (loopMonodromy κ (graphPattern g m) F i V) = 𝟙 _ := by
    rw [← matrixOperator_monodromy_one act h.one, ← u.mul_inv, hu]
    exact (matrixOperator_monodromy_mul act h.mul _ _ V).symm
  refine ⟨tensorLeftHomEquiv V V (Vᘁ : C) _ N, (operator_loop N).trans ?_,
    (congrArg (· ≫ _) (operator_loop N)).trans h1⟩
  rw [← Category.comp_id (matrixOperator act N), ← h.unitary i V, ← Category.assoc, h1,
    Category.id_comp]

/-- Every matrix has an adjoint. -/
theorem IsUnitaryAction.exists_adjoint (h : IsUnitaryAction κ F g m act) {X Y : C}
    (x : X ⟶ Y ⊗ (graphAlgebra F g m).X) :
    ∃ y : Y ⟶ X ⊗ (graphAlgebra F g m).X, operator act y = dagger (operator act x) := by
  refine matrix_induction (κ := κ) (P := fun {X Y} x =>
    ∃ y : Y ⟶ X ⊗ (graphAlgebra F g m).X, operator act y = dagger (operator act x))
    ?_ ?_ ?_ ?_ ?_ x
  · rintro X Y Z x x' ⟨y, hy⟩ ⟨y', hy'⟩
    exact ⟨matrixMul y' y, by
      rw [operator_matrixMul h.mul, operator_matrixMul h.mul, hy, hy', dagger_comp]⟩
  · rintro V X Y x ⟨y, hy⟩
    refine ⟨V ◁ y ≫ (α_ V X _).inv, ?_⟩
    simp only [operator_whiskerLeft, hy, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_associator, IsUnitaryFusion.dagger_associator_inv, Category.assoc]
  · intro X Y f
    exact ⟨constMatrix _ (dagger f), by
      rw [operator_constMatrix h.one, operator_constMatrix h.one,
        IsUnitaryFusion.dagger_whiskerRight]⟩
  · intro Y x hx
    obtain ⟨e, he⟩ := exists_biproduct_iso_coend ℂ F
    choose y hy using fun a : TensorCat.SimpleClass C => hx a.out
    obtain ⟨p, hp⟩ : ∃ p : ∀ a : TensorCat.SimpleClass C, F.X ⟶ (a.outᘁ : C) ⊗ a.out,
        ∑ a, p a ≫ F.ι a.out = 𝟙 F.X := by
      refine ⟨fun a => e.inv ≫ biproduct.π _ a, ?_⟩
      classical
      rw [← cancel_epi e.hom, Category.comp_id]
      refine biproduct.hom_ext' _ _ fun b => ?_
      rw [Preadditive.comp_sum, Preadditive.comp_sum, Finset.sum_eq_single b, he]
      · simp
      · intro a _ hab
        simp [biproduct.ι_π_ne_assoc _ hab.symm]
      · exact fun hb => absurd (Finset.mem_univ b) hb
    refine ⟨∑ a, y a ≫ dagger (p a) ▷ _, ?_⟩
    refine (map_sum (isLinearMap_operator (act := act) ℂ).mk' _ _).trans ?_
    have e : ∀ a, operator act (y a ≫ dagger (p a) ▷ _) =
        dagger (operator act x) ≫ dagger (p a ≫ F.ι a.out) ▷ W := fun a => by
      rw [operator_comp_whiskerRight, hy, operator_comp, dagger_comp, dagger_comp,
        IsUnitaryFusion.dagger_whiskerRight, Category.assoc, comp_whiskerRight]
    refine (Finset.sum_congr rfl fun a _ => e a).trans ?_
    rw [← Preadditive.comp_sum, ← sum_whiskerRight, ← map_sum, hp, dagger_id, id_whiskerRight,
      Category.comp_id]
  · intro i V
    obtain ⟨y, hy, -⟩ := h.exists_inverse i V
    exact ⟨y, hy.trans (congrArg (fun m => dagger m) (operator_loop _)).symm⟩

/-- The adjoints of the operators of a unitary action are a `*` of the graph algebra. -/
theorem IsUnitaryAction.exists_isGraphStar (h : IsUnitaryAction κ F g m act) :
    ∃ s, IsGraphStar κ F g m s ∧ ∀ X Y x, operator act (s X Y x) = dagger (operator act x) := by
  choose s hs using fun (X Y : C) (x : X ⟶ Y ⊗ (graphAlgebra F g m).X) => h.exists_adjoint x
  have hinj : ∀ {X Y : C} {x y : X ⟶ Y ⊗ (graphAlgebra F g m).X},
      operator act x = operator act y → x = y := fun e => operator_injective h.injective e
  have hlin : ∀ X Y : C, IsLinearMap ℂ fun x : X ⟶ Y ⊗ (graphAlgebra F g m).X =>
    operator act x := fun X Y => isLinearMap_operator ℂ
  refine ⟨s, ⟨fun X Y a x y => hinj ?_, fun X Y x => hinj ?_, fun X Y Z x y => hinj ?_,
    fun V X Y x => hinj ?_, fun X Y f => hinj ?_, fun i V => ?_⟩, hs⟩
  · rw [hs, (hlin _ _).map_add, map_add, (hlin _ _).map_add, (hlin _ _).map_smul,
      (hlin _ _).map_smul, map_smulₛₗ, hs, hs]
    rfl
  · rw [hs, hs, dagger_dagger]
  · rw [hs, operator_matrixMul h.mul, operator_matrixMul h.mul, hs, hs, dagger_comp]
  · simp only [hs, operator_whiskerLeft, dagger_comp, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_associator, IsUnitaryFusion.dagger_associator_inv, Category.assoc]
  · rw [hs, operator_constMatrix h.one, operator_constMatrix h.one,
      IsUnitaryFusion.dagger_whiskerRight]
  · have hM : operator act (tensorLeftHomEquiv V V (Vᘁ : C) (graphAlgebra F g m).X
      (loopMonodromy κ (graphPattern g m) F i V)) = _ := operator_loop _
    obtain ⟨y, hy, hy'⟩ := h.exists_inverse i V
    constructor <;> refine hinj ?_ <;>
      rw [operator_matrixMul h.mul, operator_constMatrix h.one, id_whiskerRight, hs, hM]
    · exact h.unitary i V
    · exact hy ▸ hy'

end Unitary

end FurtherTheory.AGS
