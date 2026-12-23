import Canon.Lemmas.TensorCat.MoritaCentre.InductionExistence

/-!
# The functor that forgets the half-braiding has a left adjoint

For a rigid linear monoidal category with finite direct sums and a finite split semisimple family
`X`, with right duals `X' i` of the `X i`, the functor `V ↦ ⨁ᵢ X' i ⊗ V ⊗ X i` is left adjoint to
the functor from the Drinfeld centre that forgets the half-braiding. In particular this functor
has a left adjoint for a fusion category over an algebraically closed field.

## Main definitions and results

* `Published2.DrinfeldCenter.indFunctorAdjunction`: the adjunction.
* `Published2.DrinfeldCenter.isRightAdjoint_forget_of_isFusion`: a fusion category has induction to
  its Drinfeld centre.
-/

universe w' w v u

noncomputable section

namespace Published2.DrinfeldCenter

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.MoritaCentre
open CenterInduction (IsSplitSemisimple)
open TensorCat.DrinfeldCenter (forget)

section Family

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] {k : Type w'} [Semiring k] [Linear k C] [MonoidalLinear k C]
  [RigidCategory C] [HasFiniteBiproducts C] {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C)
  [∀ i, ExactPairing (X i) (X' i)] (h : IsSplitSemisimple k X)

/-- The functor `V ↦ ⨁ᵢ X' i ⊗ V ⊗ X i` to the Drinfeld centre is left adjoint to the functor that
forgets the half-braiding. -/
def indFunctorAdjunction : indFunctor X' h ⊣ forget C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun V Y => CenterInduction.inductionHomEquiv X' h (show Center C from Y)
      homEquiv_naturality_left_symm := fun f g =>
        (CenterInduction.inductionHomEquiv X' h _).symm_apply_eq.2 (by
          refine Eq.trans ?_ (inductionUnit_indMap_comp X' h f _).symm
          exact congrArg (f ≫ ·) (inductionUnit_indDesc X' h g).symm)
      homEquiv_naturality_right := fun f g => CenterInduction.inductionHomEquiv_comp X' h f g }

end Family

/-- The forgetful functor from the Drinfeld centre of a fusion category over an algebraically
closed field has a left adjoint. -/
theorem isRightAdjoint_forget_of_isFusion (k : Type w') [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [Linear k C]
    [MonoidalLinear k C] [IsFusion k C] : (forget C).IsRightAdjoint := by
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := C)
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have h := isSplitSemisimple_out k (inferInstance : IsFusion k C)
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  exact (indFunctorAdjunction (fun a : SimpleClass C => ((a.out)ᘁ : C)) h).isRightAdjoint

end Published2.DrinfeldCenter
