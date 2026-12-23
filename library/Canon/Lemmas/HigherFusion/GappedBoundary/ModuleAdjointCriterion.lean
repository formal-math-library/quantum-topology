/-
Semisimplicity of a tensor category from module adjoints of the unit and of the multiplication.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.MultiplicationAdjoints
import Canon.TensorCat.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# The semisimplicity criterion in module categories

A form of `HigherFusion.isFiniteAbelian_and_isSemisimple_of_multiplication_adjoints` with the
left multiplication on `C ⊠ C` a module category structure, the left adjoint of the
multiplication a module functor, and the unit functor `U : V ⥤ C` a functor with adjoints on
both sides, the right one right exact.

* `HigherFusion.projective_of_rightAdjoint`: the value of `U` at the line is projective.
* `HigherFusion.isFiniteAbelian_and_isSemisimple_of_module_adjoints`
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits TensorCat MonoidalCategory

open scoped MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w v v' u u'

/-- If a functor out of a category with projective objects has a right adjoint preserving
finite colimits, its values are projective. -/
theorem projective_of_rightAdjoint {C : Type u} [Category.{v} C] {V : Type u'}
    [Category.{v'} V] {U : V ⥤ C} {uR : C ⥤ V} (adj : U ⊣ uR) [PreservesFiniteColimits uR]
    (X : V) [Projective X] : Projective (U.obj X) :=
  adj.map_projective X inferInstance

/-- Let `C` be a tensor category, `T` exhibit `P` as `C ⊠ C` and be linear over the left action
of `C` in the first variable. If the unit functor out of vector spaces has a left adjoint and a
right exact right adjoint, and the multiplication has a left adjoint that is a functor of left
`C`-module categories, then `C` is semisimple finite abelian. -/
theorem isFiniteAbelian_and_isSemisimple_of_module_adjoints {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [HasFiniteColimits C]
    (hC : IsRightExactBilinear k (curriedTensor C))
    {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalLeftAction C P]
    (hP : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C P))
    {T : C ⥤ C ⥤ P} (hT : IsDeligneKellyProduct k T)
    (hlin : ∀ c, Nonempty ((T.flip.obj c).LeftLinear C))
    {m : P ⥤ C} (hm : IsRightExactLinear k m)
    (μ : T ⋙ (Functor.whiskeringRight C P C).obj m ≅ curriedTensor C)
    {mL : C ⥤ P} [mL.LeftLinear C] (adjm : mL ⊣ m)
    {V : Type u'} [Category.{v'} V] [Preadditive V] [Linear k V]
    [IsLocallyFinite k V] [IsSemisimple V] {e : V} [Projective e]
    (hcov : ∀ X : V, ∃ (n : ℕ) (a : Fin n → (e ⟶ X)) (b : Fin n → (X ⟶ e)),
      ∑ t, b t ≫ a t = 𝟙 X)
    (hend : ∀ f : e ⟶ e, ∃ r : k, f = r • 𝟙 e)
    {U : V ⥤ C} [U.Additive] [U.Linear k] [PreservesFiniteColimits U] (iU : U.obj e ≅ 𝟙_ C)
    {uL : C ⥤ V} [uL.Additive] [uL.Linear k] (adjL : uL ⊣ U)
    {uR : C ⥤ V} [PreservesFiniteColimits uR] (adjR : U ⊣ uR) :
    IsFiniteAbelian k C ∧ IsSemisimple C := by
  have := projective_of_rightAdjoint adjR e
  have : Projective (𝟙_ C) := Projective.of_iso iU inferInstance
  refine isFiniteAbelian_and_isSemisimple_of_multiplication_adjoints (T := T) (mL := mL)
    ⟨hC.1, hC.2⟩ hT hm μ adjm hcov hend iU adjL (MonoidalLeftAction.curriedAction C P)
    (fun x => (hP.1 x).1) ⟨?_⟩ fun b c => ⟨?_⟩
  · exact NatIso.ofComponents
      (fun x => (Functor.LeftLinear.μₗIso mL x (𝟙_ C)) ≪≫ mL.mapIso (ρ_ x))
      fun {x y} f => by
        change f ⊵ₗ mL.obj (𝟙_ C) ≫ μₗ mL y (𝟙_ C) ≫ mL.map (ρ_ y).hom =
          (μₗ mL x (𝟙_ C) ≫ mL.map (ρ_ x).hom) ≫ mL.map f
        rw [Category.assoc, ← mL.map_comp, ← rightUnitor_naturality f, mL.map_comp]
        exact μₗ_naturality_left_assoc mL f (𝟙_ C) _
  · have := (hlin c).some
    exact NatIso.ofComponents (fun x => Functor.LeftLinear.μₗIso (T.flip.obj c) x b)
      fun {x y} f => μₗ_naturality_left (T.flip.obj c) f b

end HigherFusion
