import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionFormula
import Canon.Lemmas.InfinityCat.MonoidNerveEdges

/-!
# A monoid acting on another through a homomorphism

A monoid is a monoidal infinity-category with only identity morphisms, and a homomorphism
`φ : N →* M` is a monoidal functor.  Through it `N` acts on `M` by `φ a * b`.

## Main results

* `FurtherTheory.ModuleAlong.homMap φ`: the monoidal functor of `φ`.
* `FurtherTheory.ModuleAlong.element_action`: the value of the action.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat MonoidNerve

noncomputable section

namespace FurtherTheory.ModuleAlong

variable {N M : Type u} [Monoid N] [Monoid M]

/-- The map of the monoidal infinity-categories of a homomorphism of monoids. -/
abbrev homMap (φ : N →* M) :
    nerve (barFunctor.{u} N).Elements ⟶ nerve (barFunctor.{u} M).Elements :=
  nerveMap
    { obj := fun X => ⟨X.1, fun i => φ (X.2 i)⟩
      map := fun {X Y} g => ⟨g.1, by
        refine funext fun i => Eq.trans ?_ (congrArg φ (congrFun g.2 i))
        change segProd (fun i => φ (X.2 i)) _ _ = φ (segProd X.2 _ _)
        unfold segProd
        rw [map_list_prod, List.map_map]
        refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
        simp only [Function.comp_apply]
        split_ifs <;> simp⟩
      map_id := fun _ => Subtype.ext rfl
      map_comp := fun _ _ => Subtype.ext rfl }

/-- A homomorphism of monoids is a monoidal functor. -/
theorem isMonoidalFunctor_homMap (φ : N →* M) :
    IsDeltaMonoidal 1 (proj N) ∧ IsDeltaMonoidal 1 (proj M) ∧
      IsMonoidalFunctor (proj N) (proj M) (homMap φ) :=
  ⟨isDeltaMonoidal_proj N, isDeltaMonoidal_proj M, rfl, fun _ _ => isCoCartesianEdge_nerveMap_π _ _⟩

/-- On the underlying infinity-categories a homomorphism sends the object of `a` to that of
`φ a`. -/
theorem fibreMap_homMap_object (φ : N →* M) (a : N) :
    (fibreMap (homMap φ) (rfl : homMap φ ≫ proj M = proj N) (NDelta.corolla 1)).app _
      (object N a) = object M (φ a) := by
  refine Subtype.ext ?_
  change (homMap φ).app _ (object N a).1 = (object M (φ a)).1
  refine (congrArg ((homMap φ).app _) (vertex_one N fun _ => a).symm).trans ?_
  exact (nerveMap_app_mk₀ _ _).trans (vertex_one M fun _ => φ a)

/-- The multiplication is the tensor product of the monoidal infinity-category of a monoid. -/
theorem isMonoidalProduct_mulMap (M : Type u) [Monoid M] : IsMonoidalProduct (proj M) (mulMap M) :=
  ⟨isDeltaMonoidal_proj M, (exists_inverse_iff M _).2 (element_mulMap M)⟩

/-- **The action of `N` on `M` through `φ` is `φ a * b`**, for every action functor. -/
theorem element_action (φ : N →* M)
    {T : (deltaUnderlying 1 (proj N) : SSet.{u}) ⊗ (tensoredUnderlying (proj N)
        (leftModuleOfFunctor.toAlgebra (proj M) (homMap φ)) : SSet.{u}) ⟶
      tensoredUnderlying (proj N) (leftModuleOfFunctor.toAlgebra (proj M) (homMap φ))}
    (hT : IsActionFunctor (proj N) (leftModuleOfFunctor.toAlgebra (proj M) (homMap φ)) T) (a : N)
    (x : (tensoredUnderlying (proj N) (leftModuleOfFunctor.toAlgebra (proj M) (homMap φ)) :
      SSet.{u}) _⦋0⦌) :
    element M ((fibreSource (rfl : homMap φ ≫ proj M = proj N) 0).app _
        (T.app (op ⦋0⦌) (object N a, x))) =
      φ a * element M ((fibreSource (rfl : homMap φ ≫ proj M = proj N) 0).app _ x) := by
  have h := areNaturallyEquivalent_action (isDeltaMonoidal_proj N)
    (isMonoidalFunctor_homMap φ).2.2 hT (isMonoidalProduct_mulMap M)
  have h' := app_eq_of_areNaturallyEquivalent M (h.comp_right (deltaUnderlying 1 (proj M)).ι)
    (object N a, x)
  refine (congrArg (element M) (Subtype.ext h')).trans ?_
  refine (element_mulMap M _ _).trans (congrArg (· * _) ?_)
  exact (congrArg (element M) (fibreMap_homMap_object φ a)).trans (element_object M _)

end FurtherTheory.ModuleAlong

end
