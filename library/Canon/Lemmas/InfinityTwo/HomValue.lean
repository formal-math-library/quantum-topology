import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Values of the simplices of an internal hom

A simplex of the internal hom of two simplicial sets is a natural family of maps. It is determined
by its values.

## Main definitions and results

* `AdditionalLemmas.InfinityTwo.homValue`
* `AdditionalLemmas.InfinityTwo.homValue_pre`: the values after restriction.
* `AdditionalLemmas.InfinityTwo.homValue_ext`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace AdditionalLemmas.InfinityTwo

variable {K K' X L : SSet.{u}} {q r d : SimplexCategoryᵒᵖ}

/-- The value of a simplex of an internal hom. -/
abbrev homValue (φ : ((ihom K).obj X).obj q) (f : q ⟶ d) (c : K.obj d) : X.obj d :=
  (φ : K.HomObj X (coyoneda.obj (op q))).app d f c

/-- The values of the image of a simplex under an operator. -/
theorem homValue_map_id (φ : ((ihom K).obj X).obj q) (f : q ⟶ d) (c : K.obj d) :
    homValue (((ihom K).obj X).map f φ) (𝟙 d) c = homValue φ f c :=
  congrArg (fun f => homValue φ f c) (Category.comp_id f)

/-- The values are natural. -/
theorem homValue_naturality (φ : ((ihom K).obj X).obj q) (ψ : d ⟶ r) (f : q ⟶ d) (c : K.obj d) :
    homValue φ (f ≫ ψ) (K.map ψ c) = X.map ψ (homValue φ f c) :=
  congrArg (fun t => t c) ((φ : K.HomObj X (coyoneda.obj (op q))).naturality ψ f)

/-- The values of a map of two variables. -/
theorem uncurry_app (g : L ⟶ (ihom K).obj X) (c : K.obj d) (l : L.obj d) :
    (MonoidalClosed.uncurry g).app d (c, l) = homValue (g.app d l) (𝟙 d) c := by
  rfl

/-- The values at the identity after restriction. -/
theorem homValue_pre_id (a : K' ⟶ K) (ψ : ((ihom K).obj X).obj d) (c : K'.obj d) :
    homValue (((MonoidalClosed.pre a).app X).app d ψ) (𝟙 d) c = homValue ψ (𝟙 d) (a.app d c) := by
  refine (uncurry_app ((MonoidalClosed.pre a).app X) c ψ).symm.trans (Eq.trans ?_
    (uncurry_app (𝟙 ((ihom K).obj X)) (a.app d c) ψ))
  rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_id_eq_ev]
  rfl

/-- The values of the image of a simplex are those at the identity. -/
theorem homValue_app (p : L ⟶ (ihom K).obj X) (x : L.obj q) (f : q ⟶ d) (c : K.obj d) :
    homValue (p.app q x) f c = homValue (p.app d (L.map f x)) (𝟙 d) c :=
  (homValue_map_id _ _ _).symm.trans (congrArg
    (fun ψ : ((ihom K).obj X).obj d => homValue ψ (𝟙 d) c) (NatTrans.naturality_apply p f x).symm)

/-- The values after restriction. -/
theorem homValue_pre (a : K' ⟶ K) (φ : ((ihom K).obj X).obj q) (f : q ⟶ d) (c : K'.obj d) :
    homValue (((MonoidalClosed.pre a).app X).app q φ) f c = homValue φ f (a.app d c) :=
  (homValue_app _ φ f c).trans ((homValue_pre_id a _ c).trans (homValue_map_id φ f (a.app d c)))

/-- Simplices of an internal hom with the same values are equal. -/
theorem homValue_ext {φ ψ : ((ihom K).obj X).obj q}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (f : q ⟶ d) (c : K.obj d), homValue φ f c = homValue ψ f c) :
    φ = ψ :=
  Functor.HomObj.ext (F := K) (G := X) (funext fun d => funext fun f =>
    ConcreteCategory.hom_ext _ _ fun c => h d f c)

end AdditionalLemmas.InfinityTwo
