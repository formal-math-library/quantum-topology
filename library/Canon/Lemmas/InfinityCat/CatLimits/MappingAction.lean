import Canon.InfinityCat.CatInfty
import Canon.Lemmas.InfinityCat.CoherentChains

/-!
# The action of the simplices of the mapping spaces of infinity-categories

A simplex of dimension `d` of the mapping space from an infinity-category `X` to an
infinity-category `Y` carries the simplices of dimension `d` of `X` to those of `Y`.

## Main definitions and results

* `InfinityCat.CatObj.act`: the value of a simplex of a mapping space at a simplex.
* `InfinityCat.CatObj.act_map`, `InfinityCat.CatObj.act_sComp`, `InfinityCat.CatObj.act_sId`:
  it commutes with the simplicial operators and respects composition and identities.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve

namespace InfinityCat.CatObj

variable {X Y Z : CatObj.{u}} {d d' : SimplexCategoryᵒᵖ}

/-- The value of a simplex of the mapping space from `X` to `Y` at a simplex of `X` of the same
dimension. -/
noncomputable def act (w : (sHom X Y).obj d) (x : X.carrier.obj d) : Y.carrier.obj d :=
  w.1.app d (𝟙 d) x

/-- The value of a simplex of a mapping space commutes with the simplicial operators. -/
theorem act_map (θ : d ⟶ d') (w : (sHom X Y).obj d) (x : X.carrier.obj d) :
    act ((sHom X Y).map θ w) (X.carrier.map θ x) = Y.carrier.map θ (act w x) := by
  change w.1.app d' (θ ≫ 𝟙 d') (X.carrier.map θ x) = _
  rw [Category.comp_id]
  have h := ConcreteCategory.congr_hom (w.1.naturality θ (𝟙 d)) x
  simpa [act, Category.comp_id, Functor.flip] using h

/-- The value of a composite is the value of the second simplex at the value of the first. -/
theorem act_sComp (w : (sHom X Y).obj d) (w' : (sHom Y Z).obj d) (x : X.carrier.obj d) :
    act (sComp w w') x = act w' (act w x) :=
  rfl

/-- The identity simplex has the values of the identity. -/
theorem act_sId (x : X.carrier.obj d) : act (sId X d) x = x :=
  rfl

/-- Two simplices of a mapping space with the same values after every operator are equal. -/
theorem ext_act {w w' : (sHom X Y).obj d}
    (h : ∀ (d' : SimplexCategoryᵒᵖ) (θ : d ⟶ d') (x : X.carrier.obj d'),
      act ((sHom X Y).map θ w) x = act ((sHom X Y).map θ w') x) : w = w' := by
  refine Subtype.ext (Functor.functorHom_ext fun d' θ => ?_)
  ext x
  have := h d' θ x
  change w.1.app d' (θ ≫ 𝟙 d') x = w'.1.app d' (θ ≫ 𝟙 d') x at this
  rwa [Category.comp_id] at this

end InfinityCat.CatObj
