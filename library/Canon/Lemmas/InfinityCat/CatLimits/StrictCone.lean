import Canon.Lemmas.InfinityCat.CoherentChains
import Mathlib.Order.Hom.WithTopBot

/-!
# Strict cones in a coherent nerve

A diagram in the homotopy coherent nerve of a simplicial category sends every simplex of its
shape to a simplicial functor on the thickening of the vertices of the simplex.  A strict cone
with apex an object `a` extends all these functors, compatibly, to a new least element that goes
to `a`.

## Main definitions

* `CoherentNerve.StrictCone p a`: the strict cones over `p` with apex `a`.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {K : SSet.{v}}

/-- A strict cone with apex `a` over a diagram `p` in the coherent nerve of `C`: for every
simplex `σ` of the shape and every vertex `j` of it, the values on the chains of paths from a
new least element to `j`, as maps out of `a`, compatible with the values of `p` and with the
simplicial operators of the shape. -/
@[ext]
structure StrictCone (p : SSet.uliftFunctor.{max u v, v}.obj K ⟶ SimplicialNerve C) (a : C) where
  /-- The value on a chain to the vertex `j`. -/
  app {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (j : ULift.{v} (Fin (e.unop.len + 1)))
    {d : SimplexCategoryᵒᵖ}
    (s : (Chains (⊥ : WithBot (ULift.{v} (Fin (e.unop.len + 1)))) ↑j).obj d) :
    (sHom a ((p.app e ⟨σ⟩).obj ⟨j⟩)).obj d
  app_map {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (j : ULift.{v} (Fin (e.unop.len + 1)))
    {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (s : (Chains (⊥ : WithBot (ULift.{v} (Fin (e.unop.len + 1)))) ↑j).obj d) :
    app σ j ((Chains _ _).map θ s) = (sHom a ((p.app e ⟨σ⟩).obj ⟨j⟩)).map θ (app σ j s)
  app_comp {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (i j : ULift.{v} (Fin (e.unop.len + 1)))
    {d : SimplexCategoryᵒᵖ}
    (s : (Chains (⊥ : WithBot (ULift.{v} (Fin (e.unop.len + 1)))) ↑i).obj d)
    (w : (Chains i j).obj d) :
    app σ j (Chains.comp s (Chains.push WithBot.coeOrderHom.toOrderHom w)) =
      sComp (app σ i s) (((p.app e ⟨σ⟩).map ⟨i⟩ ⟨j⟩).app d w)
  app_push {e e' : SimplexCategoryᵒᵖ} (φ : e ⟶ e') (σ : K.obj e)
    (j : ULift.{v} (Fin (e'.unop.len + 1))) {d : SimplexCategoryᵒᵖ}
    (s : (Chains (⊥ : WithBot (ULift.{v} (Fin (e'.unop.len + 1)))) ↑j).obj d) :
    (⟨_, app (K.map φ σ) j s⟩ : Σ b : C, (sHom a b).obj d) =
      ⟨_, app σ (φ.unop.toOrderHom.uliftMap j)
        (Chains.push φ.unop.toOrderHom.uliftMap.withBotMap s)⟩

end CoherentNerve
