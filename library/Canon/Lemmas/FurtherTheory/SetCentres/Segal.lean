import Canon.Lemmas.ChainFactorization.CountingCentre
import Canon.Lemmas.FactorizationHomology.CubeUnion

/-!
# Functors to sets that turn disjoint unions into products

For a category over pointed finite sets, such as a symmetric monoidal envelope, a functor to sets
is *Segal* when it turns a splitting of the members of an object into a product.  The two
categories used here are the envelope of the operad of left modules and the families of unions of
cubes.

## Main definitions

* `FurtherTheory.SetCentres.IsSegal`: the condition.
* `FurtherTheory.SetCentres.moduleCoCartesian`, `FurtherTheory.SetCentres.rectCoCartesian`: the
  coCartesian morphisms of the two categories.
* `FurtherTheory.SetCentres.rectNerve n`: the families of unions of cubes and their rectilinear
  morphisms inside the ∞-category of families of unions of cubes.
* `FurtherTheory.SetCentres.toModule`, `FurtherTheory.SetCentres.actPair`: the projection of the
  pair of an algebra and a module colour to the module colour, and the action.
-/

universe w v u

open CategoryTheory SSet Simplicial Opposite InfinityCat FactorizationHomology ChainFactorization

noncomputable section

namespace FurtherTheory.SetCentres

/-- A functor `L` to sets on a category over pointed finite sets is *Segal* for a class `W` of
morphisms when, for morphisms `f k : X ⟶ Y k` in `W` such that every index of `X` is kept by
exactly one of them, the values of `L` at the `f k` make its value at `X` the product of its
values at the `Y k`. -/
def IsSegal {C : Type u} [Category.{v} C] (σ : C ⥤ FinPtd.{w}) (W : MorphismProperty C)
    (L : C ⥤ Type) : Prop :=
  ∀ (κ : Type) (X : C) (Y : κ → C) (f : ∀ k, X ⟶ Y k), (∀ k, W (f k)) →
    (∀ i : Fin (σ.obj X).card, ∃! k, σ.map (f k) i ≠ none) →
      Function.Bijective fun (x : L.obj X) k => L.map (f k) x

/-- The coCartesian morphisms of families of colours of left modules. -/
def moduleCoCartesian : MorphismProperty ModuleFamily.{u} :=
  fun _ _ f => IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f)

/-- Keeping the second of two points, a module point, is a morphism. -/
theorem isHom_toModule : leftModuleOperad.Pair.IsHom (leftModuleOperad.Pair.mk 2 {(1 : Fin 2)})
    (leftModuleOperad.Pair.mk 1 Set.univ)
    ((fun i => if i = 1 then some (0 : Fin 1) else none : Fin 2 → Option (Fin 1)),
      (fun _ => [1] : Fin 1 → List (Fin 2))) := by
  refine ⟨fun _ => List.nodup_singleton _, fun (i : Fin 2) (j : Fin 1) => ?_,
    fun _ _ j _ => Set.mem_univ j,
    fun _ _ => ⟨[], (1 : Fin 2), rfl, rfl, fun _ h => absurd h List.not_mem_nil⟩⟩
  revert i j
  decide

/-- The projection of the pair of the algebra colour and the module colour to its module
colour. -/
def toModule : ModuleFamily.actingPair.{u} ⟶ ModuleFamily.module :=
  ⟨(⟨_, isHom_toModule⟩,
      (fun a => if a = 1 then some (0 : Fin 1) else none : Fin 2 → Option (Fin 1))),
    show ∀ _ : Fin 2, _ from Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩

/-- The action of the algebra colour on the module colour, out of the pair of the two. -/
def actPair : ModuleFamily.actingPair.{u} ⟶ ModuleFamily.module :=
  ModuleFamily.regroup ModuleFamily.actingPair (fun _ => (0 : Fin 1)) ≫ ModuleFamily.act

/-- The nerve of the category of families of unions of `n`-cubes with the rectilinear morphisms,
as a part of the ∞-category of these families. -/
def rectNerve (n : ℕ) : nerve (RectFam.{w} n) ⟶ (cubeFamilies.{w} n : SSet.{w}) :=
  CoherentNerve.ofNerve (RectFam.{w} n) ≫ RectFam.nerveIso.hom

/-- The coCartesian morphisms of families of unions of `n`-cubes. -/
def rectCoCartesian (n : ℕ) : MorphismProperty (RectFam.{w} n) :=
  fun _ _ f => IsCoCartesianEdge (cubeFamilies.proj.{w} n)
    ((rectNerve n).app _ (ComposableArrows.mk₁ f))

end FurtherTheory.SetCentres

end
