import Canon.InfinityFoundations.Yoneda

/-!
# Relative inner Homs

Let `a : U × C ⟶ D` be a functor of two variables, as the action of spectra on a stable
infinity-category.  A functor `m : Cᵒᵖ × D ⟶ U` is its relative inner Hom when the maps from
`a (u, c)` to `d` are the maps from `u` to `m (c, d)`, naturally in the three variables: the two
left fibrations over `(U × C)ᵒᵖ × D` with these fibres are equivalent over the base.

See more: Gaitsgory–Rozenblyum, Chapter 1, Section 3.6.1.

## Main definitions

* `FurtherNotions.IsRelativeInnerHom a m`: `m` is the relative inner Hom of `a`.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits SSet

noncomputable section

namespace FurtherNotions

open InfinityFoundations

variable {U C D : SSet.{w + 1}}

/-- The functor sending `((u, c), d)` to `(u, m (c, d))`. -/
def relativeHomEnds (m : C.op ⊗ D ⟶ U) : (U ⊗ C).op ⊗ D ⟶ U.op ⊗ U :=
  lift (fst _ _ ≫ opFunctor.map (fst U C)) (opFunctor.map (snd U C) ▷ D ≫ m)

/-- A functor `m : Cᵒᵖ × D ⟶ U` is the *relative inner Hom* of `a : U × C ⟶ D` when over
`(U × C)ᵒᵖ × D` the maps `a (u, c) ⟶ d` are equivalent to the maps `u ⟶ m (c, d)`. -/
def IsRelativeInnerHom (a : U ⊗ C ⟶ D) (m : C.op ⊗ D ⟶ U) : Prop :=
  ∃ χ : mapsFromRepresentables a ⟶ pullback (twistedDiagonal U) (relativeHomEnds m),
    InfinityCat.IsEquivalenceOver (mapsFromRepresentables.proj a) (pullback.snd _ _) χ

end FurtherNotions
