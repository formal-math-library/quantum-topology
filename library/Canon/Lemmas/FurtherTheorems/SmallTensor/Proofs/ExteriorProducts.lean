import Canon.Lemmas.FurtherTheory.ExteriorProduct.EquivalentFactor
import Canon.Lemmas.FurtherTheory.ExteriorProduct.Products

/-!
# Restriction of exterior products

A map from one square of monoidal functors to another carries the exterior product of the first to
that of the second.

## Main results

* `FurtherTheorems.SmallTensor.areNaturallyEquivalent_exteriorProduct`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Limits SSet InfinityCat

namespace FurtherTheorems.SmallTensor

variable {A A' B B' C C' E E' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {p' : A' ⟶ NDelta.{u} 1}
  {qB : B ⟶ NDelta.{u} 1} {qB' : B' ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {qC' : C' ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {qE' : E' ⟶ NDelta.{u} 1} {f : A ⟶ B}
  {g : A ⟶ C} {f' : A' ⟶ B'} {g' : A' ⟶ C'} {hB : B ⟶ E} {hC : C ⟶ E} {hB' : B' ⟶ E'}
  {hC' : C' ⟶ E'} {β : B' ⟶ B} {γ : C' ⟶ C} {ε : E' ⟶ E}

/-- **Exterior products restrict.**  A map of squares of monoidal functors carries the exterior
product of the source to that of the target. -/
theorem areNaturallyEquivalent_exteriorProduct (hE : IsDeltaMonoidal 1 qE)
    (hE' : IsDeltaMonoidal 1 qE') (hε : IsMonoidalFunctor qE' qE ε) (hβ : hB' ≫ ε = β ≫ hB)
    (hγ : hC' ≫ ε = γ ≫ hC) {P' : functorBar qB' qC' f' g' ⟶ (deltaUnderlying 1 qE' : SSet.{u})}
    (hP' : IsExteriorProduct qB' qC' qE' f' g' hB' hC' p' P')
    {P : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hP : IsExteriorProduct qB qC qE f g hB hC p P)
    {J : functorBar qB' qC' f' g' ⟶ functorBar qB qC f g}
    (h₁ : J ≫ pullback.fst _ _ ≫ rightModuleOfFunctor.arrow qB f =
      pullback.fst _ _ ≫ rightModuleOfFunctor.arrow qB' f' ≫ (ihom (Δ[1] : SSet.{u})).map β)
    (h₂ : J ≫ pullback.snd _ _ ≫ leftModuleOfFunctor.arrow qC g =
      pullback.snd _ _ ≫ leftModuleOfFunctor.arrow qC' g' ≫ (ihom (Δ[1] : SSet.{u})).map γ) :
    AreNaturallyEquivalent (P' ≫ InfinityCat.fibreMap ε hε.1 (NDelta.corolla 1)) (J ≫ P) := by
  have h := FurtherTheory.ExteriorProduct.isExteriorProduct_comp hE' hE hε hP'
  refine (FurtherTheory.ExteriorProduct.isExteriorProduct_iff hE h).1
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  have hs : J ≫ functorBar.sides qB qC f g hB hC =
      functorBar.sides qB' qC' f' g' (hB' ≫ ε) (hC' ≫ ε) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [functorBar.sides, functorBar.sides, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_fst, hβ, Functor.map_comp]
      simpa only [Category.assoc] using congrArg (· ≫ (ihom (Δ[1] : SSet.{u})).map hB) h₁
    · rw [functorBar.sides, functorBar.sides, Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.lift_snd, hγ, Functor.map_comp]
      simpa only [Category.assoc] using congrArg (· ≫ (ihom (Δ[1] : SSet.{u})).map hC) h₂
  rw [Category.assoc]
  exact FurtherTheory.ExteriorProduct.areNaturallyEquivalent_comp_value hs hP.2.2.2.2.2

end FurtherTheorems.SmallTensor
