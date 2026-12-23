import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ZeroFibre

/-!
# Local left fibrations over simplicial modules

The part of the conditions on a linear deformation functor that does not mention the complex: a
left fibration over simplicial modules that inverts quasi-isomorphisms, takes pullback squares
along surjections to pullbacks and has a weakly contractible fibre over zero.  Deformations over
affine charts satisfy these although they are not corepresented by finite complexes.

## Main definitions

* `LanglandsSpectral.IsLocalOverModules`: the conditions.

## Main results

* `LanglandsSpectral.IsLinearDeformationFunctor.isLocalOverModules`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- `D` is a left fibration over simplicial modules that inverts quasi-isomorphisms, takes
pullback squares along surjections to pullbacks and is weakly contractible over zero. -/
structure IsLocalOverModules
    (D : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) : Prop where
  /-- It is a left fibration. -/
  leftFibration : leftFibrations D.hom
  /-- It inverts the maps that are quasi-isomorphisms on normalised chains. -/
  inverts : ∀ {M M' : SimplicialObject (ModuleCat.{u} K)} (f : M ⟶ M'),
    QuasiIso ((normalisedChains K).map f) →
      IsLocalAlong (Over.homMk (SSet.const (stdSimplex.obj₀Equiv.symm 1)) rfl :
        Over.mk (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1) ≫
            SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) ⟶
          Over.mk (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)) D
  /-- It is local along pullback squares with a surjective leg. -/
  pullback : ∀ S : WithInitial WalkingCospan ⥤ SimplicialObject (ModuleCat.{u} K),
    IsPullback
      (S.map (WithInitial.homTo WalkingCospan.left))
      (S.map (WithInitial.homTo WalkingCospan.right))
      (S.map (WithInitial.incl.map WalkingCospan.Hom.inl))
      (S.map (WithInitial.incl.map WalkingCospan.Hom.inr)) →
    (∀ n, Function.Surjective
      ((S.map (WithInitial.incl.map WalkingCospan.Hom.inl)).app n)) →
    IsLocalAlong (Over.homMk cospanShape rfl :
      Over.mk (cospanShape ≫ moduleDiagram S) ⟶ Over.mk (moduleDiagram S)) D
  /-- It is weakly contractible over zero. -/
  zero : ∀ {V : ModuleCat.{u} K}, IsZero V →
    HigherCat.IsWeakEquivalence (toUnit (moduleFibre D ((Functor.const _).obj V)))

/-- A linear deformation functor is local over modules. -/
theorem IsLinearDeformationFunctor.isLocalOverModules
    {D : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}
    {Lm L₀ L₁ : ModuleCat.{u} K} (h : IsLinearDeformationFunctor D Lm L₀ L₁) :
    IsLocalOverModules D :=
  ⟨h.leftFibration, h.inverts, h.pullback, h.isWeakEquivalence_toUnit_zeroFibre⟩

end LanglandsSpectral

end
