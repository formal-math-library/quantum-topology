import Canon.DerivedGeometry.CotangentSpace
import Canon.InfinityCat.FibrewisePaths
import Canon.Lemmas.HigherCat.LoopCriterion
import Canon.Lemmas.InfinityCat.FibreTransports
import Canon.Lemmas.InfinityCat.NerveAsSmall

/-!
# Linear deformation functors

Let `D` be a left fibration over simplicial vector spaces.  It behaves like the maps out of a
complex `L` with zero differential and terms `L₋`, `L₀`, `L₁` in degrees `-1`, `0`, `1` when it
inverts quasi-isomorphisms, takes pullback squares along surjections to pullbacks, is connected on
objects without homology below degree two and has the expected components and loops on a vector
space and on its suspension.  These are the conditions under which `D` is corepresented by `L`,
which is how cotangent spaces are found.

## Main definitions

* `LanglandsSpectral.suspendedModules`: the vector space in degree one.
* `LanglandsSpectral.IsLinearDeformationFunctor`: the conditions.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] (K : CommAlgCat.{u} k)

/-- A module in degree one, as a simplicial module. -/
abbrev suspendedModules : ModuleCat.{u} K ⥤ SimplicialObject (ModuleCat.{u} K) :=
  HomologicalComplex.single (ModuleCat.{u} K) (ComplexShape.down ℕ) 1 ⋙
    (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)).inverse

variable {K}

/-- A simplicial module, as a vertex of the nerve. -/
abbrev moduleVertex (M : SimplicialObject (ModuleCat.{u} K)) :
    (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}) _⦋0⦌ :=
  ComposableArrows.mk₀ M

/-- The class of the edge of a map of simplicial modules. -/
abbrev moduleClass {M M' : SimplicialObject (ModuleCat.{u} K)} (f : M ⟶ M') :
    hoObj (moduleVertex M) ⟶ hoObj (moduleVertex M') :=
  edgeClass (nerve.edgeMk f)

/-- The map of nerves of a small diagram of simplicial modules. -/
abbrev moduleDiagram {J : Type} [SmallCategory J]
    (S : J ⥤ SimplicialObject (ModuleCat.{u} K)) :
    nerve (AsSmall.{u + 1} J) ⟶
      (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}) :=
  nerveMap (AsSmall.down ⋙ S ⋙ AsSmall.up) ≫ nerveOfAsSmall _

/-- The inclusion of a cospan in the squares over it. -/
abbrev cospanShape : nerve (AsSmall.{u + 1} WalkingCospan) ⟶
    nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) :=
  nerveMap (AsSmall.down ⋙ WithInitial.incl ⋙ AsSmall.up)

/-- The points of the fibre of `D` at a simplicial module. -/
abbrev moduleFibre (D : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}))
    (M : SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1} :=
  pullback D.hom (SSet.const (X := Δ[0]) (moduleVertex M))

/-- Bijections of the components of a left fibration on the objects `T V` with the maps out of a
module `L`, natural in the module `V`. -/
def HasLinearComponents (D : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}))
    (T : ModuleCat.{u} K ⥤ SimplicialObject (ModuleCat.{u} K)) (L : ModuleCat.{u} K) : Prop :=
  ∃ φ : ∀ V : ModuleCat.{u} K, (L ⟶ V) ≃ π₀ (moduleFibre D (T.obj V)),
    ∀ (V V' : ModuleCat.{u} K) (f : V ⟶ V') (a : L ⟶ V)
      (x : (moduleFibre D (T.obj V)) _⦋0⦌) (x' : (moduleFibre D (T.obj V')) _⦋0⦌),
      π₀.mk x = φ V a → Transports (moduleClass (T.map f)) x x' → π₀.mk x' = φ V' (a ≫ f)

/-- `D` is a left fibration over simplicial modules with the locality and the values of the maps
out of a complex with zero differential and the terms `L₋`, `L₀`, `L₁` in the degrees `-1`, `0`
and `1`. -/
structure IsLinearDeformationFunctor
    (D : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}))
    (Lm L₀ L₁ : ModuleCat.{u} K) : Prop where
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
  pullback : ∀ S : WithInitial WalkingCospan ⥤
      SimplicialObject (ModuleCat.{u} K),
    IsPullback
      (S.map (WithInitial.homTo WalkingCospan.left))
      (S.map (WithInitial.homTo WalkingCospan.right))
      (S.map (WithInitial.incl.map WalkingCospan.Hom.inl))
      (S.map (WithInitial.incl.map WalkingCospan.Hom.inr)) →
    (∀ n, Function.Surjective
      ((S.map (WithInitial.incl.map WalkingCospan.Hom.inl)).app n)) →
    IsLocalAlong (Over.homMk cospanShape rfl :
      Over.mk (cospanShape ≫ moduleDiagram S) ⟶ Over.mk (moduleDiagram S)) D
  /-- It is connected on objects without homology below degree two. -/
  connected : ∀ M : SimplicialObject (ModuleCat.{u} K),
    (∀ i < 2, ((normalisedChains K).obj M).ExactAt i) →
      Subsingleton (π₀ (moduleFibre D M))
  /-- The components on a module in degree zero. -/
  componentsZero : HasLinearComponents D (Functor.const SimplexCategoryᵒᵖ) L₀
  /-- The components on a module in degree one. -/
  componentsOne : HasLinearComponents D (suspendedModules K) L₁
  /-- The loops at a constant point on a module in degree zero. -/
  componentsLoops : ∀ s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) :
      SSet.{u + 1})) ⟶ D,
    HasLinearComponents (pathFibreProduct s s) (Functor.const SimplexCategoryᵒᵖ) Lm
  /-- The loops at a constant point on a module in degree zero have contractible loops. -/
  discreteLoops : ∀ (s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) :
      SSet.{u + 1})) ⟶ D) (V : ModuleCat.{u} K)
    (y : Δ[0] ⟶ moduleFibre (pathFibreProduct s s) ((Functor.const _).obj V)),
    HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback y y))

end LanglandsSpectral

end
