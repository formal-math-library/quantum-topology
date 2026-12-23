import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ComplexLocality
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeloopedQuasiIso
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeloopedSquares
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LocalityAlong
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.LoopsModel

/-!
# Locality of the loops model

For a left fibration local over modules the loops model is a left fibration over complexes that
inverts quasi-isomorphisms and is local along exact squares.

## Main results

* `LanglandsSpectral.IsLocalOverModules.isLocalAlong_loopsModel_quasiIso`.
* `LanglandsSpectral.IsLocalOverModules.isLocalAlong_loopsModel_square`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

variable {D : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}
  (h : IsLocalOverModules D)
  (s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ D)
include h

/-- The loops model is a left fibration. -/
theorem IsLocalOverModules.leftFibrations_loopsModel : leftFibrations (loopsModel s).hom :=
  have hid : leftFibrations (Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) :
      SSet.{u + 1}))).hom := (SSet.leftHornInclusions.rlp).id_mem _
  MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _
    (pathFibreProduct.leftFibrations_hom s s hid hid h.leftFibration)

/-- **The loops model inverts quasi-isomorphisms.** -/
theorem IsLocalOverModules.isLocalAlong_loopsModel_quasiIso
    {E E' : ChainComplex (ModuleCat.{u} K) ℤ} (f : E ⟶ E') [QuasiIso f] :
    IsLocalAlong (Over.homMk (SSet.const (stdSimplex.obj₀Equiv.symm 1)) rfl :
      Over.mk (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1) ≫
          SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) ⟶
        Over.mk (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)) (loopsModel s) := by
  have he : SSet.yonedaEquiv.symm (nerve.edgeMk f).edge ≫ deloopedNerve (K := K) =
      SSet.yonedaEquiv.symm (nerve.edgeMk ((deloopedModules K).map f)).edge :=
    (SSet.yonedaEquiv_symm_comp _ _).trans
      (congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
  let v : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  refine isLocalAlong_pullbackOver_loops _ s h.leftFibration _ ?_
  have key : ∀ (p : (Δ[1] : SSet.{u + 1}) ⟶ _) (p₀ : (Δ[0] : SSet.{u + 1}) ⟶ _)
      (hp : v ≫ p = p₀), p = SSet.yonedaEquiv.symm (nerve.edgeMk ((deloopedModules K).map f)).edge →
        IsLocalAlong (Over.homMk v hp : Over.mk p₀ ⟶ Over.mk p) D := by
    rintro p p₀ rfl rfl
    exact h.inverts _ (quasiIso_normalisedChains_deloopedModules f)
  exact key _ _ (Category.assoc _ _ _).symm he

/-- **The loops model is local along exact squares.** -/
theorem IsLocalOverModules.isLocalAlong_loopsModel_square
    {S : WithInitial WalkingCospan ⥤ ChainComplex (ModuleCat.{u} K) ℤ}
    (hS : IsExactComplexSquare S) :
    IsLocalAlong (Over.homMk cospanShape rfl :
      Over.mk (cospanShape ≫ chainsDiagram S) ⟶ Over.mk (chainsDiagram S)) (loopsModel s) := by
  have : Mono cospanShape.{u} := mono_cospanShape
  have : Mono (Over.homMk cospanShape rfl :
      Over.mk (cospanShape ≫ chainsDiagram S) ⟶ Over.mk (chainsDiagram S)).left := this
  refine isLocalAlong_pullbackOver_loops _ s h.leftFibration _ ?_
  have key : ∀ (p : nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) ⟶ _)
      (p₀ : nerve (AsSmall.{u + 1} WalkingCospan) ⟶ _) (hp : cospanShape ≫ p = p₀),
      p = moduleDiagram (S ⋙ deloopedModules K) →
        IsLocalAlong (Over.homMk cospanShape hp : Over.mk p₀ ⟶ Over.mk p) D := by
    rintro p p₀ rfl rfl
    exact h.pullback _ hS.isPullback_deloopedModules hS.surjective_deloopedModules
  exact key _ _ (Category.assoc _ _ _).symm rfl

end LanglandsSpectral

end
