import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteModels
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitComparison
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitAugmentation
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Varieties
import Canon.DerivedGeometry.PointEvaluation
import Canon.Lemmas.InfinityCat.FibreTransports

/-!
# Deformations of a point over `K ⊕ V[1]`

A deformation over `K ⊕ V[1]` of a point `σ` over an algebra `K` is a point over the model of
`K ⊕ V[1]` with a map to `σ` whose evaluation is the projection to `K`.

## Main definitions

* `LanglandsSpectral.shiftEvaluation`: the projection on `H₀`;
* `LanglandsSpectral.ShiftDeformation`: the deformations.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack CommDGAlgCat
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k] (K : CommAlgCat.{u} k)
  (V : Type u) [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
  [IsScalarTower k K V]

/-- The projection to `K` of the model of `K ⊕ V[1]`, on `H₀`. -/
def shiftEvaluation :
    (resolvedAlgebra (squareZeroShift k K V 1)).1.zeroHomology →ₐ[k] K :=
  (zeroHomologyOfAlgebraEquiv k K).toAlgHom.comp
    (zeroHomologyMap (resolutionProj _ ≫ splitAugment k K V 1))

variable {Y : Prestack k}

/-- The dg point of a point over the model of a dg algebra. -/
abbrev resolvedDGPoint {A : CommDGAlgCat.{u} k} (x : (algebraFibre Y.obj A) _⦋0⦌) :
    (dgPoints Y : SSet.{u + 1}) _⦋0⦌ :=
  ⟨((pullback.fst _ _ : _ ⟶ Y.points).app _ x, algebraVertex (resolvedAlgebra A)), hom_app_fst x⟩

/-- A deformation over `K ⊕ V[1]` of a point: a point over the model and a map to the point,
evaluation along which is the projection. -/
structure ShiftDeformation (σ : Y.points _⦋0⦌) where
  /-- The point over `K ⊕ V[1]`. -/
  point : (algebraFibre Y.obj (squareZeroShift k K V 1)) _⦋0⦌
  /-- The map to the deformed point. -/
  map : hoObj (resolvedDGPoint point).1.1 ⟶ hoObj σ
  /-- It restricts to `K` by the projection. -/
  isEvaluation : dgPoints.IsEvaluationAlong (w := resolvedDGPoint point) map (shiftEvaluation K V)

variable {K V} {σ : Y.points _⦋0⦌}

/-- An isomorphism of deformations: an edge over the identity compatible with the maps. -/
def ShiftDeformation.Rel (d d' : ShiftDeformation K V σ) : Prop :=
  ∃ ε : Edge (resolvedDGPoint d.point).1.1 (resolvedDGPoint d'.point).1.1,
    Y.proj.app _ ε.edge =
        (animatedAlgebras k).σ 0 (resolvedPoint (squareZeroShift k K V 1)) ∧
      edgeClass ε ≫ d'.map = d.map

/-- The deformation `d` is the pushforward along `F` of the dg point `x` with its map to the
point. -/
def ShiftDeformation.IsPushforward (d : ShiftDeformation K V σ)
    {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (h : hoObj x.1.1 ⟶ hoObj σ)
    (F : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶ squareZeroShift k K V 1) : Prop :=
  ∃ (φ : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶
      (resolvedAlgebra (squareZeroShift k K V 1)).1)
    (g : Edge x.1.1 (resolvedDGPoint d.point).1.1),
    φ ≫ resolutionProj _ = F ∧
      Y.proj.app _ g.edge = (toAnimated k).app _ (algebraEdge φ).edge ∧
        edgeClass g ≫ d.map = h

end LanglandsSpectral

end
