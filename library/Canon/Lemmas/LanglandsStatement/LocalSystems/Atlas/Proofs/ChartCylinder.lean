import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.Proofs.Cylinder
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.Charts
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.DeRhamFinitePoints

/-!
# Families on a chart over a map of models that end at any point

Let `U` be separated of finite type over a field of characteristic zero with a natural coordinate,
`p : A → B` a map of dg algebras and `W` a left fibration.  The families on the de Rham prestack of
`U` valued in `W` over the path of models of `p` with a given end form a connected space when the
maps to `W` over the cylinder `z ⊗ A → z ⊗ B` of the points with sheets `z` with given end do.

## Main results

* `LanglandsStatement.subsingleton_π₀_fibre_modelsCylinder`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.mappingFibration
open DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open SSet.modelCategoryQuillen HomotopicalAlgebra

noncomputable section

namespace LanglandsStatement

open ProjectiveLine (pointsFunctorOf)

variable {k : Type u} [Field k] [CharZero k] {U : Over (Spec (CommRingCat.of k))}
  [LocallyOfFiniteType U.hom] [IsSeparated U.hom]
  {c : ∀ R : CommAlgCat.{u} k, (pointsFunctorOf k U).obj R → R}
  (hmap : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (p : (pointsFunctorOf k U).obj R),
    c S ((pointsFunctorOf k U).map f p) = f.hom (c R p))

/-- **Families on a chart over a path of models with any given end form a connected space** when
the maps over the cylinder of the points with sheets with any given end do. -/
theorem subsingleton_π₀_fibre_modelsCylinder (hT : InfinityCat.IsEquivalence (toAnimated k))
    {A B : CommDGAlgCat.{u} k} (p : A ⟶ B) {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (hW : SSet.leftFibrations W.hom)
    (h : ∀ e : (Δ[0] : SSet.{u + 1}) ⟶ mapOver (strictEnd p hmap ≫ strictBase) W.hom,
      Subsingleton (SSet.π₀ (Limits.pullback
        (mapOver.precomp SSet.ι₁ (by simp only [Category.assoc]) W.hom :
          mapOver (strictCylinder p hmap ≫ strictBase) W.hom ⟶
            mapOver (strictEnd p hmap ≫ strictBase) W.hom) e)))
    {b : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k} (hb : SSet.ι₁ ≫ modelsCylinder p = b)
    (x : (Δ[0] : SSet.{u + 1}) ⟶ mapOver b (mappingFibration (schemeDeRham U).obj W).hom) :
    Subsingleton (SSet.π₀ (Limits.pullback
      (mapOver.precomp SSet.ι₁ hb (mappingFibration (schemeDeRham U).obj W).hom) x)) := by
  subst hb
  have := animatedAlgebras.quasicategory k
  obtain ⟨f, g, hf, hg, sq, -⟩ := Prestack.exists_toStrictCylinder p hmap hT
    (fun V hV => isLocalAlong_dgPoints_schemeDeRham U hV) hW
  let Y := (ClassicalPrestack.ofFunctor (pointsFunctorOf k U)).deRham
  have hM : SSet.leftFibrations (mappingFibration Y.obj W).hom :=
    mappingFibration.leftFibrations_hom hW
  have := hM.kanComplex_mapOver (modelsCylinder p)
  have := hM.kanComplex_mapOver (SSet.ι₁ ≫ modelsCylinder p)
  have := hW.kanComplex_mapOver (strictCylinder p hmap ≫ strictBase)
  have := hW.kanComplex_mapOver (strictEnd p hmap ≫ strictBase)
  have : Mono (SSet.ι₁ : sheetsNerve hmap ⟶ _ ⊗ Δ[1]) := mono_of_mono_fac (SSet.ι₁_fst _)
  have : Mono (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ _ ⊗ Δ[1]) := mono_of_mono_fac (SSet.ι₁_fst _)
  have := hM.fibration_precomp (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ _)
    (rfl : _ = SSet.ι₁ ≫ modelsCylinder p)
  have := hW.fibration_precomp (SSet.ι₁ : sheetsNerve hmap ⟶ _)
    ((by simp only [Category.assoc]) :
      SSet.ι₁ ≫ strictCylinder p hmap ≫ strictBase = strictEnd p hmap ≫ strictBase)
  have := h (x ≫ g)
  exact subsingleton_π₀_fibre_of_square hf hg sq rfl

end LanglandsStatement

end
