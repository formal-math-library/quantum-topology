/-
A map of kernels represented by complexes gives a step of towers.
-/
import Canon.Lemmas.FloerLinks.CautisKamnitzer.Cube.CrossingComplexes
import Canon.Lemmas.FloerLinks.Homology.DerivedStep

/-!
# The step of a represented map of kernels

A map of kernels represented by complexes gives a natural map of exact functors of complexes that
induces the map of the transforms; the middle of its step is the transform of the cone.

## Main definitions

* `AlgebraicGeometry.GradedRingDiagram.representedStep`

## Main results

* `AlgebraicGeometry.GradedRingDiagram.nonempty_representedStep_iso`
-/

open CategoryTheory Category Limits

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram

namespace FloerLinks.LayerCube

section OfMaps

universe w w' v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] {C' : Type u'}
  [Category.{v'} C'] [Abelian C'] [HasDerivedCategory.{w'} C']

/-- A map of exact functors of complexes that respect connecting maps, inducing a map of derived
functors that commutes with shifts, gives a step. -/
def derivedStepOfMaps {G₀ L : CochainComplex C ℤ ⥤ CochainComplex C' ℤ} [G₀.Additive] [L.Additive]
    [G₀.CommShift ℤ] [L.CommShift ℤ]
    (h₀ : ∀ S : ShortComplex (CochainComplex C ℤ), S.ShortExact → (S.map G₀).ShortExact)
    (hL : ∀ S : ShortComplex (CochainComplex C ℤ), S.ShortExact → (S.map L).ShortExact)
    (hc₀ : CochainComplex.MapsConnectingMaps G₀) (hcL : CochainComplex.MapsConnectingMaps L)
    (η : G₀ ⟶ L) {F₀ F₁ : DerivedCategory C ⥤ DerivedCategory C'} [F₀.CommShift ℤ]
    [F₁.CommShift ℤ] [F₀.Additive] [F₁.Additive] (γ₀ : DerivedCategory.Q ⋙ F₀ ≅ G₀ ⋙ DerivedCategory.Q)
    (γ₁ : DerivedCategory.Q ⋙ F₁ ≅ L ⋙ DerivedCategory.Q) (hγ₀ : NatTrans.CommShift γ₀.hom ℤ)
    (hγ₁ : NatTrans.CommShift γ₁.hom ℤ) (θ : F₀ ⟶ F₁) (hθ : NatTrans.CommShift θ ℤ)
    (compat : ∀ K, θ.app (DerivedCategory.Q.obj K) ≫ γ₁.hom.app K =
      γ₀.hom.app K ≫ DerivedCategory.Q.map (η.app K)) :
    FloerLinks.DerivedStep C C' where
  G₀ := G₀
  L := L
  additive₀ := inferInstance
  additiveL := inferInstance
  exact₀ := h₀
  exactL := hL
  η := η
  F₀ := F₀
  F₁ := F₁
  commShift₀ := inferInstance
  commShift₁ := inferInstance
  additiveF₀ := inferInstance
  additiveF₁ := inferInstance
  γ₀ := γ₀
  γ₁ := γ₁
  maps₀ T x y := T.map_component _ _ hc₀ γ₀.hom x y
  mapsL T x y := T.map_component _ _ hcL γ₁.hom x y
  θ := θ
  commShiftθ := hθ
  compat K := (compat K).symm

end OfMaps

attribute [local instance] fourierMukaiComplexCommShift

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)
  {P₀ P₁ : CochainComplex (X.prod Y).Modules ℤ}
  {R₀ R₁ : DerivedCategory (X.prod Y).Modules} (e₀ : DerivedCategory.Q.obj P₀ ≅ R₀)
  (e₁ : DerivedCategory.Q.obj P₁ ≅ R₁) (φ : P₀ ⟶ P₁) {δ : R₀ ⟶ R₁}
  (hφ : DerivedCategory.Q.map φ = e₀.hom ≫ δ ≫ e₁.inv)

/-- The step of a represented map of kernels. -/
def representedStep : FloerLinks.DerivedStep X.Modules Y.Modules :=
  derivedStepOfMaps (fun _ hS => shortExact_map_fourierMukaiComplex X Y P₀ hS)
    (fun _ hS => shortExact_map_fourierMukaiComplex X Y P₁ hS)
    (mapsConnectingMaps_fourierMukaiComplex X Y P₀) (mapsConnectingMaps_fourierMukaiComplex X Y P₁)
    ((fourierMukaiComplex X Y).map φ) (representedTransformIso X Y e₀)
    (representedTransformIso X Y e₁) (commShift_representedTransformIso X Y e₀)
    (commShift_representedTransformIso X Y e₁) ((fourierMukai X Y).map δ)
    (commShift_fourierMukai_map X Y δ) (fun K => representedTransformIso_naturality hφ K)

open Pretriangulated in
/-- **The middle of the step is the transform of the cone of the kernels.** -/
theorem nonempty_representedStep_iso {U : DerivedCategory (X.prod Y).Modules}
    (hδ : ∃ (j : R₁ ⟶ U⟦(1 : ℤ)⟧) (p : U⟦(1 : ℤ)⟧ ⟶ R₀⟦(1 : ℤ)⟧),
      Triangle.mk δ j p ∈ distTriang _)
    (K : CochainComplex X.Modules ℤ) :
    Nonempty (DerivedCategory.Q.obj ((representedStep X Y e₀ e₁ φ hφ).step.GX.obj K) ≅
      ((fourierMukai X Y).obj U).obj (DerivedCategory.Q.obj K)) :=
  nonempty_iso_transform_cone hφ hδ K ((representedStep X Y e₀ e₁ φ hφ).exists_distTriang K)

end FloerLinks.LayerCube

end
