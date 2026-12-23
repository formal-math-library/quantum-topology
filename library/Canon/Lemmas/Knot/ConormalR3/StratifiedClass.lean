/-
Classes of sheaves that are locally constant off a subset, and slices of classes on a space-time.
-/
import Canon.Lemmas.MicrolocalSheaf.Assembly.Transport
import Canon.Lemmas.MicrolocalSheaf.Manifold.ConstantSheaf
import Canon.Lemmas.Topology.SectionSheaf.LocallyConstant

/-!
# Stratified classes and slices

A class of objects of the derived category of sheaves on a space is *stratified* by a subset `K`
when its objects have locally constant cohomology off `K`, it is closed under cones, and contains
the objects of this kind that are zero or constant along `K`.  For a knot in `ℝ³` the objects whose
micro-support lies in the conormal are such a class.

A map from the space to a space-time is a *slice* for two classes when inverse image along it is an
equivalence between them.  Two slices are compared at a point whose images lie in an open set over
which the cohomology of the objects on the space-time is constant.

## Main definitions

* `TopCat.Sheaf.Microlocal.IsStratifiedClass K C`
* `TopCat.Sheaf.Microlocal.IsSlice A W f C m`
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology Opposite MicrolocalSheaf Pretriangulated

noncomputable section

namespace TopCat.Sheaf.Microlocal

variable {k : Type u} [Ring k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} k)] {M Y : TopCat.{u}}

/-- A class of objects with locally constant cohomology off `K`, closed under cones, that contains
the objects of this kind which are zero or constant along `K`. -/
structure IsStratifiedClass (K : Set M) (C : ObjectProperty (SheafDerived k M)) : Prop where
  isClosedUnderIsomorphisms : C.IsClosedUnderIsomorphisms
  isLocallyConstantOn : ∀ F, C F → ∀ i,
    IsLocallyConstantOn ((DerivedCategory.homologyFunctor _ i).obj F) Kᶜ
  cone : ∀ T ∈ distTriang (SheafDerived k M), C T.obj₁ → C T.obj₂ → C T.obj₃
  restrict : ∀ {E F : SheafDerived k M} (ε : E ⟶ F), C F → HasStalksIn Kᶜ E →
    (∀ x ∉ K, IsIso ((derivedStalk k x).map ε)) → C E
  extend : ∀ A : TopCat.Sheaf (ModuleCat.{u} k) M, IsLocallyConstantOn A Kᶜ →
    (∀ x ∈ K, IsZero ((moduleStalk k x).obj A)) → C ((DerivedCategory.singleFunctor _ 0).obj A)
  cap : ∀ {A : TopCat.Sheaf (ModuleCat.{u} k) M} (ε : A ⟶ constantSheafObj k M (ModuleCat.of k k)),
    IsLocallyConstantOn A Kᶜ → (∀ x ∈ K, Function.Bijective ((moduleStalk k x).map ε)) →
      C ((DerivedCategory.singleFunctor _ 0).obj A)

/-- Inverse image along `f` is an equivalence from `A` onto `C`, and `f m` lies in the open set `W`,
over which the cohomology of the objects of `A` is constant. -/
structure IsSlice (A : ObjectProperty (SheafDerived k Y)) (W : Opens Y) (f : M ⟶ Y)
    (C : ObjectProperty (SheafDerived k M)) (m : M) : Prop where
  isEquivalenceOn : (derivedPullback k f).IsEquivalenceOn A C
  mem : f m ∈ W
  bijective_germ : ∀ F, A F → ∀ (i : ℤ) (y : Y) (hy : y ∈ W),
    Function.Bijective (((DerivedCategory.homologyFunctor _ i).obj F).presheaf.germ W y hy)

end TopCat.Sheaf.Microlocal

end
