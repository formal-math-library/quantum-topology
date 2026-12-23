/-
Germs of the cohomology of an inverse image, and maps from a sheaf to an object in degree zero.
-/
import Canon.Lemmas.Knot.ConormalR3.StratifiedClass
import Canon.Lemmas.Topology.SectionSheaf.DegreeZero

/-!
# Germs of the slices

## Main definitions

* `TopCat.Sheaf.Microlocal.sectionHomology k W i`: the sections over `W` of the cohomology.
* `TopCat.Sheaf.Microlocal.sliceGerm`: their germs in the cohomology of an inverse image.
* `TopCat.Sheaf.Microlocal.toHomology φ`: the map of sheaves of a map from a sheaf to an object of
  the derived category.

## Main results

* `TopCat.Sheaf.Microlocal.IsSlice.bijective_sliceGerm`
* `TopCat.Sheaf.Microlocal.bijective_toHomology`
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology Opposite MicrolocalSheaf

noncomputable section

namespace TopCat.Sheaf.Microlocal

variable (k : Type u) [Ring k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  {M Y : TopCat.{u}}

/-- The sections over an open set of the cohomology in degree `i`. -/
abbrev sectionHomology (W : Opens Y) (i : ℤ) : SheafDerived k Y ⥤ ModuleCat.{u} k :=
  DerivedCategory.homologyFunctor _ i ⋙ TopCat.Sheaf.forget _ Y ⋙ (evaluation _ _).obj (op W)

instance sectionHomology_additive (W : Opens Y) (i : ℤ) : (sectionHomology k W i).Additive where
  map_add {_ _ φ ψ} := congrArg (fun a => a.hom.app (op W))
    ((DerivedCategory.homologyFunctor (TopCat.Sheaf (ModuleCat.{u} k) Y) i).map_add (f := φ)
      (g := ψ))

/-- The stalk at a point of the cohomology in degree `i`. -/
abbrev stalkHomology (x : M) (i : ℤ) : SheafDerived k M ⥤ ModuleCat.{u} k :=
  DerivedCategory.homologyFunctor _ i ⋙ moduleStalk k x

variable {k}

/-- The germs at a point of the sections over an open set. -/
def germAt (W : Opens Y) (y : Y) (hy : y ∈ W) :
    TopCat.Sheaf.forget (ModuleCat.{u} k) Y ⋙ (evaluation _ _).obj (op W) ⟶ moduleStalk k y where
  app A := A.presheaf.germ W y hy
  naturality _ _ φ := (TopCat.Presheaf.stalkFunctor_map_germ W y hy φ.hom).symm

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

/-- The cohomology of an inverse image at a point. -/
def pullbackStalkHomologyIso (f : M ⟶ Y) (x : M) (i : ℤ) :
    derivedPullback k f ⋙ stalkHomology k x i ≅ stalkHomology k (f x) i :=
  Functor.isoWhiskerRight ((TopCat.Sheaf.pullback (ModuleCat.{u} k) f).mapDerivedHomologyIso i)
      (moduleStalk k x) ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.homologyFunctor _ i) (pullbackStalkIso f x)

/-- The germs of the cohomology of an inverse image. -/
def sliceGerm (f : M ⟶ Y) (x : M) (W : Opens Y) (hx : f x ∈ W) (i : ℤ) :
    sectionHomology k W i ⟶ derivedPullback k f ⋙ stalkHomology k x i :=
  Functor.whiskerLeft (DerivedCategory.homologyFunctor _ i) (germAt W (f x) hx) ≫
    (pullbackStalkHomologyIso f x i).inv

/-- The map to the cohomology in degree zero of a map from a sheaf. -/
def toHomology {A : TopCat.Sheaf (ModuleCat.{u} k) M} {F : SheafDerived k M}
    (φ : (DerivedCategory.singleFunctor _ 0).obj A ⟶ F) :
    A ⟶ (DerivedCategory.homologyFunctor _ 0).obj F :=
  (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).inv.app A ≫
    (DerivedCategory.homologyFunctor _ 0).map φ

/-- The map to the cohomology is natural. -/
theorem toHomology_comp {A : TopCat.Sheaf (ModuleCat.{u} k) M} {F G : SheafDerived k M}
    (φ : (DerivedCategory.singleFunctor _ 0).obj A ⟶ F) (ψ : F ⟶ G) :
    toHomology (φ ≫ ψ) = toHomology φ ≫ (DerivedCategory.homologyFunctor _ 0).map ψ := by
  simp [toHomology]

/-- The map to the cohomology is natural in the sheaf. -/
theorem toHomology_map_comp {A B : TopCat.Sheaf (ModuleCat.{u} k) M} {F : SheafDerived k M}
    (a : A ⟶ B) (φ : (DerivedCategory.singleFunctor _ 0).obj B ⟶ F) :
    toHomology ((DerivedCategory.singleFunctor _ 0).map a ≫ φ) = a ≫ toHomology φ := by
  have := (DerivedCategory.singleFunctorCompHomologyFunctorIso
    (TopCat.Sheaf (ModuleCat.{u} k) M) 0).inv.naturality a
  simp only [toHomology, Functor.map_comp]
  exact ((reassoc_of% this) _).symm

/-- At a point compared by a slice the germs are those of the slice. -/
theorem IsSlice.bijective_sliceGerm {A : ObjectProperty (SheafDerived k Y)} {W : Opens Y}
    {f : M ⟶ Y} {C : ObjectProperty (SheafDerived k M)} {m : M} (h : IsSlice A W f C m)
    {F : SheafDerived k Y} (hF : A F) (i : ℤ) :
    Function.Bijective ((sliceGerm f m W h.mem i).app F) := by
  have h1 := h.bijective_germ F hF i (f m) h.mem
  have h2 : Function.Bijective ((pullbackStalkHomologyIso (k := k) f m i).inv.app F) :=
    ConcreteCategory.bijective_of_isIso _
  exact h2.comp h1

variable [HasDerivedCategory.{w'} (ModuleCat.{u} k)]

/-- Maps from a sheaf with zero stalks off an open set to an object whose cohomology over this set
is in degree zero are the maps to the cohomology sheaf. -/
theorem bijective_toHomology {U : Opens M} {A : TopCat.Sheaf (ModuleCat.{u} k) M}
    {F : SheafDerived k M} (hA : ∀ x ∉ U, IsZero ((moduleStalk k x).obj A))
    (hF : ∀ x ∈ U, ∀ i ≠ 0, IsZero ((stalkHomology k x i).obj F)) :
    Function.Bijective (toHomology : ((DerivedCategory.singleFunctor _ 0).obj A ⟶ F) → _) := by
  have h := bijective_homologyFunctor_map (j := U.inclusion') (A := A) (F := F) U.isOpenEmbedding
    (fun y hy => hA y fun h => hy ⟨⟨y, h⟩, rfl⟩) fun x i hi => hF x.1 x.2 i hi
  exact (((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app A).homCongr
    (Iso.refl _)).bijective.comp h

end TopCat.Sheaf.Microlocal

end
