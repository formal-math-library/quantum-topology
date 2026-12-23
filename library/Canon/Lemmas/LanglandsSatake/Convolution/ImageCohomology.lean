import Canon.Lemmas.LanglandsSatake.Convolution.LowestTwoStep
import Canon.Lemmas.LanglandsSatake.Convolution.ProductImageInvariance

/-!
# The cohomology of direct images of D-modules

The functors `H^n f_*` on D-modules, for a map `f` of smooth schemes.  They compose at holonomic
modules whose direct image along the first map is a module.

## Main definitions

* `LanglandsSatake.imageCohomology f n`: the functor `H^n f_*`.
* `LanglandsSatake.HasModuleImage f M`: the direct image of `M` along `f` is a module.

## Main results

* `LanglandsSatake.isHolonomicDModule_imageCohomology`: the values are holonomic.
* `LanglandsSatake.nonempty_imageCohomology_comp_iso`: the composites.
-/

noncomputable section

universe w w' u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory ClassicalLanglands
  ClassicalLanglands.ProperComparison

namespace LanglandsSatake

section Definitions

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))] (f : X ⟶ Y)

/-- The cohomology `H^n f_*` of the direct images of D-modules. -/
def imageCohomology (n : ℤ) : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y) :=
  singleFunctor _ 0 ⋙ directImage f ⋙ homologyFunctor _ n

/-- The direct image of the D-module `M` is a D-module, in degree zero. -/
def HasModuleImage (M : SheafOfModules.{u} (differentialOperatorSheaf X)) : Prop :=
  ((directImage f).obj ((singleFunctor _ 0).obj M)).IsGE 0 ∧
    ((directImage f).obj ((singleFunctor _ 0).obj M)).IsLE 0

variable {f} in
/-- It is one if it is isomorphic to a module placed in degree zero. -/
theorem hasModuleImage_of_iso {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (e : (directImage f).obj ((singleFunctor _ 0).obj M) ≅ (singleFunctor _ 0).obj N) :
    HasModuleImage f M :=
  ⟨TStructure.t.isGE_of_iso e.symm 0, TStructure.t.isLE_of_iso e.symm 0⟩

end Definitions

/-- Two steps of which the first is known by its lowest cohomology. -/
private def twoStepIso {C A D D' D'' B E : Type*} [Category* C] [Category* A] [Category* D]
    [Category* D'] [Category* D''] [Category* B] [Category* E] {Φ : C ⥤ A} {s : A ⥤ D} {p : D ⥤ D'}
    {h : D' ⥤ B} {s' : B ⥤ D'} {q : D' ⥤ D''} {r : D ⥤ D''} (l : Φ ⋙ s ⋙ p ≅ (Φ ⋙ s ⋙ p) ⋙ h ⋙ s')
    (e : (Φ ⋙ s ⋙ p) ⋙ q ≅ Φ ⋙ s ⋙ r) (h' : D'' ⥤ E) :
    Φ ⋙ (s ⋙ p ⋙ h) ⋙ s' ⋙ q ⋙ h' ≅ Φ ⋙ s ⋙ r ⋙ h' :=
  Functor.isoWhiskerRight l.symm (q ⋙ h') ≪≫ Functor.isoWhiskerRight e h'

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

section Comp

variable {S T Y : SmoothVariety k} (π : S ⟶ T) (g : T ⟶ Y) {C : Type*} [Category* C]
  (Φ : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf S.obj))
  (hΦ : ∀ c, IsHolonomicDModule (Φ.obj c)) (h₀ : ∀ c, HasModuleImage π.hom (Φ.obj c)) (n : ℤ)

include hΦ h₀ in
/-- The composites, for varieties. -/
private theorem nonempty_imageCohomology_comp_iso_of_variety :
    Nonempty (Φ ⋙ imageCohomology π.hom 0 ⋙ imageCohomology g.hom n ≅
      Φ ⋙ imageCohomology (π ≫ g).hom n) := by
  have P : HolonomicPreservation.{w} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  obtain ⟨e⟩ := nonempty_single_push_comp_iso I π g Φ hΦ
  obtain ⟨l⟩ := nonempty_iso_lowest_single (Φ ⋙ singleFunctor _ 0 ⋙ directImage π.hom) 0
    (fun c => (h₀ c).1) fun c => (h₀ c).2
  exact ⟨twoStepIso l e (homologyFunctor _ n)⟩

end Comp

variable {S T Y : Over (Spec (CommRingCat.of k))} [Smooth S.hom] [Smooth T.hom] [Smooth Y.hom]
  (hS : smoothSeparated k S) (hT : smoothSeparated k T) (hY : smoothSeparated k Y)

include hS hT in
/-- The cohomology of the direct image of a holonomic module is holonomic. -/
theorem isHolonomicDModule_imageCohomology (f : S ⟶ T) (n : ℤ)
    {M : SheafOfModules.{u} (differentialOperatorSheaf S)} (hM : IsHolonomicDModule M) :
    IsHolonomicDModule ((imageCohomology f n).obj M) :=
  isHolonomicDModule_homology_directImage_single hS hT f hM n

include hS hT hY in
/-- **The cohomology of direct images composes** at modules whose direct image is a module. -/
theorem nonempty_imageCohomology_comp_iso (π : S ⟶ T) (g : T ⟶ Y) {C : Type*}
    [Category* C] (Φ : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf S))
    (hΦ : ∀ c, IsHolonomicDModule (Φ.obj c)) (h₀ : ∀ c, HasModuleImage π (Φ.obj c)) (n : ℤ) :
    Nonempty (Φ ⋙ imageCohomology π 0 ⋙ imageCohomology g n ≅ Φ ⋙ imageCohomology (π ≫ g) n) :=
  nonempty_imageCohomology_comp_iso_of_variety (S := ⟨S, hS⟩) (T := ⟨T, hT⟩) (Y := ⟨Y, hY⟩)
    (ObjectProperty.homMk π) (ObjectProperty.homMk g) Φ hΦ h₀ n

end LanglandsSatake
