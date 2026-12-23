/-
Pull back of vanishing cycles computed by other resolutions.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.DerivedMap
import Canon.Lemmas.FurtherTheory.LagrangianFloer.RestrictCone

/-!
# Pull back of vanishing cycles computed by other resolutions

The isomorphism of the vanishing cycles of a complex with those computed by a resolution is natural
for pull back.

## Main results

* `FurtherTheory.LagrangianFloer.Q_map_restrictCone_eq_of_extension`: pull back does not depend on
  the extension to the resolutions on the covers.
* `FurtherTheory.LagrangianFloer.CycleResolution.Hom.derivedMap_iso`: naturality.
-/

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

section Extension

variable {k : Type} [CommRing k] {U U' P P' : TopCat.{0}} {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P}
  {G : U' ⟶ U} (h : j ≫ i = i' ≫ G) {f : U → ℂ} {f' : U' → ℂ} {l : C(expCover f', ℂ)}
  (hl : ∀ y, Complex.exp (l y) = f (G y.1.1))

/-- The direct image of a map over the map of covers, as a map over the map of bases. -/
def coverHom {X : SheafComplex k (expCover f)} {Y : SheafComplex k (expCover f')}
    (e : X ⟶ (directImageFunctor k (expCoverMap hl)).obj Y) :
    (directImageFunctor k (expProjection f)).obj X ⟶
      (directImageFunctor k G).obj ((directImageFunctor k (expProjection f')).obj Y) :=
  (directImageFunctor k (expProjection f)).map e

section

variable {X X' : SheafComplex k (expCover f)} {Y Y' : SheafComplex k (expCover f')}

theorem map_comp_coverHom (a : X ⟶ X') (e : X' ⟶ (directImageFunctor k (expCoverMap hl)).obj Y) :
    (directImageFunctor k (expProjection f)).map a ≫ coverHom hl e = coverHom hl (a ≫ e) :=
  (Functor.map_comp _ _ _).symm

theorem coverHom_comp_map (e : X ⟶ (directImageFunctor k (expCoverMap hl)).obj Y) (b : Y ⟶ Y') :
    coverHom hl e ≫ (directImageFunctor k G).map ((directImageFunctor k (expProjection f')).map b) =
      coverHom hl (e ≫ (directImageFunctor k (expCoverMap hl)).map b) :=
  ((directImageFunctor k (expProjection f)).map_comp e
    ((directImageFunctor k (expCoverMap hl)).map b)).symm

theorem coverHom_add (e e' : X ⟶ (directImageFunctor k (expCoverMap hl)).obj Y) :
    coverHom hl (e + e') = coverHom hl e + coverHom hl e' :=
  (directImageFunctor k (expProjection f)).map_add

/-- Direct images of homotopies. -/
def coverHomotopy {e : X ⟶ (directImageFunctor k (expCoverMap hl)).obj Y} (he : Homotopy e 0) :
    Homotopy (coverHom hl e) 0 :=
  ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) (expProjection f)).mapHomotopy he).trans
    (Homotopy.ofEq ((directImageFunctor k (expProjection f)).map_zero _ _))

end

/-- **Independence of the extension**: maps of cones given by two extensions to the resolution on
the cover are equal in the derived category. -/
theorem Q_map_restrictCone_eq_of_extension {L : SheafComplex k U} {A' : SheafComplex k U'}
    {I' : SheafComplex k (expCover f')} [I'.IsKInjective]
    {a' : A' ⟶ (directImageFunctor k (expProjection f')).obj I'}
    {s : L ⟶ (directImageFunctor k G).obj A'}
    {e e' : (resolution k _).obj ((inverseImageFunctor k (expProjection f)).obj L) ⟶
      (directImageFunctor k (expCoverMap hl)).obj I'}
    (w : (toCoverDirectImage k f).app L ≫ coverHom hl e = s ≫ (directImageFunctor k G).map a')
    (w' : (toCoverDirectImage k f).app L ≫ coverHom hl e' = s ≫ (directImageFunctor k G).map a') :
    DerivedCategory.Q.map (restrictCone h s (coverHom hl e) w) =
      DerivedCategory.Q.map (restrictCone h s (coverHom hl e') w') := by
  let a := imageAdjunction k (expProjection f)
  let D := (inverseImageFunctor k (expProjection f)).obj L
  let π := directImageFunctor k (expProjection f)
  let J := (directImageFunctor k (expCoverMap hl)).obj I'
  obtain ⟨_, _, -⟩ := resolution_spec k D
  have : CochainComplex.IsKInjective J := (TopCat.Sheaf.pullbackPushforwardAdjunction
    (ModuleCat.{0} k) (expCoverMap hl)).isKInjective_mapHomologicalComplex_obj I'
  have hη {Z : SheafComplex k (expCover f)} (b : (resolution k _).obj D ⟶ Z) :
      a.homEquiv L Z ((toResolution k _).app D ≫ b) = (toCoverDirectImage k f).app L ≫ π.map b :=
    (a.homEquiv_unit _ _ _).trans ((congrArg (a.unit.app L ≫ ·) (π.map_comp _ _)).trans
      (Category.assoc _ _ _).symm)
  obtain ⟨Z, v, n, hv, ⟨hn⟩, rfl⟩ := exists_homotopy_of_comp_eq ((toResolution k _).app D)
    (e := e) (e' := e') ((a.homEquiv L J).injective ((hη e).trans ((w.trans w'.symm).trans
      (hη e').symm)))
  refine Q_map_restrictCone_eq h w w' (v := π.map v) ?_ (coverHomotopy hl hn)
    ((coverHom_add hl _ _).trans (congrArg (· + _) (map_comp_coverHom hl _ _).symm))
  exact (hη v).symm.trans ((congrArg (a.homEquiv L Z) hv).trans
    ((a.homEquiv_unit _ _ _).trans (by simp)))

end Extension

namespace CycleResolution

variable {k : Type} [CommRing k] {U P U' P' : TopCat.{0}} {f : U → ℂ} {L : SheafComplex k U}
  (R : CycleResolution k f L) (i : P ⟶ U) {f' : U' → ℂ} {L' : SheafComplex k U'}
  (R' : CycleResolution k f' L') {G : U' ⟶ U} {l : C(expCover f', ℂ)}
  (hl : ∀ y, Complex.exp (l y) = f (G y.1.1)) (c : L ⟶ (directImageFunctor k G).obj L')

/-- Maps of resolutions over a map of complexes. -/
structure Hom where
  /-- The map of the complexes in place of `L`. -/
  s : R.S ⟶ (directImageFunctor k G).obj R'.S
  /-- The map of the complexes in place of the nearby cycles. -/
  t : R.T ⟶ (directImageFunctor k G).obj R'.T
  /-- The map of the resolutions on the covers. -/
  u : R.F ⟶ (directImageFunctor k (expCoverMap hl)).obj R'.F
  ε_comp : R.ε ≫ s = c ≫ (directImageFunctor k G).map R'.ε
  β_comp : R.β ≫ t = s ≫ (directImageFunctor k G).map R'.β
  γ_comp : R.γ ≫ coverHom hl u = t ≫ (directImageFunctor k G).map R'.γ

namespace Hom

variable {R R' hl c} {i} {i' : P' ⟶ U'} {j : P' ⟶ P} (h : j ≫ i = i' ≫ G) (φ : Hom R R' hl c)
  {e : (resolution k _).obj R.F ⟶
    (directImageFunctor k (expCoverMap hl)).obj ((resolution k _).obj R'.F)}

include φ

theorem toDirect_comp (he : (toResolution k _).app R.F ≫ e =
      φ.u ≫ (directImageFunctor k (expCoverMap hl)).map ((toResolution k _).app R'.F)) :
    R.toDirect ≫ coverHom hl e = φ.t ≫ (directImageFunctor k G).map R'.toDirect := by
  rw [toDirect, Category.assoc, map_comp_coverHom, he, ← coverHom_comp_map, ← Category.assoc,
    φ.γ_comp, Category.assoc, ← Functor.map_comp]
  rfl

theorem comp_toDirect_comp (he : (toResolution k _).app R.F ≫ e =
      φ.u ≫ (directImageFunctor k (expCoverMap hl)).map ((toResolution k _).app R'.F)) :
    (R.β ≫ R.toDirect) ≫ coverHom hl e =
      φ.s ≫ (directImageFunctor k G).map (R'.β ≫ R'.toDirect) := by
  rw [Category.assoc, φ.toDirect_comp he, ← Category.assoc, φ.β_comp, Functor.map_comp,
    Category.assoc]

/-- The extension, after the map from the resolution of the first cover. -/
theorem toCoverDirectImage_comp_map_comp (he : (toResolution k _).app R.F ≫ e =
      φ.u ≫ (directImageFunctor k (expCoverMap hl)).map ((toResolution k _).app R'.F)) :
    (toCoverDirectImage k f).app L ≫ coverHom hl ((resolution k _).map R.cover ≫ e) =
      (R.ε ≫ φ.s) ≫ (directImageFunctor k G).map (R'.β ≫ R'.toDirect) := by
  refine (congrArg ((toCoverDirectImage k f).app L ≫ ·) (map_comp_coverHom hl _ _).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ coverHom hl e)
    R.toCoverDirectImage_comp).trans ?_)
  rw [Category.assoc, φ.comp_toDirect_comp he, Category.assoc]

/-- The extension, before the map to the resolution of the second cover. -/
theorem toCoverDirectImage_comp_comp_map {e : (resolution k _).obj
      ((inverseImageFunctor k (expProjection f)).obj L) ⟶
        (directImageFunctor k (expCoverMap hl)).obj
          ((resolution k _).obj ((inverseImageFunctor k (expProjection f')).obj L'))}
    (he : (toCoverDirectImage k f).app L ≫ coverHom hl e =
      c ≫ (directImageFunctor k G).map ((toCoverDirectImage k f').app L')) :
    (toCoverDirectImage k f).app L ≫ coverHom hl (e ≫ (directImageFunctor k (expCoverMap hl)).map
        ((resolution k _).map R'.cover)) =
      (R.ε ≫ φ.s) ≫ (directImageFunctor k G).map (R'.β ≫ R'.toDirect) := by
  refine (congrArg ((toCoverDirectImage k f).app L ≫ ·) (coverHom_comp_map hl _ _).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he).trans ?_)
  refine Eq.trans ?_ (congrArg (· ≫ (directImageFunctor k G).map (R'.β ≫ R'.toDirect))
    φ.ε_comp.symm)
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (c ≫ ·) ?_) (Category.assoc _ _ _).symm)
  refine ((directImageFunctor k G).map_comp _ _).symm.trans ?_
  exact (congrArg _ R'.toCoverDirectImage_comp).trans ((directImageFunctor k G).map_comp _ _)

/-- The map of the middle cones. -/
theorem exists_middle :
    ∃ b : inverseImage k j (R.middle i) ⟶ R'.middle i',
      (inverseImageFunctor k j).map (R.fromCone i) ≫ b =
        restrictCone h φ.s φ.t φ.β_comp ≫ R'.fromCone i' ∧
      DerivedCategory.Q.map ((inverseImageFunctor k j).map (R.fromCycles i) ≫ b) =
        DerivedCategory.Q.map (vanishingCyclesMap k h hl c ≫ R'.fromCycles i') := by
  obtain ⟨_, _, -⟩ := resolution_spec k R.F
  obtain ⟨-, -, _, hX⟩ := resolution_spec k R'.F
  have b := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) (expCoverMap hl)
  have : CochainComplex.IsKInjective ((directImageFunctor k (expCoverMap hl)).obj
    ((resolution k _).obj R'.F)) := b.isKInjective_mapHomologicalComplex_obj _
  obtain ⟨e, he⟩ := exists_extension ((toResolution k _).app R.F)
    (fun n => b.map_injective _ (hX n))
    (φ.u ≫ (directImageFunctor k (expCoverMap hl)).map ((toResolution k _).app R'.F))
  have w : R.β ≫ φ.t ≫ (directImageFunctor k G).map R'.toDirect =
      φ.s ≫ (directImageFunctor k G).map (R'.β ≫ R'.toDirect) := by
    rw [← φ.toDirect_comp he, ← φ.comp_toDirect_comp he, Category.assoc]
  refine ⟨restrictCone h φ.s (coverHom hl e) (φ.comp_toDirect_comp he), ?_, ?_⟩
  · refine (imageConeMap_comp_restrictCone h _ _ w (Category.id_comp _)
      (φ.toDirect_comp he)).trans ?_
    exact (restrictCone_comp_imageConeMap h φ.β_comp _ w
      ((congrArg (φ.s ≫ ·) ((directImageFunctor k G).map_id _)).trans (Category.comp_id _))
        rfl).symm
  · have w₂ := φ.toCoverDirectImage_comp_comp_map (exists_resolution_map k hl c).choose_spec
    refine (congrArg DerivedCategory.Q.map (imageConeMap_comp_restrictCone h _ _
      (φ.toCoverDirectImage_comp_map_comp he) rfl (map_comp_coverHom hl _ _))).trans ?_
    refine (Q_map_restrictCone_eq_of_extension h hl _ w₂).trans (congrArg DerivedCategory.Q.map ?_)
    exact (restrictCone_comp_imageConeMap h (exists_resolution_map k hl c).choose_spec _ w₂
      φ.ε_comp.symm (coverHom_comp_map hl _ _)).symm

/-- **The isomorphism with the cone of a resolution is natural** for pull back. -/
theorem derivedMap_iso : derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) j) (R.iso i).hom ≫
      DerivedCategory.Q.map (restrictCone h φ.s φ.t φ.β_comp) =
    DerivedCategory.Q.map (vanishingCyclesMap k h hl c) ≫ (R'.iso i').hom := by
  obtain ⟨b, h₁, h₂⟩ := φ.exists_middle h
  let F := TopCat.Sheaf.pullback (ModuleCat.{0} k) j
  have e₁ := congrArg DerivedCategory.Q.map h₁
  have e₂ : derivedMap F (R.iso i).hom ≫ DerivedCategory.Q.map
      ((inverseImageFunctor k j).map (R.fromCone i)) =
        DerivedCategory.Q.map ((inverseImageFunctor k j).map (R.fromCycles i)) := by
    rw [← derivedMap_map, ← derivedMap_map, ← derivedMap_comp]
    exact congrArg (derivedMap F) (by simp [iso])
  have e₃ : (R'.iso i').hom ≫ DerivedCategory.Q.map (R'.fromCone i') =
      DerivedCategory.Q.map (R'.fromCycles i') := by simp [iso]
  refine (cancel_mono (DerivedCategory.Q.map (R'.fromCone i'))).1 ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((congrArg (_ ≫ ·) e₃).symm.trans
    (Category.assoc _ _ _).symm))
  refine (congrArg (derivedMap F (R.iso i).hom ≫ ·) ((DerivedCategory.Q.map_comp _ _).symm.trans
    (e₁.symm.trans (DerivedCategory.Q.map_comp _ _)))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ DerivedCategory.Q.map b) e₂).trans ?_)
  exact (DerivedCategory.Q.map_comp _ _).symm.trans (h₂.trans (DerivedCategory.Q.map_comp _ _))

end Hom

end CycleResolution

end FurtherTheory.LagrangianFloer

end
