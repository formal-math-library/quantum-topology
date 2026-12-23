/-
Maps of cones of inverse images of complexes of sheaves.
-/
import Canon.FurtherTheory.LagrangianFloer.VanishingMap
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.TrivialCofibration
import Canon.Lemmas.ClassicalLanglands.Koszul.Resolution
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CycleResolution

/-!
# Cones of inverse images

The maps of cones of inverse images along a commutative square compose with the maps of cones of
commutative squares of complexes of sheaves.  In the derived category they do not depend on the
choice of extensions to resolutions.

## Main results

* `FurtherTheory.LagrangianFloer.Q_map_restrictCone_eq`: the map of cones for two extensions.
-/

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

section Cone

variable {C : Type*} [Category C] [Abelian C] {K L K' L' M : CochainComplex C ℤ} (φ : K ⟶ L)
  (φ' : K' ⟶ L')

/-- Two maps of cones are equal in the derived category if they differ by a map which vanishes
there and factors through a quotient. -/
theorem Q_map_mappingCone_map_eq (a : K ⟶ K') {b b' : L ⟶ L'} (comm : φ ≫ b = a ≫ φ')
    (comm' : φ ≫ b' = a ≫ φ') (v : L ⟶ M) (t : M ⟶ L') (hv : φ ≫ v = 0)
    (ht : DerivedCategory.Q.map t = 0) (h : b = v ≫ t + b') :
    DerivedCategory.Q.map (CochainComplex.mappingCone.map φ φ' a b comm) =
      DerivedCategory.Q.map (CochainComplex.mappingCone.map φ φ' a b' comm') := by
  have e : CochainComplex.mappingCone.map φ φ' a b comm =
      CochainComplex.mappingCone.desc φ 0 v (by simp [hv]) ≫ t ≫
        CochainComplex.mappingCone.inr φ' + CochainComplex.mappingCone.map φ φ' a b' comm' := by
    subst h
    ext n
    simp [CochainComplex.mappingCone.ext_from_iff _ _ _ rfl, CochainComplex.mappingCone.map]
  rw [e, Functor.map_add, Functor.map_comp, Functor.map_comp, ht, Limits.zero_comp,
    Limits.comp_zero, zero_add]

variable {D : Type*} [Category D] [Abelian D] (H : C ⥤ D) [H.Additive]

/-- The map from the image of a cone to the cone of a map to which the image of the arrow maps. -/
def coneImageMap {Y Z : CochainComplex D ℤ} {ψ : Y ⟶ Z}
    (p : (H.mapHomologicalComplex _).obj K ⟶ Y) (q : (H.mapHomologicalComplex _).obj L ⟶ Z)
    (w : (H.mapHomologicalComplex _).map φ ≫ q = p ≫ ψ) :
    (H.mapHomologicalComplex _).obj (CochainComplex.mappingCone φ) ⟶
      CochainComplex.mappingCone ψ :=
  (CochainComplex.mappingCone.mapHomologicalComplexIso φ H).hom ≫
    CochainComplex.mappingCone.map _ _ p q w

variable {φ φ'} in
theorem map_comp_coneImageMap {Y Z : CochainComplex D ℤ} {ψ : Y ⟶ Z} {a : K ⟶ K'} {b : L ⟶ L'}
    (comm : φ ≫ b = a ≫ φ') {p : (H.mapHomologicalComplex _).obj K' ⟶ Y}
    {q : (H.mapHomologicalComplex _).obj L' ⟶ Z}
    (w : (H.mapHomologicalComplex _).map φ' ≫ q = p ≫ ψ)
    {p' : (H.mapHomologicalComplex _).obj K ⟶ Y} {q' : (H.mapHomologicalComplex _).obj L ⟶ Z}
    (w' : (H.mapHomologicalComplex _).map φ ≫ q' = p' ≫ ψ)
    (hp : (H.mapHomologicalComplex _).map a ≫ p = p')
    (hq : (H.mapHomologicalComplex _).map b ≫ q = q') :
    (H.mapHomologicalComplex _).map (CochainComplex.mappingCone.map φ φ' a b comm) ≫
      coneImageMap φ' H p q w = coneImageMap φ H p' q' w' := by
  subst hp hq
  rw [coneImageMap, ← Category.assoc, CochainComplex.map_mappingCone_map_comp_iso, Category.assoc,
    ← CochainComplex.mappingCone.map_comp]
  rfl

variable {φ} in
theorem coneImageMap_comp {Y Z Y' Z' : CochainComplex D ℤ} {ψ : Y ⟶ Z} {ψ' : Y' ⟶ Z'}
    {p : (H.mapHomologicalComplex _).obj K ⟶ Y} {q : (H.mapHomologicalComplex _).obj L ⟶ Z}
    (w : (H.mapHomologicalComplex _).map φ ≫ q = p ≫ ψ) {a : Y ⟶ Y'} {b : Z ⟶ Z'}
    (comm : ψ ≫ b = a ≫ ψ') {p' : (H.mapHomologicalComplex _).obj K ⟶ Y'}
    {q' : (H.mapHomologicalComplex _).obj L ⟶ Z'}
    (w' : (H.mapHomologicalComplex _).map φ ≫ q' = p' ≫ ψ') (hp : p ≫ a = p') (hq : q ≫ b = q') :
    coneImageMap φ H p q w ≫ CochainComplex.mappingCone.map ψ ψ' a b comm =
      coneImageMap φ H p' q' w' := by
  subst hp hq
  rw [coneImageMap, Category.assoc, ← CochainComplex.mappingCone.map_comp]
  rfl

variable {φ φ'} in
/-- Maps of cones form a commutative square if the maps of sources and of targets do. -/
theorem coneImageMap_square {Y Z Y' Z' : CochainComplex D ℤ} {ψ : Y ⟶ Z} {ψ' : Y' ⟶ Z'} {a : K ⟶ K'}
    {b : L ⟶ L'} (comm : φ ≫ b = a ≫ φ') {p : (H.mapHomologicalComplex _).obj K ⟶ Y}
    {q : (H.mapHomologicalComplex _).obj L ⟶ Z}
    (w : (H.mapHomologicalComplex _).map φ ≫ q = p ≫ ψ)
    {p' : (H.mapHomologicalComplex _).obj K' ⟶ Y'} {q' : (H.mapHomologicalComplex _).obj L' ⟶ Z'}
    (w' : (H.mapHomologicalComplex _).map φ' ≫ q' = p' ≫ ψ') {a' : Y ⟶ Y'} {b' : Z ⟶ Z'}
    (comm' : ψ ≫ b' = a' ≫ ψ') (hp : (H.mapHomologicalComplex _).map a ≫ p' = p ≫ a')
    (hq : (H.mapHomologicalComplex _).map b ≫ q' = q ≫ b') :
    (H.mapHomologicalComplex _).map (CochainComplex.mappingCone.map φ φ' a b comm) ≫
        coneImageMap φ' H p' q' w' =
      coneImageMap φ H p q w ≫ CochainComplex.mappingCone.map ψ ψ' a' b' comm' := by
  have e : (H.mapHomologicalComplex _).map φ ≫ q ≫ b' = (p ≫ a') ≫ ψ' := by
    rw [← Category.assoc, w, Category.assoc, comm', Category.assoc]
  exact (map_comp_coneImageMap H comm w' e hp hq).trans (coneImageMap_comp H w comm' e rfl rfl).symm

end Cone

variable {k : Type} [CommRing k] {U U' P P' : TopCat.{0}} {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P}
  {G : U' ⟶ U} (h : j ≫ i = i' ≫ G)

section

variable {A B A₁ B₁ : SheafComplex k U} {a : A ⟶ B} {a₁ : A₁ ⟶ B₁}
  {A' B' A₁' B₁' : SheafComplex k U'} {a' : A' ⟶ B'} {a₁' : A₁' ⟶ B₁'}

theorem imageConeMap_comp_restrictCone {x : A ⟶ A₁} {y : B ⟶ B₁} (hxy : a ≫ y = x ≫ a₁)
    {s : A₁ ⟶ (directImageFunctor k G).obj A'} {t : B₁ ⟶ (directImageFunctor k G).obj B'}
    (w : a₁ ≫ t = s ≫ (directImageFunctor k G).map a') {s' : A ⟶ (directImageFunctor k G).obj A'}
    {t' : B ⟶ (directImageFunctor k G).obj B'} (w' : a ≫ t' = s' ≫ (directImageFunctor k G).map a')
    (hs : x ≫ s = s') (ht : y ≫ t = t') :
    (inverseImageFunctor k j).map (imageConeMap i x y hxy) ≫ restrictCone h s t w =
      restrictCone h s' t' w' :=
  map_comp_coneImageMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) j) _ _ _
    ((map_comp_restrictHom h x s).trans (congrArg _ hs))
    ((map_comp_restrictHom h y t).trans (congrArg _ ht))

theorem restrictCone_comp_imageConeMap {s : A ⟶ (directImageFunctor k G).obj A'}
    {t : B ⟶ (directImageFunctor k G).obj B'} (w : a ≫ t = s ≫ (directImageFunctor k G).map a')
    {x : A' ⟶ A₁'} {y : B' ⟶ B₁'} (hxy : a' ≫ y = x ≫ a₁')
    {s' : A ⟶ (directImageFunctor k G).obj A₁'} {t' : B ⟶ (directImageFunctor k G).obj B₁'}
    (w' : a ≫ t' = s' ≫ (directImageFunctor k G).map a₁')
    (hs : s ≫ (directImageFunctor k G).map x = s') (ht : t ≫ (directImageFunctor k G).map y = t') :
    restrictCone h s t w ≫ imageConeMap i' x y hxy = restrictCone h s' t' w' :=
  coneImageMap_comp (TopCat.Sheaf.pullback (ModuleCat.{0} k) j) _ _ _
    ((restrictHom_comp_map h s x).trans (congrArg _ hs))
    ((restrictHom_comp_map h t y).trans (congrArg _ ht))

variable {Z : SheafComplex k U}

theorem restrictHom_add (s t : A ⟶ (directImageFunctor k G).obj A') :
    restrictHom k h (s + t) = restrictHom k h s + restrictHom k h t := by
  have e : ((imageAdjunction k G).homEquiv _ _).symm (s + t) =
      ((imageAdjunction k G).homEquiv _ _).symm s +
        ((imageAdjunction k G).homEquiv _ _).symm t := by
    simp only [Adjunction.homEquiv_counit, Functor.map_add, Preadditive.add_comp]
  refine (congrArg (fun x => (pullbackSquareIso k h).hom.app A ≫ (inverseImageFunctor k i').map x)
    e).trans ?_
  exact (congrArg ((pullbackSquareIso k h).hom.app A ≫ ·)
    ((inverseImageFunctor k i').map_add)).trans (Preadditive.comp_add _ _ _ _ _ _)

/-- Maps homotopic to zero restrict to zero in the derived category. -/
theorem Q_map_restrictHom_eq_zero {n : Z ⟶ (directImageFunctor k G).obj B'} (hn : Homotopy n 0) :
    DerivedCategory.Q.map (restrictHom k h n) = 0 := by
  let F := TopCat.Sheaf.pullback (ModuleCat.{0} k) G
  let F' := TopCat.Sheaf.pullback (ModuleCat.{0} k) i'
  have e : ((imageAdjunction k G).homEquiv _ _).symm n =
      (inverseImageFunctor k G).map n ≫ (imageAdjunction k G).counit.app B' :=
    (imageAdjunction k G).homEquiv_counit _ _ _
  have H : Homotopy (((imageAdjunction k G).homEquiv _ _).symm n) 0 :=
    (Homotopy.ofEq e).trans (((F.mapHomotopy hn).compRight _).trans (Homotopy.ofEq (by simp)))
  refine (DerivedCategory.Q_map_eq_of_homotopy _ ((F'.mapHomotopy H).compLeft
    ((pullbackSquareIso k h).hom.app Z))).trans ?_
  rw [Functor.map_zero, Limits.comp_zero, Functor.map_zero]
  rfl

/-- **The map of cones for two maps of the targets** which differ, on a quotient, by a map homotopic
to zero, is the same in the derived category. -/
theorem Q_map_restrictCone_eq {s : A ⟶ (directImageFunctor k G).obj A'}
    {t t' : B ⟶ (directImageFunctor k G).obj B'} (w : a ≫ t = s ≫ (directImageFunctor k G).map a')
    (w' : a ≫ t' = s ≫ (directImageFunctor k G).map a') {v : B ⟶ Z}
    {n : Z ⟶ (directImageFunctor k G).obj B'} (hv : a ≫ v = 0) (hn : Homotopy n 0)
    (ht : t = v ≫ n + t') :
    DerivedCategory.Q.map (restrictCone h s t w) =
      DerivedCategory.Q.map (restrictCone h s t' w') := by
  refine (Functor.map_comp _ _ _).trans
    (Eq.trans (congrArg (_ ≫ ·) ?_) (Functor.map_comp _ _ _).symm)
  refine Q_map_mappingCone_map_eq _ _ _ _ _ ((inverseImageFunctor k j).map
    ((inverseImageFunctor k i).map v)) (restrictHom k h n) ?_ (Q_map_restrictHom_eq_zero h hn) ?_
  · rw [← Functor.map_comp, ← Functor.map_comp, hv, Functor.map_zero, Functor.map_zero]
  · rw [ht, restrictHom_add]
    exact congrArg (· + _) (map_comp_restrictHom h v n).symm

end

section Extension

variable {C : Type*} [Category C] [Abelian C] {K L I : CochainComplex C ℤ}

/-- Two maps to a K-injective complex which agree on a quasi-isomorphic subcomplex differ, on the
quotient, by a map homotopic to zero. -/
theorem exists_homotopy_of_comp_eq (η : K ⟶ L) [Mono η] [QuasiIso η] [I.IsKInjective] {e e' : L ⟶ I}
    (h : η ≫ e = η ≫ e') : ∃ (Z : CochainComplex C ℤ) (v : L ⟶ Z) (n : Z ⟶ I), η ≫ v = 0 ∧
      Nonempty (Homotopy n 0) ∧ e = v ≫ n + e' := by
  refine ⟨cokernel η, cokernel.π η,
    cokernel.desc η (e - e') (by rw [Preadditive.comp_sub, h, sub_self]), cokernel.condition η,
    ⟨CochainComplex.IsKInjective.homotopyZero _
      ((CochainComplex.quasiIso_iff_acyclic_cokernel η).1 inferInstance)⟩, ?_⟩
  rw [cokernel.π_desc, sub_add_cancel]

end Extension

end FurtherTheory.LagrangianFloer

end
