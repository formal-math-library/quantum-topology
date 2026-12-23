/-
Exact functors on morphisms of the derived category between complexes.
-/
import Canon.FurtherTheory.LagrangianFloer.VanishingMap
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Split.PieceSheaves
import Canon.Lemmas.MicrolocalSheaf.Derived.StalkGerm
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Exact functors on morphisms of the derived category

An exact functor takes a morphism of the derived category between two complexes to a morphism
between their images.

## Main definitions

* `FurtherTheory.LagrangianFloer.derivedMap F φ`: the functor on the morphism `φ`.
* `FurtherTheory.LagrangianFloer.inverseImageInvIso x K`: inverse image along a homeomorphism and
  back.

## Main results

* `FurtherTheory.LagrangianFloer.derivedMap_natural`: naturality in the functor.
* `FurtherTheory.LagrangianFloer.isEmpty_of_inverseImage_single_iso`: the inverse image of the
  constant sheaf is not zero.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal

noncomputable section

namespace FurtherTheory.LagrangianFloer

section Derived

variable {C D E : Type*} [Category C] [Abelian C] [HasDerivedCategory C] [Category D] [Abelian D]
  [HasDerivedCategory D] [Category E] [Abelian E] [HasDerivedCategory E] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] (H : D ⥤ E) [H.Additive]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H] {K V W : CochainComplex C ℤ}

/-- An exact functor on a morphism of the derived category between two complexes. -/
def derivedMap (φ : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj V) :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj K) ⟶
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj V) :=
  F.mapDerivedCategoryFactors.inv.app K ≫ F.mapDerivedCategory.map φ ≫
    F.mapDerivedCategoryFactors.hom.app V

/-- The functor respects composition. -/
theorem derivedMap_comp (φ : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj V)
    (ψ : DerivedCategory.Q.obj V ⟶ DerivedCategory.Q.obj W) :
    derivedMap F (φ ≫ ψ) = derivedMap F φ ≫ derivedMap F ψ := by
  simp [derivedMap]

/-- The functor respects identities. -/
theorem derivedMap_id : derivedMap F (𝟙 (DerivedCategory.Q.obj K)) = 𝟙 _ := by
  simp [derivedMap]

/-- The functor on a map of complexes. -/
theorem derivedMap_map (f : K ⟶ V) : derivedMap F (DerivedCategory.Q.map f) =
    DerivedCategory.Q.map ((F.mapHomologicalComplex _).map f) := by
  have h := F.mapDerivedCategoryFactors.hom.naturality f
  simp only [Functor.comp_map] at h
  rw [derivedMap, h]
  simp

/-- An exact functor on an isomorphism of the derived category between two complexes. -/
@[simps]
def derivedIso (φ : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj V) :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj K) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj V) where
  hom := derivedMap F φ.hom
  inv := derivedMap F φ.inv
  hom_inv_id := by rw [← derivedMap_comp, φ.hom_inv_id, derivedMap_id]
  inv_hom_id := by rw [← derivedMap_comp, φ.inv_hom_id, derivedMap_id]

/-- Two exact functors one after the other. -/
theorem derivedMap_derivedMap (φ : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj V) :
    derivedMap H (derivedMap F φ) = derivedMap (F ⋙ H) φ := by
  obtain ⟨W, s, hs, g, rfl⟩ := DerivedCategory.right_fac φ
  have h {K V : CochainComplex C ℤ} (f : K ⟶ V) : derivedMap H (derivedMap F
      (DerivedCategory.Q.map f)) = derivedMap (F ⋙ H) (DerivedCategory.Q.map f) := by
    rw [derivedMap_map, derivedMap_map, derivedMap_map]
    rfl
  have : IsIso (derivedMap (F ⋙ H) (DerivedCategory.Q.map s)) :=
    (derivedIso (F ⋙ H) (asIso (DerivedCategory.Q.map s))).isIso_hom
  refine (cancel_epi (derivedMap (F ⋙ H) (DerivedCategory.Q.map s))).1 ?_
  refine Eq.trans ?_ (derivedMap_comp (F ⋙ H) _ _)
  rw [IsIso.hom_inv_id_assoc, ← h g, ← h s]
  exact (derivedMap_comp H _ _).symm.trans (congrArg (derivedMap H)
    ((derivedMap_comp F _ _).symm.trans (by rw [IsIso.hom_inv_id_assoc])))

variable {F} {G : C ⥤ D} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- A natural transformation of exact functors is natural for maps of complexes. -/
theorem map_comp_derivedMap (α : F ⟶ G) (f : K ⟶ V) :
    DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α _).app K) ≫
        derivedMap G (DerivedCategory.Q.map f) =
      derivedMap F (DerivedCategory.Q.map f) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α _).app V) := by
  rw [derivedMap_map, derivedMap_map, ← Functor.map_comp, ← Functor.map_comp,
    (NatTrans.mapHomologicalComplex α _).naturality]

/-- A natural transformation of exact functors is natural for morphisms of the derived category. -/
theorem derivedMap_natural (α : F ⟶ G) (φ : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj V) :
    DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α _).app K) ≫ derivedMap G φ =
      derivedMap F φ ≫ DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α _).app V) := by
  obtain ⟨W, s, hs, g, rfl⟩ := DerivedCategory.right_fac φ
  have : IsIso (derivedMap F (DerivedCategory.Q.map s)) :=
    (derivedIso F (asIso (DerivedCategory.Q.map s))).isIso_hom
  rw [← cancel_epi (derivedMap F (DerivedCategory.Q.map s)), ← Category.assoc,
    ← map_comp_derivedMap, Category.assoc, ← Category.assoc (derivedMap F _), ← derivedMap_comp,
    ← derivedMap_comp, IsIso.hom_inv_id_assoc, map_comp_derivedMap]

end Derived

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {k : Type} [Ring k] {X S : TopCat.{0}}

/-- The inverse image along the identity is the identity. -/
def sheafPullbackId (k : Type) [Ring k] (X : TopCat.{0}) :
    TopCat.Sheaf.pullback (ModuleCat.{0} k) (𝟙 X) ≅ 𝟭 _ :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) (𝟙 X)).ofNatIsoRight
    (NatIso.ofComponents fun _ => Iso.refl _)).leftAdjointUniq Adjunction.id

/-- The inverse image along a homeomorphism and back. -/
def inverseImageInvIso (x : S ⟶ X) [IsIso x] (K : CochainComplex (X.Sheaf (ModuleCat.{0} k)) ℤ) :
    inverseImage k (inv x) (inverseImage k x K) ≅ K :=
  (NatIso.mapHomologicalComplex (sheafPullbackComp k (inv x) x ≪≫
    eqToIso (by rw [IsIso.inv_hom_id]) ≪≫ sheafPullbackId k X) (ComplexShape.up ℤ)).app K

/-- The inverse image of the constant sheaf in one degree has cohomology in this degree. -/
theorem isEmpty_of_inverseImage_single_iso [Nontrivial k] {x : S ⟶ X} {d : ℤ}
    {V : CochainComplex (S.Sheaf (ModuleCat.{0} k)) ℤ}
    (e : DerivedCategory.Q.obj (inverseImage k x ((CochainComplex.singleFunctor _ d).obj
      (FarTopology.SkeinFloer.rankOneSheaf k X))) ≅ DerivedCategory.Q.obj V)
    (hV : IsZero (V.homology d)) : IsEmpty S := by
  refine ⟨fun s => ?_⟩
  let F := TopCat.Sheaf.pullback (ModuleCat.{0} k) x
  let A := FarTopology.SkeinFloer.rankOneSheaf k X
  let H := HomologicalComplex.homologyFunctor (S.Sheaf (ModuleCat.{0} k)) (ComplexShape.up ℤ) d
  have e₁ : F.obj A ≅ V.homology d :=
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) d (F.obj A)).symm ≪≫
      H.mapIso ((HomologicalComplex.singleMapHomologicalComplex F _ d).app A).symm ≪≫
      ((DerivedCategory.homologyFunctorFactors _ d).app _).symm ≪≫
      (DerivedCategory.homologyFunctor _ d).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors _ d).app _
  have := isIso_pullbackStalkHom x A s
  have h : Subsingleton ((moduleStalk k (x s)).obj A) := ModuleCat.subsingleton_of_isZero
    (((moduleStalk k s).map_isZero (hV.of_iso e₁)).of_iso (asIso (pullbackStalkHom x A s)))
  exact one_ne_zero ((FarTopology.SkeinFloer.bijective_smul_germ_rankOneSection (R := k) (x s)).1
    (a₁ := 1) (a₂ := 0) (h.elim _ _))

end FurtherTheory.LagrangianFloer

end
