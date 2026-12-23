/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.PushforwardModule
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Comparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Exact
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageTriangulated
import Canon.Lemmas.LanglandsSatake.CupProduct.AdjunctionMaps

/-!
# Traces along a closed immersion

Let `g : X ⟶ Y` be a closed immersion of codimension `d` of smooth schemes over an algebraically
closed field of characteristic zero. The extraordinary inverse image is the derived inverse image
shifted by `-d`, and it is right adjoint to `g_*`; the counit gives maps `g_* Lg^* M ⟶ M⟦d⟧`,
natural in the module `M`.

## Main results

* `LanglandsSatake.exists_traces`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  DerivedCategory

namespace LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  {d : ℤ} (hd : ∀ p, dimensionPairLocus g p ≠ ⊥ → (p.2 : ℤ) = p.1 + d)

omit [IsAlgClosed k] [CharZero k] [IsClosedImmersion g.left]
  [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] in
include hd in
/-- Along a map of constant codimension `d` the extraordinary inverse image is the derived inverse
image shifted by `-d`. -/
theorem nonempty_shriekPullback_iso_shift :
    Nonempty (shriekPullback g ≅ derivedInverseImage g ⋙ shiftFunctor _ (-d)) := by
  have : CompactSpace X.left := compactSpace_of_quasiCompact X
  let : ∀ p, HasDerivedCategory (SheafOfModules.{u}
      (restrictSheafRing (dimensionPairLocus g p) (differentialOperatorSheaf X))) :=
    fun _ => HasDerivedCategory.standard _
  exact ⟨Functor.isoWhiskerLeft (derivedInverseImage g)
    (componentShiftCongr (pairwise_disjoint_dimensionPairLocus g) (iSup_dimensionPairLocus g)
      (fun p hp => by
        have := hd p hp
        show (p.1 : ℤ) - p.2 = -d
        omega) ≪≫ componentShiftConstIso _ _ _)⟩

include hd in
/-- **Traces along a closed immersion** of codimension `d`: maps `g_* Lg^* M ⟶ M⟦d⟧`, natural in the
module `M`, through which shifted maps into `g_* Lg^* M` from an image `g_* W` are those from `W`
into `Lg^* M`. -/
theorem exists_traces :
    ∃ δ : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf Y), ShiftedHom
        ((pushforwardDModule g).mapDerivedCategory.obj
          ((derivedInverseImage g).obj ((singleFunctor _ 0).obj M))) ((singleFunctor _ 0).obj M) d,
      (∀ {M N} (f : M ⟶ N), (pushforwardDModule g).mapDerivedCategory.map
          ((derivedInverseImage g).map ((singleFunctor _ 0).map f)) ≫ δ N =
        δ M ≫ ((singleFunctor _ 0).map f)⟦d⟧' ) ∧
      ∀ (W : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) M {i m : ℤ}
        (h : d + i = m), Function.Bijective
          fun v : ShiftedHom W ((derivedInverseImage g).obj ((singleFunctor _ 0).obj M)) i =>
            (v.map (pushforwardDModule g).mapDerivedCategory).comp (δ M) h := by
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Y)
  have hf : Topology.IsClosedEmbedding g.left.base := g.left.isClosedEmbedding
  have hT := isAnnihilated_sheafTensor_transferBimoduleLeft g
  have : PreservesFiniteLimits (transferBimoduleLeft g).embeddingImage :=
    ‹PreservesFiniteLimits (pushforwardDModule g)›
  have : PreservesFiniteColimits (transferBimoduleLeft g).embeddingImage :=
    ‹PreservesFiniteColimits (pushforwardDModule g)›
  let adj := (transferBimoduleLeft g).derivedEmbeddingAdjunction hf hT
  obtain ⟨e⟩ := SixOperations.nonempty_minusEmbeddingRestrictionShriekIso g
    (functionSetting_isSheaf g) (isPresentedByPullbacks_transferBimoduleLeft g)
    fun p _ => nonempty_isoOn_topBimodule_of_isClosedImmersion g p
  obtain ⟨e'⟩ := nonempty_shriekPullback_iso_shift g hd
  let L := derivedInverseImage g
  let E : L ≅ shiftFunctor _ d ⋙ shriekPullback g :=
    L.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft L (shiftFunctorCompIsoId _ d (-d)
      (add_neg_cancel d)).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (L.commShiftIso d).symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ e'.symm
  have hJ (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
      TStructure.t.minus (((singleFunctor _ 0).obj M)⟦d⟧) := by
    have : TStructure.t.IsLE ((singleFunctor _ 0).obj M) 0 := inferInstance
    exact ⟨0 - d, TStructure.t.isLE_shift _ 0 d (0 - d)⟩
  let J := (TStructure.t (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).minus.lift
    (singleFunctor _ 0 ⋙ shiftFunctor _ d) hJ
  let K := singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf Y)) 0 ⋙ shiftFunctor _ d
  let ι : J ⋙ TStructure.t.minus.ι ≅ K := ObjectProperty.liftCompιIso _ K hJ
  let κ : singleFunctor _ 0 ⋙ L ≅ singleFunctor _ 0 ⋙ shiftFunctor _ d ⋙
      kInjectiveDerived (transferBimoduleLeft g).embeddingRestriction :=
    Functor.isoWhiskerLeft _ E ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ι.symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft J e.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ι _ ≪≫ Functor.associator _ _ _
  exact exists_natural_maps_of_adjunction adj (singleFunctor _ 0 ⋙ L) (singleFunctor _ 0) κ

end LanglandsSatake

end
