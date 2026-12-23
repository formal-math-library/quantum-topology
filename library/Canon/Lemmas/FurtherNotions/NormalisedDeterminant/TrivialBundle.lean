import Canon.Lemmas.ClassicalLanglands.BunDeterminant.PerfectTwist
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.Modules
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Unit
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunNormalised
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunTwistClass
import Canon.Lemmas.FurtherProofs.BundleProducts.TrivialPoint
import Canon.Lemmas.FurtherProofs.SemistableCriterion.TrivialBundle

/-!
# Normalised determinants and the trivial bundle

On a smooth projective curve the fixed line `D(V ⊗ L)` is the determinant of cohomology at the
trivial bundle. So the normalised determinant bundle is `P ↦ D(V_P ⊗ L)` divided by its value at the
trivial bundle, and it is trivial at each family that has a section. For the adjoint representation
without a twist its value at `P` is `D(ad P)` divided by `D(ad P₀)` for the trivial bundle `P₀`.

## Main statements

* `FurtherNotions.NormalisedDet.nonempty_value_iso_of_section`.
* `FurtherNotions.NormalisedDet.nonempty_iso_tensor_trivialPoint`.
* `FurtherNotions.NormalisedDet.nonempty_adjoint_iso`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.DetCohomology AlgebraicGeometry.StackModule ClassicalLanglands
open scoped MonObj

namespace FurtherNotions.NormalisedDet

/-- A module with a global frame is free. -/
theorem nonempty_freeModule_iso_of_isFrame {X : Scheme.{u}} {M : X.Modules} {n : ℕ}
    {e : Fin n → Γ(M, ⊤)} (he : CurveBridge.IsFrame M e) :
    Nonempty (Scheme.Modules.freeModule X (ULift.{u} (Fin n)) ≅ M) := by
  refine SheafOfModules.nonempty_iso_free_of_bijective M
    (fun i => PresheafOfModules.sectionsMk (fun U => M.presheaf.map (homOfLE le_top).op (e i.down))
      fun U U' f => ?_) fun U => ?_
  · exact (ConcreteCategory.congr_hom (M.presheaf.map_comp _ _) _).symm
  · obtain ⟨hinj, hsurj⟩ := he U.unop le_top
    refine ⟨fun c c' h => funext fun i => congrFun
        (hinj (a₁ := fun j => c ⟨j⟩) (a₂ := fun j => c' ⟨j⟩) ?_) i.down, fun t => ?_⟩
    · exact (Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl).symm.trans
          (h.trans (Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl))
    · obtain ⟨c, hc⟩ := hsurj t
      exact ⟨fun i => c i.down, (Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl).trans hc⟩

section Section

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))} {L : C.left.Modules}
  {a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
  {σ : C ⊗ a.base ⟶ a.torsor.tot} (hσ : σ ≫ a.torsor.proj = 𝟙 _)

include hσ in
/-- For a family with a section, `V_P ⊗ L` is the inverse image of `O^n ⊗ L` on the curve. -/
theorem nonempty_model_iso_of_section (hL : L.IsVectorBundle) (V : FDComod.{u, u} k H) :
    Nonempty ((Scheme.Modules.pullback (totalMap C.hom (Bun.toPoint a))).obj
        (Bun.trivialModel C (Module.finrank k V) L) ≅ Bun.twistedBundle V L a) := by
  obtain ⟨e, he⟩ := SchemeTorsor.exists_isFrame_of_section hσ V
  obtain ⟨t⟩ := nonempty_freeModule_iso_of_isFrame he
  have h : IsIso (Scheme.Modules.freeTwistMap (totalMap C.hom (Bun.toPoint a))
      (pullback.fst C.hom (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom)
      (totalMap_fst (Bun.toPoint a)) t.hom L) :=
    IsIso.comp_isIso' ((Scheme.Modules.isVectorBundle_freeModule _ _).isIso_tensorPullback _
      (hL.pullback _)) (Scheme.Modules.tensorMap_isIso _ _ inferInstance inferInstance)
  exact ⟨@asIso _ _ _ _ _ h⟩

variable [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom]

include hσ in
/-- For a family with a section, `D(V_P ⊗ L)` is the inverse image of the fixed line. -/
theorem nonempty_det_iso_of_section (hL : L.IsVectorBundle) (V : FDComod.{u, u} k H) :
    Nonempty ((Bun.detCohomologyModule V L).obj a ≅
      (Scheme.Modules.pullback a.base.hom).obj (Bun.trivialDet C V L)) := by
  obtain ⟨t⟩ := nonempty_model_iso_of_section hσ hL V
  have hm : (Bun.trivialModel C (Module.finrank k V) L).IsVectorBundle :=
    (Scheme.Modules.isVectorBundle_freeModule _ _).tensorObj (hL.pullback _)
  obtain ⟨β, -⟩ := existsUnique_isDetBaseChange_curve hm (Bun.toPoint a)
  have := isIso_detCohomologyMap t
  rw [(Bun.isPerfectTwist_curve hL).detCohomologyModule_obj]
  exact ⟨(β ≪≫ asIso (detCohomologyMap t)).symm⟩

include hσ in
/-- **The normalised determinant at a family with a section is trivial.** -/
theorem nonempty_value_iso_of_section (hL : L.IsVectorBundle) (V : FDComod.{u, u} k H) :
    Nonempty ((Bun.normalisedDet V L).obj a ≅ Scheme.Modules.structureModule a.base.left) := by
  rw [(Bun.isPerfectTwist_curve hL).normalisedDet_eq]
  obtain ⟨t⟩ := nonempty_det_iso_of_section hσ hL V
  have hD := Bun.isLocallyFreeOfRank_trivialDet (C := C) V hL
  have := Scheme.Modules.isIso_dualEval (CurveBridge.exists_frame_fin hD)
  have := hD.isVectorBundle.isIso_tensorPullback a.base.hom hD.isVectorBundle.dual
  exact ⟨Scheme.Modules.tensorMapIso t (Iso.refl _) ≪≫
    (asIso (Scheme.Modules.tensorPullback a.base.hom (Bun.trivialDet C V L)
      (Scheme.Modules.dual (Bun.trivialDet C V L)))).symm ≪≫
    (Scheme.Modules.pullback a.base.hom).mapIso
      (asIso (Scheme.Modules.dualEval (Bun.trivialDet C V L))) ≪≫
    @asIso _ _ _ _ (Scheme.Modules.unitPullback a.base.hom)
      (Scheme.Modules.isIso_unitPullback a.base.hom)⟩

end Section

section Trivial

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]

section Twist

variable [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  {L : C.left.Modules}

/-- The fixed line `D(V ⊗ L)` is the determinant of cohomology at the trivial bundle. -/
theorem nonempty_trivialDet_iso (hL : L.IsVectorBundle) (V : FDComod.{u, u} k H) :
    Nonempty (Bun.trivialDet C V L ≅ (Bun.detCohomologyModule V L).obj (Bun.trivialPoint C _)) := by
  obtain ⟨t⟩ := nonempty_det_iso_of_section (a := Bun.trivialPoint C _) (σ := lift (𝟙 _) 1)
    (lift_fst _ _) hL V
  exact ⟨(t ≪≫ (Scheme.Modules.pullbackId _).app _).symm⟩

/-- The dual of `D(V_P ⊗ L)` at the trivial bundle is quasi-coherent. -/
instance isQuasicoherent_dual_trivialPoint (V : FDComod.{u, u} k H) :
    (Scheme.Modules.dual (X := Spec (CommRingCat.of k))
      ((Bun.detCohomologyModule V L).obj (Bun.trivialPoint C _))).IsQuasicoherent :=
  (isInvertible_detCohomology (Bun.isBundleFamily_twistedBundle V L
    (Bun.trivialPoint C _)).exists_resolution).dual.isQuasicoherent

/-- The normalised determinant bundle is `P ↦ D(V_P ⊗ L)` divided by its value at the trivial
bundle. -/
theorem nonempty_iso_tensor_trivialPoint (hL : L.IsVectorBundle) (V : FDComod.{u, u} k H) :
    Nonempty (Bun.normalisedDet V L ≅ (Bun.detCohomologyModule V L).tensor
      (StackModule.const _ (Scheme.Modules.dual
        ((Bun.detCohomologyModule V L).obj (Bun.trivialPoint C _))))) := by
  rw [(Bun.isPerfectTwist_curve hL).normalisedDet_eq]
  obtain ⟨t⟩ := nonempty_trivialDet_iso (C := C) hL V
  have hD := Bun.isLocallyFreeOfRank_trivialDet (C := C) V hL
  have hD' := hD.of_iso t
  obtain ⟨c⟩ := (IsLineBundle.class_eq_iff _ _).1 (constClass_congr
    (π := Bun.toBase (C := C) (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (Scheme.Modules.isLocallyFreeOfRank_one_dual hD)
    (Scheme.Modules.isLocallyFreeOfRank_one_dual hD') (Scheme.Modules.dualMapIso t.symm))
  exact ⟨StackModule.tensorIsoOfIso (Iso.refl _) c⟩

end Twist

section Adjoint

variable [Algebra.FiniteType k H]

attribute [local instance] StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

/-- For the adjoint representation, without a twist, the normalised determinant at `P` is `D(ad P)`
divided by `D(ad P₀)` for the trivial bundle `P₀`. -/
theorem nonempty_adjoint_iso
    (P : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    Nonempty ((Bun.normalisedDet (HopfAlgebra.adjointComodule k H)
        (Scheme.Modules.structureModule C.left)).obj P ≅
      Scheme.Modules.tensorObj (detCohomology C.hom P.base P.torsor.adjointBundle)
        ((Scheme.Modules.pullback P.base.hom).obj (Scheme.Modules.dual
          (detCohomology C.hom (Bun.trivialPoint C _).base
            (Bun.trivialPoint C ((Spec (CommRingCat.of H)).asOver
              (Spec (CommRingCat.of k)))).torsor.adjointBundle)))) := by
  have hO : (Scheme.Modules.structureModule C.left).IsVectorBundle :=
    isVectorBundle_structureModule _
  rw [(Bun.isPerfectTwist_curve hO).normalisedDet_eq]
  obtain ⟨t⟩ := nonempty_trivialDet_iso (C := C) hO (HopfAlgebra.adjointComodule k H)
  let u := fun a =>
    eqToIso ((Bun.isPerfectTwist_curve hO).detCohomologyModule_obj _ a) ≪≫ @asIso _ _ _ _ _
    (isIso_detCohomologyMap (Bun.twistUnitIso (C := C) (HopfAlgebra.adjointComodule k H) a))
  exact ⟨Scheme.Modules.tensorMapIso (u P) ((Scheme.Modules.pullback P.base.hom).mapIso
    (Scheme.Modules.dualMapIso (t ≪≫ u (Bun.trivialPoint C _)).symm))⟩

end Adjoint

end Trivial

end FurtherNotions.NormalisedDet
