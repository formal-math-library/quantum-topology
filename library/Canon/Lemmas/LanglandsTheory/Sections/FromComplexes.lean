import Canon.Lemmas.LanglandsTheory.Sections.PointFamilyFibration
import Canon.Lemmas.LanglandsTheory.SpectralFibre.SectionsToFibre

/-!
# The fibre of the family of complexes over the module without labels

The points over the identity of the module without labels are the dg points of the point, so
complexes are the fibre of the family of complexes over the module.

## Main results

* `LanglandsTheory.Sections.isEquivalence_fromComplexes`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Sections

variable (k : Type u) [Field k] [CharZero k]

omit [CharZero k] in
/-- The points over one identity are the dg points of the point. -/
theorem isIso_identityPointsToDgPoints (r : Fin (HeckeActionOperad.toFinPtd.obj
    (HeckeActionOperad.moduleObject.{u + 1} 0)).card) :
    IsIso (SSet.Subcomplex.lift _ (pointFamily.range_identityPoints_le k r) :
      pointFamily.identityPoints k r ⟶ Prestack.dgPoints (Prestack.point k)) := by
  let ρ : (nerve HeckeOperation.{u}) _⦋0⦌ := nerveEquiv.symm (Operation.identity _ r)
  have : Mono (Prestack.dgPoints.algebra (Prestack.point k)) :=
    (NatTrans.mono_iff_mono_app _).2 fun d => (CategoryTheory.mono_iff_injective _).2
      fun x y h => Subtype.ext (Prod.ext
        (x.2.trans ((congrArg ((toAnimated k).app d) h).trans y.2.symm)) h)
  let inv' : (DGAlgebra k : SSet.{u + 1}) ⟶ pointFamily.identityPoints k r :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
      (lift (SSet.const ρ) (𝟙 _) ≫ (pointPairsIso k).inv) (by
        refine (SSet.comp_const _ _).trans ?_
        change _ = (lift (SSet.const ρ) (𝟙 _) ≫ (pointPairsIso k).inv) ≫ pointOperations k
        rw [← lift_fst (pointOperations k) (pointAlgebras k), Category.assoc]
        exact ((congrArg (lift (SSet.const ρ) (𝟙 _) ≫ ·)
          ((pointPairsIso k).inv_hom_id_assoc _)).trans (lift_fst _ _)).symm)
  have hinv : inv' ≫ pullback.snd _ _ ≫ pointAlgebras k = 𝟙 _ := by
    rw [pullback.lift_snd_assoc, Category.assoc, ← lift_snd (pointOperations k) (pointAlgebras k)]
    exact (congrArg (lift (SSet.const ρ) (𝟙 _) ≫ ·)
      ((pointPairsIso k).inv_hom_id_assoc _)).trans (lift_snd _ _)
  have : IsIso (pullback.snd _ _ ≫ pointAlgebras k :
      pointFamily.identityPoints k r ⟶ DGAlgebra k) := by
    refine ⟨inv', pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_, hinv⟩
    rw [Category.assoc, pullback.lift_snd, ← cancel_mono (pointPairsIso k).hom, Category.id_comp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, comp_lift]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [lift_fst, Category.assoc, SSet.comp_const]
      exact (SSet.comp_const _ _).symm.trans pullback.condition
    · simp only [lift_snd, Category.assoc]
      exact (Category.assoc _ _ _).symm.trans (Category.comp_id _)
  have hfac : SSet.Subcomplex.lift _ (pointFamily.range_identityPoints_le k r) ≫
      Prestack.dgPoints.algebra (Prestack.point k) = pullback.snd _ _ ≫ pointAlgebras k :=
    (SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)
  have : IsSplitEpi (Prestack.dgPoints.algebra (Prestack.point k)) :=
    IsSplitEpi.mk' ⟨inv (pullback.snd _ _ ≫ pointAlgebras k :
        pointFamily.identityPoints k r ⟶ DGAlgebra k) ≫
      SSet.Subcomplex.lift _ (pointFamily.range_identityPoints_le k r), by
        rw [Category.assoc, hfac, IsIso.inv_hom_id]⟩
  have := isIso_of_mono_of_isSplitEpi (Prestack.dgPoints.algebra (Prestack.point k))
  exact IsIso.of_isIso_fac_right hfac

/-- **Complexes are the fibre of their family over the module without labels.** -/
theorem isEquivalence_fromComplexes :
    InfinityCat.IsEquivalence (pointFamily.fromComplexes k) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := (isCoCartesianFibration_pointFamily k).1
  have : Quasicategory (fibre (correspondenceFamily.proj
      (pullback.fst (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k) ≫ fst _ _)
      (pullback.snd (snd _ _ : pointSpaces k ⟶ animatedAlgebras k) (toAnimated k))
      (moduleFamilyProj k))
      (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0)) : SSet.{u + 1}) :=
    quasicategory_fibre (pointFamily.proj k) _
  have := isIso_identityPointsToDgPoints k (⟨0, Nat.succ_pos _⟩ : Fin 1)
  exact SpectralFibre.isEquivalence_sectionsToFibre
    (fun s => Subsingleton.elim (α := Fin 1) s _) _ _ _ _ _
    ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _))
    (isCoCartesianFamily_moduleFamilyProj k).1 fun _ => inferInstance

end LanglandsTheory.Sections

end
