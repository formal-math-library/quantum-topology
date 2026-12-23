import Canon.Lemmas.Checks.InfinityCat.RestrictedModuleFunctors
import Canon.Lemmas.InfinityCat.LinearTransform.Families

/-!
# Restriction of functors of modules to linear functors

Modules over a symmetric monoidal infinity-category `q` are restricted along the cut functor to
infinity-categories left tensored over the underlying monoidal one.  This carries the
infinity-category of colimit-preserving functors of modules to that of colimit-preserving linear
functors (Lurie, *Higher algebra*, Definition 4.6.2.7).

## Main definitions and results

* `FurtherNotions.restrictFamily`: the restriction of a family of maps over the marked sets.
* `FurtherNotions.exists_moduleFunctorsToLinear`: restriction of functors of modules to linear functors.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat Checks.RestrictedModuleFunctors

noncomputable section

namespace FurtherNotions

variable {V N T : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V}

/-- The restriction along the cut functor of a family of maps over the marked sets. -/
abbrev restrictFamily {X : SSet.{u}} (G : N ⊗ X ⟶ T) (hG : G ≫ sT = fst N X ≫ sN) :
    commutativeModuleRestriction sN ⊗ X ⟶ commutativeModuleRestriction sT :=
  Limits.pullback.lift (Limits.pullback.fst _ _ ▷ X ≫ G) (fst _ _ ≫ Limits.pullback.snd _ _)
    (by rw [Category.assoc, hG, whiskerRight_fst_assoc, Limits.pullback.condition, Category.assoc])

/-- A family of functors of modules lies over the marked sets and over the algebra. -/
theorem uncurry_cocontinuousModuleFunctors_comp :
    MonoidalClosed.uncurry (cocontinuousModuleFunctors.{w} sN rN sT rT).ι ≫ lift sT rT =
      fst N _ ≫ lift sN rN :=
  uncurry_sections_comp (Subcomplex.homOfLE inf_le_left)

/-- A family of functors of modules lies over the marked sets. -/
theorem uncurry_cocontinuousModuleFunctors_base :
    MonoidalClosed.uncurry (cocontinuousModuleFunctors.{w} sN rN sT rT).ι ≫ sT = fst N _ ≫ sN := by
  have h := congrArg (· ≫ fst _ _) (uncurry_cocontinuousModuleFunctors_comp.{w} (sN := sN)
    (rN := rN) (sT := sT) (rT := rT))
  simpa only [Category.assoc, lift_fst] using h

/-- A family of functors of modules lies over the algebra. -/
theorem uncurry_cocontinuousModuleFunctors_algebra :
    MonoidalClosed.uncurry (cocontinuousModuleFunctors.{w} sN rN sT rT).ι ≫ rT = fst N _ ≫ rN := by
  have h := congrArg (· ≫ snd _ _) (uncurry_cocontinuousModuleFunctors_comp.{w} (sN := sN)
    (rN := rN) (sT := sT) (rT := rT))
  simpa only [Category.assoc, lift_snd] using h

/-- **Restriction along the cut functor**, from the colimit-preserving functors of modules to the
colimit-preserving linear functors of the restrictions. -/
theorem exists_moduleFunctorsToLinear (hN : IsCommutativeModule q sN rN)
    (hT : IsCommutativeModule q sT rT) :
    ∃ R : (cocontinuousModuleFunctors.{w} sN rN sT rT : SSet.{u}) ⟶
        (cocontinuousLinearFunctors.{w} (associativeMonoidal q)
          (commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq)
          (commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq) : SSet.{u}),
      MonoidalClosed.uncurry (R ≫ (cocontinuousLinearFunctors.{w} _ _ _).ι) =
        restrictFamily _ uncurry_cocontinuousModuleFunctors_base := by
  refine exists_hom_linearFunctorsOn (P := fun K => ∃ h : IsLinearFunctor _ _ _ K,
    SSet.PreservesSmallColimits.{w} h.underlying) _ ?_ fun F => ?_
  · apply Limits.pullback.hom_ext
    · simp only [commutativeModuleRestrictionToMonoidal, Category.assoc, Limits.pullback.lift_fst,
        Limits.pullback.lift_fst_assoc, uncurry_cocontinuousModuleFunctors_algebra,
        whiskerRight_fst_assoc]
    · simp only [commutativeModuleRestrictionToMonoidal, Category.assoc, Limits.pullback.lift_snd]
  · have hF : IsCocontinuousModuleFunctor.{w} sN rN sT rT ((homVertexEquiv N T).symm F.1) :=
      (vertex_mem_fullSubcomplex_iff _).1 F.2.2
    have e : lift (𝟙 _) (SSet.const F) ≫ restrictFamily _ uncurry_cocontinuousModuleFunctors_base =
        restrict hF.2.1 := by
      apply Limits.pullback.hom_ext
      · have h : (homVertexEquiv N T).symm F.1 = _ := homVertexEquiv_symm_family
          (cocontinuousModuleFunctors.{w} sN rN sT rT).ι F
        rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst, h,
          lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc, Category.comp_id, comp_const]
      · rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd, lift_fst_assoc,
          Category.id_comp]
    have h := (isCocontinuousModuleFunctor_iff hN hT hF.2.1 hF.1).1 hF
    rw [e]
    exact ⟨h.1, h⟩

end FurtherNotions
