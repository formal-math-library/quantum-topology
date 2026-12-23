import Canon.HigherFusion.Condensation.Envelope.Proofs
import Canon.HigherFusion.Condensation.Proofs.FullSub.Completeness
import Canon.HigherFusion.Condensation.Proofs.FullSub.EssentialImage
import Canon.HigherFusion.Condensation.Proofs.FullSub.Hom
import Canon.HigherFusion.Condensation.Proofs.Locality.MonadStep

/-!
# Condensation monads split in one way

Into a condensation complete higher category every functor out of the walking condensation monad
extends to the walking condensation, up to equivalence in one way.

## Main results

* `HigherFusion.Condensation.bijective_precomp_walkingCondensationMonadι`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

/-- Without any direction the generators of the walking condensation are connected. -/
theorem π₀_mk_condensationPresentation_zero (p : (condensationPresentation.{u} 0).Obj) :
    SSet.π₀.mk p = SSet.π₀.mk (condensationPresentationX.{u} 0) := by
  obtain ⟨i, rfl⟩ := (SSet.stdSimplex.obj₀Equiv.{u} (n := 1)).symm.surjective p
  obtain ⟨e⟩ := condenses_condensationShape.{u} 0
  have h := SSet.π₀.sound e
  fin_cases i
  · refine congrArg SSet.π₀.mk (Eq.symm ?_)
    exact generatorValue_desc _
  · exact (congrArg SSet.π₀.mk (generatorValue_desc _).symm).trans h.symm

/-- Without any direction the walking condensation monad is the whole walking condensation. -/
theorem isIso_walkingCondensationMonadι_zero : IsIso (walkingCondensationMonadι.{u} 0) := by
  obtain ⟨w, hw⟩ := exists_comp_fullSubι (condensationShape.{u} 0)
    (monadComponent (condensationShapeUnit.{u} 0)) (𝟙 _) fun z => by
      obtain ⟨p, hp⟩ := exists_objMap_of_isFreeOn (isFreeOn_condensationShapeUnit.{u} 0) z
      refine hp.symm.trans ((SSet.mapπ₀_mk _ _).symm.trans
        ((congrArg (SSet.mapπ₀ _) (π₀_mk_condensationPresentation_zero p)).trans
          (SSet.mapπ₀_mk _ _)))
  refine ⟨w, ?_, hw⟩
  ext K L x
  exact Subtype.ext (congrArg (fun t => (t.app K).app L x.1) hw)

/-- **Condensation monads split in one way.** -/
theorem bijective_precomp_walkingCondensationMonadι {n : ℕ} {H : NUpleSimplicialSpace.{u} n}
    (hH : IsCompleteNFoldSegal H) (cH : IsCondensationComplete H) :
    Function.Bijective (SSet.mapπ₀ (coherentNat.precomp (walkingCondensationMonadι n) H)) := by
  cases n with
  | zero =>
    have := isIso_walkingCondensationMonadι_zero.{u}
    refine Function.bijective_iff_has_inverse.2
      ⟨SSet.mapπ₀ (coherentNat.precomp (inv (walkingCondensationMonadι.{u} 0)) H), fun c => ?_,
        fun c => ?_⟩ <;>
      rw [← SSet.mapπ₀_comp_apply, ← coherentNat.precomp_comp] <;>
      simp [coherentNat.precomp_id]
  | succ n =>
    have h := (isFreeOn_condensationShapeUnit.{u} (n + 1))
    refine (restrictionEquivalence n _ _ H (walkingCondensationMonadι (n + 1))
      (isCompleteNFoldSegal_fullSub h.1 _) h.1 hH cH (isFullyFaithful_fullSubι _ _)
      fun r => ?_).bijective_mapπ₀
    exact ⟨⟨condensationShapeX (n + 1), fun v => mem_componentsSubcomplex_zero.2 (by
      rw [hom_zeroIndex_ext v (𝟙 _), op_id, CategoryTheory.Functor.map_id]
      exact rfl)⟩, condenses_X_of_isFreeOn h r⟩

end HigherFusion.Condensation
