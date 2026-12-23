/-
Multiples of the 3-morphisms of the fully dualizable part.
-/
import Canon.HigherFusion.GappedBoundary.LoopValues
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.Calculus
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.ScalarExistence

/-!
# Multiples of 3-morphisms

Every 3-morphism of the fully dualizable part has a multiple by every number.

## Main results

* `FurtherProofs.TVRT.exists_isScalarMultiple`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord TensorCat HigherFusion

noncomputable section

namespace FurtherProofs.TVRT

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- Every 3-morphism of the fully dualizable part has a multiple by every number. -/
theorem exists_isScalarMultiple {x y : (E.part.obj (1 : ℕ)).Obj}
    {f f' : ((E.part.obj (1 : ℕ)).homSpace x y).Obj}
    {g h : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f')} (z : ℂ) (η : g ⟶ h) :
    ∃ θ, E.IsScalarMultiple z η θ := by
  obtain ⟨c, φ, hφ⟩ := E.exists_isScalar z
  obtain ⟨i⟩ := nonempty_iso_closedTwoZero (E.part_complete.2 (0 : ℕ)).1
    E.part_complete.1.isWeakEquivalence_toUnit_obj_zero
    ((hoCat.map (zeroFactor (E.part.map toZeroHom) f f')).obj g) c
  obtain ⟨θ, hθ⟩ := exists_isUnitMultiple E.part_complete φ η
    ((hoCat.map (closedTwoUnit _)).mapIso i)
  exact ⟨θ, _, φ, hφ, hθ⟩

end FurtherProofs.TVRT

end
