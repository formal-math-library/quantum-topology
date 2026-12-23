import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Gamma
import Canon.HigherFusion.GappedBoundary.Fus
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.Existence
import Canon.Lemmas.HigherCat.FullyDualizablePart
import Canon.Lemmas.HigherFusion.GappedBoundary.DualizableDuals

/-!
# The universal property of the fully dualizable part

Symmetric monoidal functors out of 3-categories with duals take their values in the fully dualizable
part of the target.  This determines the part.

## Main results

* `HigherFusion.isFullyDualizablePart_iff`: the universal property.
* `HigherFusion.FdPart.isFullyDualizableCategory_iff`: a 3-category has duals exactly if its part is
  all of it.
-/

open CategoryTheory HigherCat

namespace HigherFusion

variable {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **A symmetric monoidal 3-category has duals exactly if its fully dualizable part is all of
it.** -/
theorem FdPart.isFullyDualizableCategory_iff (E : FdPart C) :
    IsFullyDualizableCategory C ↔ IsIso E.partι := by
  have := E.isPart.2.1.mono
  refine ⟨fun hC => ?_, fun _ => ?_⟩
  · obtain ⟨κ, hκ⟩ := E.isPart.2.2 C (𝟙 C) (IsFullyDualizablePart.isSubcategory_id hC)
    exact ⟨κ, (cancel_mono E.partι).1 (by simp [hκ]), hκ⟩
  · have h {A} := isFullyDualizableCategory_iff_complete_and_hasDuals A (n := 3) (by decide)
    exact h.2 ⟨E.isPart.1, CobordismLurie.AnyUniverse.hasDuals_of_iso (asIso E.partι)
      (h.1 E.isPart.2.1.2).2⟩

/-- **The universal property of the fully dualizable part**: it has duals, and every symmetric
monoidal functor from a 3-category with duals factors through it in exactly one way. -/
theorem isFullyDualizablePart_iff (hC : IsSymmetricMonoidalComplete C) {ι : D ⟶ C} :
    IsFullyDualizablePart ι ↔ IsFullyDualizableCategory D ∧
      ∀ {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}, IsFullyDualizableCategory B →
        ∀ F : B ⟶ C, ∃! κ : B ⟶ D, κ ≫ ι = F := by
  refine ⟨fun h => ⟨h.2.1.2, fun {B} hB F => ?_⟩, fun ⟨hD, h⟩ => ?_⟩
  · have := h.2.1.mono
    obtain ⟨κ, hκ⟩ := exists_comp_eq_of_isFullyDualizablePart h hB F
    exact ⟨κ, hκ, fun κ' h' => (cancel_mono ι).1 (h'.trans hκ.symm)⟩
  · obtain ⟨E, j, hE⟩ := exists_isFullyDualizablePart C hC
    have := hE.2.1.mono
    obtain ⟨a, ha, -⟩ := h hE.2.1.2 j
    obtain ⟨b, rfl⟩ := exists_comp_eq_of_isFullyDualizablePart hE hD ι
    have hab : a ≫ b = 𝟙 E := (cancel_mono j).1 (by simpa using ha)
    have hba : b ≫ a = 𝟙 D := (h hD (b ≫ j)).unique (by simp [reassoc_of% hab]) (Category.id_comp _)
    have : IsIso b := ⟨a, hba, hab⟩
    refine ⟨hC, ⟨fun m K => ⟨fun l => ?_, fun {k} s v hs => ?_⟩, hD⟩,
      fun D' ι' h' => (h h'.2 ι').exists⟩
    · have hb : ∀ x, ((a.app m).app K).app l (((b.app m).app K).app l x) = x := fun x =>
        congrArg (fun f : D ⟶ D => ((f.app m).app K).app l x) hba
      exact ((hE.2.1.1 m K).1 l).comp (Function.LeftInverse.injective hb)
    · obtain ⟨x, hx⟩ := hs
      obtain ⟨y, rfl⟩ := (hE.2.1.1 m K).2 s v ⟨_, hx⟩
      exact ⟨((a.app m).app K).app _ y, congrArg (fun f : E ⟶ C => ((f.app m).app K).app _ y) ha⟩

end HigherFusion
