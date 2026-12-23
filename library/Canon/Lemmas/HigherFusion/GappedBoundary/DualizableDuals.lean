import Canon.HigherCat.FullyDualizableCategory
import Canon.Lemmas.HigherCat.GammaSmashSegal

/-!
# Fully dualizable categories and duals

For at least one index a fully dualizable category is a symmetric monoidal complete fold Segal
space with duals, smashing with `⟨1⟩` being the identity of Segal's category.

## Main results

* `HigherFusion.isFullyDualizableCategory_iff_complete_and_hasDuals`
-/

universe u

open CategoryTheory HigherCat

namespace HigherFusion

/-- For at least one index, fully dualizable means symmetric monoidal complete with duals. -/
theorem isFullyDualizableCategory_iff_complete_and_hasDuals {n : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (hn : 0 < n) :
    IsFullyDualizableCategory A ↔ IsSymmetricMonoidalComplete A ∧ HasDuals A := by
  have e : (delooping A).obj (1 : ℕ) = deloopingSpace A := by
    show (deloopingSpaceFunctor n).obj (SegalGamma.smashRight.obj (1 : ℕ) ⋙ A) = _
    rw [SegalGamma.smashRight_obj_one]
    rfl
  refine and_congr_right fun _ => ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨fun _ => ?_, h.2⟩⟩
  · exact e ▸ h.1 hn
  · exact e.symm ▸ h.1

end HigherFusion
