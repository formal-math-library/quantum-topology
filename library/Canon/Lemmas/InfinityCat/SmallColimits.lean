import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.InfinityCat.PresentableCategory
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# Small colimits in the two forms of cocones

In quasicategories, preservation and existence of small colimits may be tested on cylinders
`K ⊗ Δ[1] ⟶ X` with strongly initial vertices in place of cocone spaces with contractible
mapping spaces.

## Main results

* `InfinityCat.preservesSmallColimits_iff`: preservation of small colimits on cylinders.
* `InfinityCat.IsPresentable.hasColimitsOfShape`: presentable quasicategories have small colimits.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {K X Y : SSet.{u}}

/-- The image of a cocone is a colimit in the sense of cocone spaces exactly when its cylinder is
a colimit cocone. -/
theorem mapsToColimit_iff_isColimitCocone [Quasicategory Y] (F : X ⟶ Y) {p : K ⟶ X}
    (c : (coconeSpace p) _⦋0⦌) :
    MapsToColimit F c ↔ IsColimitCocone (coconeCylinder c ≫ F) (F.app _ (coconeApex c)) := by
  rw [mapsToColimit_iff, ← coconeApex_coconeSpaceMap F p c, ← coconeCylinder_coconeSpaceMap]
  exact ⟨isColimitCocone_of_sset, IsColimitCocone.sset⟩

/-- **A map of quasicategories preserves small colimits exactly when it carries colimit cylinders
of small shapes to colimit cylinders.** -/
theorem preservesSmallColimits_iff [Quasicategory X] [Quasicategory Y] (F : X ⟶ Y) :
    PreservesSmallColimits.{w} F ↔ ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      PreservesColimitsOfShape K F := by
  constructor
  · intro hF K hK h x hh
    obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
    rw [← hc, ← ha] at hh ⊢
    exact (mapsToColimit_iff_isColimitCocone F c).1 (hF K hK _ c hh.sset)
  · intro hF K hK p c hc
    exact (mapsToColimit_iff_isColimitCocone F c).2 (hF K hK _ _ (isColimitCocone_of_sset hc))

/-- A cocomplete quasicategory has colimits of every small shape. -/
theorem hasColimitsOfShape_of_isCocomplete [Quasicategory X] (hX : IsCocomplete.{w} X)
    (hK : ∀ n, Small.{w} (K.obj n)) : HasColimitsOfShape K X := fun p => by
  obtain ⟨c, hc⟩ := hX K hK p
  exact ⟨coconeCylinder c, coconeApex c, ι₀_coconeCylinder c, isColimitCocone_of_sset hc⟩

/-- A presentable quasicategory has colimits of every small shape. -/
theorem IsPresentable.hasColimitsOfShape [Quasicategory X] (hX : IsPresentable.{w} X)
    (hK : ∀ n, Small.{w} (K.obj n)) : HasColimitsOfShape K X :=
  hasColimitsOfShape_of_isCocomplete hX.1 hK

end InfinityCat
