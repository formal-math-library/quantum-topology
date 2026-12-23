/-
Preservation of small filtered colimits, diagram by diagram.
-/
import Canon.InfinityCat.FilteredExtension
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Published3.SimplicialSet.PreservesColimitOf

/-!
# Preservation of small filtered colimits

## Main statement

* `Published3.preservesFilteredColimits_iff`: a functor of quasicategories preserves small filtered
  colimits exactly when it preserves the colimit of every diagram whose shape is small and filtered.
-/

universe w u

open CategoryTheory MonoidalCategory Simplicial SSet InfinityCat Cardinal

namespace Published3

variable {K X Y : SSet.{u}}

/-- A functor of quasicategories preserves the colimit of a diagram exactly when it maps each
colimit cocone of the diagram to a colimit cocone, in the sense of mapping spaces. -/
theorem preservesColimitOf_iff_mapsToColimit [Quasicategory X] [Quasicategory Y] (p : K ⟶ X)
    (F : X ⟶ Y) : PreservesColimitOf p F ↔
      ∀ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c → MapsToColimit F c := by
  simp_rw [mapsToColimit_iff]
  constructor
  · intro h c hc
    refine InfinityCat.IsColimitCocone.sset ?_
    rw [coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap]
    exact h _ _ (ι₀_coconeCylinder c) (isColimitCocone_of_sset hc)
  · intro h g x hg hx
    obtain ⟨c, rfl, rfl⟩ := exists_coconeCylinder_eq g x hg hx.1
    rw [← coconeCylinder_coconeSpaceMap, ← coconeApex_coconeSpaceMap]
    exact isColimitCocone_of_sset (h c hx.sset)

/-- A functor of quasicategories preserves small filtered colimits exactly when it preserves the
colimits of all diagrams of small filtered shape. -/
theorem preservesFilteredColimits_iff [Quasicategory X] [Quasicategory Y] (F : X ⟶ Y) :
    PreservesFilteredColimits.{w} F ↔ ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) →
      SSet.IsCardinalFiltered.{w} ℵ₀ K → ∀ p : K ⟶ X, PreservesColimitOf p F := by
  simp_rw [preservesColimitOf_iff_mapsToColimit]
  exact ⟨fun h K hK hf p c hc => h K hK p c hf hc, fun h K hK p c hf hc => h K hK hf p c hc⟩

end Published3
