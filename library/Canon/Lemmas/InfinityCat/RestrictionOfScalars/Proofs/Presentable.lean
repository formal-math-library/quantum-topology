import Canon.InfinityCat.PresentableCategory
import Canon.Lemmas.InfinityCat.PresentableLimits.Limits
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Proofs.Preservation
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Sections

/-!
# Restriction of scalars between presentable infinity-categories of modules

When the modules over the algebras form presentable infinity-categories and the forgetful maps
are conservative and preserve small limits and colimits, restriction along every morphism of
algebras exists and preserves small limits and colimits (Lurie, *Higher algebra*,
Corollary 4.2.3.3).

## Main results

* `InfinityCat.IsPresentablyLeftTensored.restrictionOfScalars`
-/

universe w u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- Restriction of scalars exists and preserves small limits and colimits when each
infinity-category of modules is presentable and its forgetful map is conservative and preserves
small limits and colimits. -/
theorem IsPresentablyLeftTensored.restrictionOfScalars
    (hM : IsPresentablyLeftTensored.{w} p r)
    (h : ∀ a : (algebraObjects p) _⦋0⦌, ∃ _ : Quasicategory (leftModulesOver p r a),
      IsPresentable.{w} (leftModulesOver p r a) ∧
        IsConservative (leftModulesForget p r a) ∧
        PreservesSmallLimits.{w} (leftModulesForget p r a) ∧
        PreservesSmallColimits.{w} (leftModulesForget p r a))
    {a b : (algebraObjects p) _⦋0⦌} (f : Edge a b) :
    (∃ G : leftModulesOver p r b ⟶ leftModulesOver p r a, IsRestrictionOfScalars f G) ∧
      ∀ G : leftModulesOver p r b ⟶ leftModulesOver p r a, IsRestrictionOfScalars f G →
        PreservesSmallLimits.{w} G ∧ PreservesSmallColimits.{w} G := by
  obtain ⟨hE, ⟨hQ, -⟩, -⟩ := hM
  refine ⟨hE.exists_isRestrictionOfScalars f, fun G hG => ?_⟩
  obtain ⟨ha, hPa, hca, hla, hca'⟩ := h a
  obtain ⟨hb, -, -, hlb, hcb'⟩ := h b
  exact hG.preservesSmallLimits_and_preservesSmallColimits hca hla hca' hlb hcb'
    hPa.hasSmallLimits hPa.1

end InfinityCat
