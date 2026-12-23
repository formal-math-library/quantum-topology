import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.FullReflection
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.UniversalGenerators

/-!
# Left adjoints from homotopy categories

A functor of stable infinity-categories that preserves small colimits has a left adjoint as soon as
its functor of homotopy categories has one: the universal arrows of the latter are universal.

## Main results

* `SatakeTheory.StableHomotopy.exists_isLeftAdjoint`
-/

universe w u

open CategoryTheory SSet Simplicial InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- **Left adjoints from homotopy categories**, for functors of stable infinity-categories that
preserve small colimits. -/
theorem StableHomotopy.exists_isLeftAdjoint {C D : SSet.{u}} {hC : IsStableCategory C}
    {hD : IsStableCategory D} {G : D ⟶ C} (hG : SSet.PreservesSmallColimits.{w} G)
    (hsmall : ∀ n, Small.{w} ((Λ[2, 0] : SSet.{u}).obj n)) (h : (map hD hC G).IsRightAdjoint) :
    ∃ F : C ⟶ D, IsLeftAdjoint F G := by
  have := hC.quasicategory
  have := hD.quasicategory
  refine FurtherNotions.LocallyFiniteScheme.exists_isLeftAdjoint_of_isUniversalArrow G fun c => ?_
  let G' := mapHomotopyCategory ((truncation 2).map G)
  have hG' : G'.IsRightAdjoint := h
  obtain ⟨N, η, hη⟩ := (G'.leftAdjointObjIsDefined_iff_exists_universal (HomotopyCategory.mk c)).1
    (Functor.leftAdjointObjIsDefined_of_adjunction (Adjunction.ofIsRightAdjoint G') _)
  obtain ⟨d, rfl⟩ := HomotopyCategory.mk_surjective N
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq η
  exact ⟨d, e, isUniversalArrow_of_isUniversalArrowTo hD hC hG hsmall hη⟩

end SatakeTheory

end
