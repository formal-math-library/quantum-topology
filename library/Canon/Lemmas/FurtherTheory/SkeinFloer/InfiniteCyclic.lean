/-
The framed cohomology of a space with infinite cyclic fundamental group.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Examples.LensDegrees
import Canon.Lemmas.FurtherTheory.SkeinFloer.InfiniteCyclicSheaf

/-!
# The framed cohomology of a space with infinite cyclic fundamental group

The perverse sheaf is the constant sheaf of a copy of `SL₂(ℂ)`, shifted by three, and its
hypercohomology is the cohomology of `SL₂(ℂ)`.

## Main results

* `FurtherTheory.SkeinFloer.hypercohomology_sl`: the hypercohomology of the constant sheaf.
* `FurtherTheory.SkeinFloer.exists_and_rank_of_infiniteCyclic`: the framed cohomology.
-/

open CategoryTheory TopologicalSpace Topology Manifold3 AlgebraicTopology FarTopology
  FarTopology.SkeinFloer
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.SkeinFloer

/-- The constant sheaf of a copy of `SL₂(ℂ)`, shifted by three, has hypercohomology of rank one in
the degrees `0` and `-3`, and none in the other degrees. -/
theorem hypercohomology_sl (k : Type) [CommRing k] {Z : TopCat.{0}} (q : SL(2, ℂ) ≃ₜ Z) (i : ℤ) :
    (i = 0 ∨ i = -3 → Nonempty ((ClassicalLanglands.hypercohomology k Z i).obj
      (singlePlus (-3) (CochainSheaf.unitSheaf k Z)) ≃ₗ[k] k)) ∧
    (¬ (i = 0 ∨ i = -3) → Subsingleton ((ClassicalLanglands.hypercohomology k Z i).obj
      (singlePlus (-3) (CochainSheaf.unitSheaf k Z)))) := by
  obtain ⟨_, hloc⟩ := metrizableSpace_and_exists_contractible_of_sl q
  have := pathConnectedSpace_sl
  constructor
  · rintro (rfl | rfl)
    · obtain ⟨f⟩ := nonempty_hypercohomology_sl_equiv k q (n := 3) (add_zero _)
      obtain ⟨e⟩ := nonempty_linearEquiv_singularCohomology_sl_three k
      exact ⟨f.trans e⟩
    · obtain ⟨f⟩ := nonempty_hypercohomology_sl_equiv k q (n := 0) (add_neg_cancel _)
      exact ⟨f.trans (singularCohomologyZeroEquivOfPathConnected k SL(2, ℂ) k)⟩
  · intro hi
    rcases lt_or_ge (3 + i) 0 with hlt | hge
    · exact subsingleton_hypercohomology_unitSingle_of_lt k
        CochainSheaf.paracompactSpace_opens hloc 3 hlt
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hge
      obtain ⟨f⟩ := nonempty_hypercohomology_sl_equiv k q hn
      have := subsingleton_singularCohomology_sl k (n := n) (by omega) (by omega)
      exact f.toEquiv.subsingleton

/-- **The framed cohomology of a space with infinite cyclic fundamental group**: the framed
Lagrangians have a perverse sheaf, and each has hypercohomology of rank one in the degrees `0` and
`-3`, and none in the other degrees. -/
theorem exists_and_rank_of_infiniteCyclic {g : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {U₀ U₁ : Set Y} (h : IsHeegaardSplitting g U₀ U₁) (μ : SplittingMarking g U₀ U₁)
    (c : FreeGroup Unit ≃* FundamentalGroup Y μ.base.1) (k : Type) [Field k] :
    (∃ K, IsPerverseSheafOfPair μ.framedPair k K) ∧
      ∀ K, IsPerverseSheafOfPair μ.framedPair k K → ∀ i : ℤ, Module.rank k
        ((ClassicalLanglands.hypercohomology k μ.framedPair.intersection i).obj K) =
          if i = 0 ∨ i = -3 then 1 else 0 := by
  obtain ⟨q, -⟩ := exists_homeomorph_sl_intersection h μ c
  obtain ⟨hex, hiso⟩ := exists_and_iso_of_infiniteCyclic h μ c k
  refine ⟨hex, fun K hK i => ?_⟩
  obtain ⟨f⟩ := nonempty_hypercohomologyIso_of_derivedIso (K := K)
    (L := singlePlus (-3) (CochainSheaf.unitSheaf k _)) ((hiso K hK).map fun e => e ≪≫ by
      let := HasDerivedCategory.standard (μ.framedPair.intersection.Sheaf (ModuleCat.{0} k))
      exact (DerivedCategory.singleFunctorIsoCompQ _ (-3)).app _) i
  rw [f.toLinearEquiv.rank_eq]
  split_ifs with hi
  · obtain ⟨F⟩ := (hypercohomology_sl k q i).1 hi
    rw [F.rank_eq, Module.rank_self]
  · have := (hypercohomology_sl k q i).2 hi
    exact rank_subsingleton' k _

end FurtherTheory.SkeinFloer

end
