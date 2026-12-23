import Canon.InfinityCat.CoCartesian
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RightAnodyne

/-!
# CoCartesian edges in a larger universe

An edge is coCartesian for a map of simplicial sets exactly when it is so in a larger universe.

## Main results

* `Published3.Links.CoCartesianUniverse.isCoCartesianEdge_uliftFunctor_map_iff`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace Published3.Links.CoCartesianUniverse

/-- Passing to a larger universe is fully faithful on simplicial sets. -/
def fullyFaithful : (SSet.uliftFunctor.{u, 0}).FullyFaithful :=
  fullyFaithfulULiftFunctor.{u, 0}.whiskeringRight SimplexCategoryᵒᵖ

/-- The inclusion of a horn in a larger universe. -/
theorem ι_comp_stdSimplexUliftIso_inv (n : ℕ) :
    (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ (stdSimplexUliftIso (n + 2)).inv =
      (hornUliftIso 0).inv ≫
        SSet.uliftFunctor.map (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{0}).Subcomplex).ι :=
  rfl

/-- **CoCartesian edges do not depend on the universe.** -/
theorem isCoCartesianEdge_uliftFunctor_map_iff {X S : SSet.{0}} (p : X ⟶ S) (e : X _⦋1⦌) :
    IsCoCartesianEdge (SSet.uliftFunctor.{u, 0}.map p) ⟨e⟩ ↔ IsCoCartesianEdge p e := by
  constructor
  · intro H n σ₀ τ w hd
    obtain ⟨σ, h₁, h₂⟩ := H n ((hornUliftIso 0).inv ≫ SSet.uliftFunctor.map σ₀)
      ((stdSimplexUliftIso _).inv ≫ SSet.uliftFunctor.map τ)
      (by rw [Category.assoc, ← Functor.map_comp, w, Functor.map_comp, ← Category.assoc,
        ← ι_comp_stdSimplexUliftIso_inv, Category.assoc]) (congrArg ULift.up hd)
    refine ⟨fullyFaithful.{u}.preimage ((stdSimplexUliftIso _).hom ≫ σ),
      fullyFaithful.{u}.map_injective ?_, fullyFaithful.{u}.map_injective ?_⟩
    · rw [Functor.map_comp, Functor.FullyFaithful.map_preimage, ← cancel_epi (hornUliftIso 0).inv,
        ← h₁, ← Category.assoc, ← ι_comp_stdSimplexUliftIso_inv, Category.assoc,
        Iso.inv_hom_id_assoc]
    · rw [Functor.map_comp, Functor.FullyFaithful.map_preimage, Category.assoc, h₂,
        Iso.hom_inv_id_assoc]
  · intro H n σ₀ τ w hd
    obtain ⟨σ, h₁, h₂⟩ := H n (fullyFaithful.{u}.preimage ((hornUliftIso 0).hom ≫ σ₀))
      (fullyFaithful.{u}.preimage ((stdSimplexUliftIso _).hom ≫ τ))
      (fullyFaithful.{u}.map_injective (by
        rw [Functor.map_comp, Functor.map_comp, Functor.FullyFaithful.map_preimage,
          Functor.FullyFaithful.map_preimage, Category.assoc, w]
        rfl)) (congrArg ULift.down hd)
    refine ⟨(stdSimplexUliftIso _).inv ≫ SSet.uliftFunctor.map σ, ?_, ?_⟩
    · rw [← Category.assoc, ι_comp_stdSimplexUliftIso_inv, Category.assoc, ← Functor.map_comp, h₁,
        Functor.FullyFaithful.map_preimage, Iso.inv_hom_id_assoc]
    · rw [Category.assoc, ← Functor.map_comp, h₂, Functor.FullyFaithful.map_preimage,
        Iso.inv_hom_id_assoc]

end Published3.Links.CoCartesianUniverse
