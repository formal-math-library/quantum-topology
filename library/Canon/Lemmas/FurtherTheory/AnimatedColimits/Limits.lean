import Canon.DerivedGeometry.AnimatedAlgebra
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ProductHomotopyCategory
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesCospans
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesFillers
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesLimits
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpectraLimits
import Canon.Lemmas.InfinityCat.Limits.ProductClosure

/-!
# Small limits of animated algebras

Spaces have small limits, and a limit taken value by value keeps homotopy products.  So animated
algebras have small limits (Lurie, *Higher topos theory*, Proposition 5.5.8.10).

## Main results

* `FurtherTheory.AnimatedColimits.hasSmallLimits`: small limits of animated algebras.
* `FurtherTheory.AnimatedColimits.hasSmallFillers`: small fillers of animated algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.DiscreteDiagram DerivedGeometry FoundationalLemmas.SigmaInfinity

namespace FurtherTheory.AnimatedColimits

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- Small diagrams of spaces have final cones. -/
theorem exists_isFinalCone_spaces {L : SSet.{u + 1}} (hL : ∀ n, Small.{u} (L.obj n))
    (p : L ⟶ infinityCategoryOfSpaces.{u}) :
    ∃ (c : L ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{u}) (y : infinityCategoryOfSpaces.{u} _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = SSet.const y ∧ IsFinalCone c y :=
  exists_isFinalCone_spaces_of_cospans exists_isFinalCone_spaces_cospan L hL p

variable (k : Type u) [CommRing k]

/-- **Animated algebras have small limits.** -/
theorem hasSmallLimits : HasSmallLimits.{u} (animatedAlgebras k) := by
  refine hasSmallLimits_of_isFinalCone fun L hL q => ?_
  obtain ⟨h, x, h₁, h₀, hh, hv⟩ :=
    exists_isFinalCone_evalAt (q ≫ animatedAlgebras.ι k) (exists_isFinalCone_spaces hL)
  have hq : ∀ l, IsProductPreservingAlgebra k (SSet.homOfVertex ((ι₁ ≫ h).app _ l)) := fun l => by
    rw [h₁]
    exact (vertex_mem_fullSubcomplex_iff _).1 (q.app _ l).2
  have hx : IsProductPreservingAlgebra k (SSet.homOfVertex x) := by
    refine ⟨(takesToPoint_iff_isHomotopyProduct _ _).2 ?_, fun R S =>
      (takesToProduct_iff_isHomotopyProduct _ _ _).2 (isHomotopyProduct_map_of_isFinalCone
        (exists_isFinalCone_spaces fun _ => inferInstanceAs (Small.{u} (ULift.{u + 1} Bool))) h₀ hv
        (pairEdge (R.inl S) (R.inr S)) fun l =>
          (takesToProduct_iff_isHomotopyProduct _ _ _).1 ((hq l).2 R S))⟩
    let e : ∀ s : PEmpty.{u + 2}, SSet.Edge (opVertex (⟨0⟩ : PolynomialAlgebraCat k))
      (PEmpty.elim s) := fun s => s.elim
    exact (isHomotopyProduct_map_of_isFinalCone
      (exists_isFinalCone_spaces fun _ => inferInstanceAs (Small.{u} PEmpty)) h₀ hv e fun l =>
        ((takesToPoint_iff_isHomotopyProduct _ _).1 (hq l).1).congr rfl (fun s => s.elim)
          fun s => s.elim).congr rfl (fun s => s.elim) fun s => s.elim
  obtain ⟨g, hg, hg₁, hg₀⟩ := exists_lift_cone
    (SSet.isFullInclusion_infinityCat_fullSubcomplex _) (i := animatedAlgebras.ι k)
    (x := ⟨x, (vertex_mem_fullSubcomplex_iff x).2 hx⟩) h₁ h₀
  exact ⟨g, _, hg₁, hg₀, IsFinalCone.of_isFullInclusion
    (SSet.isFullInclusion_infinityCat_fullSubcomplex _) (i := animatedAlgebras.ι k) (hg ▸ hh)⟩

/-- Animated algebras have small fillers. -/
theorem hasSmallFillers : HasSmallFillers.{u} (animatedAlgebras k) :=
  (hasSmallFillers_spaces.functors (CoherentNerve.Subdiagram.small_opIndex _)).fullSubcomplex _

end FurtherTheory.AnimatedColimits
