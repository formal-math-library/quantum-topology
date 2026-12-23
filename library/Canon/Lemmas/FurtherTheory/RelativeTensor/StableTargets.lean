import Canon.Lemmas.FurtherTheory.RelativeTensor.OrderedTwoSided
import Canon.Lemmas.FurtherTheory.RelativeTensor.PointTarget
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.InitialOnly
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject

/-!
# Stable infinity-categories do not see partial orders

Every element of a partial order is its own coproduct with itself, so a functor to a stable
infinity-category that preserves small colimits has initial values.  Hence, among stable
infinity-categories, the point is universal for balanced functors on the bar construction of an
ordered monoid.

## Main results

* `FurtherTheory.isHomInitial_app_of_isStableCategory`
* `FurtherTheory.isEquivalence_balancedRestriction_toPoint_of_isStableCategory`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat FoundationalLemmas.SigmaInfinity FurtherTheory.OrderedTwoSided
  FurtherTheory.StableRelativeTensor.OrderedBar
open InfinityCat.MonoidBar (orderedBarProj)
open InfinityCat.OrderedAction (proj)
open SSet.Truncated.HomotopyCategory (homMk homMk_id)

namespace FurtherTheory

/-- A functor that preserves small colimits from a partial order to a stable infinity-category has
initial values. -/
theorem isHomInitial_app_of_isStableCategory {P : Type u} [PartialOrder P] {E : SSet.{u}}
    (hE : SSet.IsStableCategory E) {F : nerve P ⟶ E} (hF : SSet.PreservesSmallColimits.{w} F)
    (v : (nerve P) _⦋0⦌) : IsHomInitial E (F.app _ v) := by
  have := hE.quasicategory
  let p : DiscreteDiagram.sset (ULift.{u} Bool) ⟶ nerve P := SSet.const v
  have hp : Set.range (fun s => nerveEquiv (p.app (op ⦋0⦌) s)) = {nerveEquiv v} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨⟨true⟩, ?_⟩, ?_⟩
    · exact congrArg nerveEquiv (SSet.const_app_vertex v _)
    · rintro _ ⟨s, rfl⟩
      exact congrArg nerveEquiv (SSet.const_app_vertex v _)
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p (nerveEquiv v) fun s =>
    (congrArg nerveEquiv (SSet.const_app_vertex v s)).le
  have hcol : SSet.IsColimitCocone c := by
    rw [isColimitCocone_nerve_iff_isLUB, hp, hc]
    exact isLUB_singleton
  have hv : coconeApex c = v := nerveEquiv.injective hc
  have hh := (mapsToColimit_iff_isColimitCocone F c).1
    (hF _ (fun _ => small_map Equiv.ulift) p c hcol)
  rw [hv] at hh
  obtain ⟨z, hz⟩ := hE.exists_zero
  have hz' := isZero_hoObj hz
  let x := Truncated.HomotopyCategory.mk (V := (truncation 2).obj E) (F.app _ v)
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (hz'.to_ x)
  obtain ⟨m, hm⟩ := TwoCells.exists_homMk_eq (hz'.from_ x ≫ hz'.to_ x)
  have key := homMk_eq_of_isColimitCocone_degenerate hh (fun s => ?_)
    (s₀ := ⟨true⟩) (s₁ := ⟨false⟩) (fun h => by cases h) (Edge.id _) m
  · have hi : homMk (Edge.id (F.app _ v)).toTruncated = 𝟙 _ := homMk_id _
    rw [hm, hi] at key
    have : IsIso (homMk e.toTruncated) := he ▸ ⟨hz'.from_ _, hz'.eq_of_src _ _, key.symm⟩
    obtain ⟨I⟩ := nonempty_invStruct_of_isIso_homMk e this
    exact ((isStronglyInitial_of_isHomInitial hz.1).of_invStruct I).isHomInitial
  · have h₀ := (δ_one_component (coconeCylinder c) s).trans
      ((congrArg (fun φ => φ.app (op ⦋0⦌) s) (ι₀_coconeCylinder c)).trans
        (SSet.const_app_vertex v s))
    have h₁ := (δ_zero_component (coconeCylinder c) s).trans
      ((congrArg (fun φ => φ.app (op ⦋0⦌) s) (ι₁_coconeCylinder c)).trans
        ((SSet.const_app_vertex _ s).trans hv))
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact (congrArg (F.app _) (nerve_edge_eq_σ (Edge.mk _ h₀ h₁))).trans (σ_naturality_apply F 0 v)

attribute [local instance] isOrderedSMul_self

/-- **Stable targets.**  For the two actions of an ordered monoid on itself, restriction along the
functor to the point is an equivalence on functors to a stable infinity-category. -/
theorem isEquivalence_balancedRestriction_toPoint_of_isStableCategory {G : Type u} [Monoid G]
    [LinearOrder G] [MulLeftMono G] [MulRightMono G] (P : regularBar G ⟶ nerve PUnit.{u + 1})
    {E : SSet.{u}} [Quasicategory E] (hE : SSet.IsStableCategory E)
    (hc : HasSmallColimits.{w} E) :
    InfinityCat.IsEquivalence (balancedRestriction (isBalancedCocontinuous_toPoint.{w}
      (p := orderedBarProj G) (r := rightProj G) (l := proj G G) P) E) :=
  isEquivalence_balancedRestriction_toPoint P hc fun _ hF v => isHomInitial_app hF.1
    (isHomInitial_app_of_isStableCategory hE (preservesSmallColimits_unitMap_comp hF)) v

end FurtherTheory
