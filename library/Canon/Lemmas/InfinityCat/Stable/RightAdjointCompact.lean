import Canon.Lemmas.InfinityCat.IndPreservation.RightExact
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Detection
import Canon.Lemmas.InfinityCat.SmallClosure
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence

/-!
# Right adjoints of functors that keep compact generators compact

Let `F ⊣ G` be an adjunction of cocomplete, locally small stable quasicategories, whose source
has a set of compact objects with compact images that detects invertible edges and whose target
has a small set of compact objects that detects invertible edges.  Then `G` preserves filtered
colimits, and, being exact, all small colimits.

See more: Lurie, *Higher algebra*, Proposition 1.4.4.1; Gaitsgory–Rozenblyum, Chapter 1,
Lemma 7.1.5.

## Main results

* `InfinityCat.Adjunction.preservesColimitsOfShape_of_detectsInvertible`: filtered colimits.
* `InfinityCat.Adjunction.preservesSmallColimits_of_detectsInvertible`: all small colimits.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.Adjunction

attribute [local instance] quasicategory_obj

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- A right adjoint preserves filtered colimits if its target is cocomplete and compact objects
with compact images detect invertible edges there. -/
theorem preservesColimitsOfShape_of_detectsInvertible (adj : InfinityCat.Adjunction F G)
    (hC : SSet.IsCocomplete.{w} C.obj) {S : Set (C.obj _⦋0⦌)}
    (hS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} Cardinal.aleph0 s)
    (hFS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} Cardinal.aleph0 (F.hom.app _ s))
    (hdet : DetectsInvertible S) (K : SSet.{u}) [∀ n, Small.{w} (K.obj n)]
    (hK : SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K) :
    PreservesColimitsOfShape K G.hom := by
  intro h x hh
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  rw [← hc, ← ha] at hh ⊢
  exact (mapsToColimit_iff_isColimitCocone G.hom c).1
    (adj.mapsToColimit_of_detectsInvertible le_rfl hS hFS hdet hK hh.sset
      (hC K inferInstance ((ι₀ ≫ h) ≫ G.hom)))

/-- **A right adjoint of a functor that keeps compact generators compact preserves small
colimits**, between cocomplete, locally small stable quasicategories. -/
theorem preservesSmallColimits_of_detectsInvertible (adj : InfinityCat.Adjunction F G)
    (hC : SSet.IsStableCategory C.obj) (hD : SSet.IsStableCategory D.obj)
    (hCcocomplete : SSet.IsCocomplete.{w} C.obj) (hDcocomplete : SSet.IsCocomplete.{w} D.obj)
    (hCsmall : ∀ a b : C.obj _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace C.obj a b), SSet.IsWeakEquivalence f)
    (hDsmall : ∀ a b : D.obj _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace D.obj a b), SSet.IsWeakEquivalence f)
    {S : Set (C.obj _⦋0⦌)} (hS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} Cardinal.aleph0 s)
    (hFS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} Cardinal.aleph0 (F.hom.app _ s))
    (hdet : DetectsInvertible S) (T : Set (D.obj _⦋0⦌)) [Small.{w} T]
    (hT : ∀ t ∈ T, SSet.IsCardinalCompact.{w} Cardinal.aleph0 t) (hTdet : DetectsInvertible T) :
    SSet.PreservesSmallColimits.{w} G.hom := by
  obtain ⟨T', hT'small, -, hT', hfin, hgen⟩ :=
    exists_filteredGenerators hDcocomplete hDsmall Cardinal.isRegular_aleph0 T hT hTdet
  have hcolim : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K D.obj :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hDcocomplete hK
  obtain ⟨z, hz⟩ := hD.exists_zero
  obtain ⟨z', hz'⟩ := hC.exists_zero
  have hex := adj.isRightExact_of_pullback_iff_pushout hz hz'
    (isPullbackSquare_iff_isPushoutSquare_of_stable hC)
    (isPullbackSquare_iff_isPushoutSquare_of_stable hD) (hcolim _ fun n => inferInstance)
  rw [preservesSmallColimits_iff]
  intro K _ h x hh
  refine hh.map_of_rightExact (hasSmallFillers_of_locallySmall hDsmall)
    (hasSmallFillers_of_locallySmall hCsmall) T' hT' hgen (fun K _ _ => hcolim K inferInstance)
    (fun K _ hK => adj.preservesColimitsOfShape_of_detectsInvertible hCcocomplete hS hFS hdet K hK)
    fun N _ p hp => ?_
  obtain ⟨h, x, h₀, hh, hx⟩ := hfin N (hasCardinalLT_nonDegenerate_of_finite
    Cardinal.isRegular_aleph0) p hp
  exact ⟨h, x, h₀, hh, hx, (isRightExact_iff_isColimitCocone G.hom).1 hex N h x hh⟩

end InfinityCat.Adjunction
