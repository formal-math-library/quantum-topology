import Canon.InfinityCat.PreservesLimits
import Canon.Lemmas.InfinityCat.Representability.PreservesLimits
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Functors with a universal arrow preserve small limits

If an object `o` generates the target under colimits of constant diagrams, a functor with a
universal arrow out of `o` preserves small limits.

See more: Lurie, *Higher topos theory*, Proposition 5.1.3.2.

## Main results

* `InfinityCat.preservesSmallLimits_of_isUniversalArrow`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C D : SSet.{u}}

/-- A functor with a universal arrow out of an object of which every object of the target is the
colimit of a constant diagram preserves small limits. -/
theorem preservesSmallLimits_of_isUniversalArrow [Quasicategory C] [Quasicategory D] {G : D ⟶ C}
    {o : C _⦋0⦌} {d : D _⦋0⦌} {e : Edge o (G.app _ d)} (he : IsUniversalArrow G e)
    (hgen : ∀ x : C _⦋0⦌, ∃ (L : SSet.{u}) (h : L ⊗ Δ[1] ⟶ C),
      ι₀ ≫ h = SSet.const o ∧ IsColimitCocone h x) :
    PreservesSmallLimits.{w} G := fun _ _ p c hc =>
  (mapsToLimit_iff_isLimitCone_coneSpaceMap G (p := p) c).2
    (isLimitCone_coneSpaceMap_of_isStronglyInitial
      (underObjects.isStronglyInitial_of_isUniversalArrow he) hgen hc)

end InfinityCat
