import Canon.Bridge.Proofs.InfinityCat.IndCompletion.StableCriterion
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.FullyFaithfulHo
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.Proofs.ConservativeRestriction
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.EquivalentValues

/-!
# Values of a fully faithful functor on a class of objects

The objects equivalent to values of a fully faithful functor on a class of objects are closed under
the colimits and the retracts under which this class is closed.

## Main results

* `FurtherTheorems.IntegralTransforms.mem_valuesOn_of_isColimitCocone`
* `FurtherTheorems.IntegralTransforms.nonempty_retract_of_isFullyFaithful`
* `FurtherTheorems.IntegralTransforms.mem_valuesOn_of_retract`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

namespace FurtherTheorems.IntegralTransforms

variable {X Y : SSet.{u}}

/-- The objects equivalent to values of a map on a class of objects. -/
def valuesOn (f : X ⟶ Y) (S : Set (X _⦋0⦌)) : Set (Y _⦋0⦌) :=
  {y | ∃ x ∈ S, Nonempty (hoObj (f.app _ x) ≅ hoObj y)}

variable [Quasicategory X] [Quasicategory Y] {f : X ⟶ Y} {S : Set (X _⦋0⦌)}

/-- A colimit of objects equivalent to values on a class closed under colimits of the shape is
equivalent to such a value. -/
theorem mem_valuesOn_of_isColimitCocone (hf : InfinityCat.IsFullyFaithful f) {L : SSet.{u}}
    (hX : HasColimitsOfShape L X) (hpres : PreservesColimitsOfShape L f)
    (hY : HasColimitsOfShape L Y)
    (hS : ∀ (h : L ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌), IsColimitCocone h x →
      (∀ k, (ι₀ ≫ h).app _ k ∈ S) → x ∈ S)
    {h : L ⊗ Δ[1] ⟶ Y} {y : Y _⦋0⦌} (hy : IsColimitCocone h y)
    (hv : ∀ k, (ι₀ ≫ h).app _ k ∈ valuesOn f S) : y ∈ valuesOn f S := by
  have := InfinityCat.quasicategory_fullSubcomplex S
  let f' : (InfinityCat.fullSubcomplex X S : SSet.{u}) ⟶ Y := (InfinityCat.fullSubcomplex X S).ι ≫ f
  have hf' : InfinityCat.IsFullyFaithful f' :=
    isFullyFaithful_comp_of_quasicategory (isFullyFaithful_fullSubcomplex_ι S) hf
  have hpres' : PreservesColimitsOfShape L f' := fun h x hh => by
    have h₁ := hpres _ _ (preservesColimitsOfShape_fullSubcomplex_ι hX hS h x hh)
    rwa [Category.assoc] at h₁
  obtain ⟨h', x', c, h'₀, hh', ⟨i⟩⟩ := exists_isColimitCocone_of_isFullyFaithful hf' hY
    (hasColimitsOfShape_fullSubcomplex hX hS) hpres' (ι₀ ≫ h) fun k => by
      obtain ⟨x, hx, ⟨i⟩⟩ := hv k
      exact ⟨⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩, exists_isInvertibleEdge_of_iso i⟩
  obtain ⟨j⟩ := hh'.nonempty_iso_of_isIso hy h'₀ rfl (Iso.refl _)
  exact ⟨c.1, (vertex_mem_fullSubcomplex_iff _).1 c.2, ⟨i.symm ≪≫ j⟩⟩

/-- Retracts between values of a fully faithful functor come from its source. -/
theorem nonempty_retract_of_isFullyFaithful (hf : InfinityCat.IsFullyFaithful f)
    {x x' : X _⦋0⦌} (r : Retract (hoObj (f.app _ x')) (hoObj (f.app _ x))) :
    Nonempty (Retract (hoObj x') (hoObj x)) := by
  let Φ := (hoFunctor.map f).toFunctor
  have : Φ.Faithful := faithful_mapHomotopyCategory_of_isFullyFaithful hf.toQuasicategory
  have : Φ.Full := full_mapHomotopyCategory_of_isFullyFaithful hf.toQuasicategory
  obtain ⟨a, ha⟩ := Φ.map_surjective (X := hoObj x') (Y := hoObj x) r.i
  obtain ⟨b, hb⟩ := Φ.map_surjective (X := hoObj x) (Y := hoObj x') r.r
  exact ⟨a, b, Φ.map_injective (by
    rw [Φ.map_comp, ha, hb, Φ.map_id]
    exact r.retract)⟩

/-- A retract of an object equivalent to a value on a class closed under retracts is equivalent to
such a value. -/
theorem mem_valuesOn_of_retract (hf : InfinityCat.IsFullyFaithful f)
    [IsIdempotentComplete (hoFunctor.obj X)]
    (hS : ∀ {x y : X _⦋0⦌}, Retract (hoObj y) (hoObj x) → x ∈ S → y ∈ S)
    {y y' : Y _⦋0⦌} (r : Retract (hoObj y') (hoObj y)) (hy : y ∈ valuesOn f S) :
    y' ∈ valuesOn f S := by
  obtain ⟨x, hx, ⟨i⟩⟩ := hy
  have r' : Retract (hoObj y') (hoObj (f.app _ x)) := r.trans (Retract.ofIso i.symm)
  obtain ⟨c, ⟨j⟩⟩ := exists_iso_app_of_retract hf.toQuasicategory r'
  obtain ⟨r₂⟩ := nonempty_retract_of_isFullyFaithful hf ((Retract.ofIso j).trans r')
  exact ⟨c, hS r₂ hx, ⟨j⟩⟩

end FurtherTheorems.IntegralTransforms
