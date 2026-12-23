import Canon.Lemmas.HigherCat.Witnesses.FullPart
import Canon.Lemmas.HigherCat.Witnesses.SegalEquivalence

/-!
# Full parts of simplicial spaces that present equivalent `∞`-categories

## Main results

* `HigherCat.segalEquivalent_fullPart_range`: a fully faithful map is an equivalence with a full
  part of its target.
* `HigherCat.segalEquivalent_fullPart_image`: fully faithful maps restrict to equivalences of full
  parts.
-/

universe u

open CategoryTheory Simplicial Opposite Set

namespace HigherCat

variable {X Y : SimplicialObject SSet.{u}} {φ : X ⟶ Y}

/-- **A fully faithful map is an equivalence with the full part of its target** on the objects that
it meets. -/
theorem segalEquivalent_fullPart_range (hφ : ∀ N, IsFullyFaithfulAt φ N) :
    SegalEquivalent X (fullPart Y (range (SSet.mapπ₀ (φ.app (op ⦋0⦌))))) :=
  .rel _ _ ⟨fullPartLift φ mem_range_self, fun N => isFullyFaithfulAt_fullPartLift (hφ N),
    surjective_fullPartLift Subset.rfl⟩

/-- The path components of objects of a full part. -/
theorem range_mapπ₀_fullPartι (A : Set (SSet.π₀ (X _⦋0⦌))) :
    range (SSet.mapπ₀ ((fullPartι X A).app (op ⦋0⦌))) = A := by
  refine Subset.antisymm (range_subset_iff.2 fun c => ?_) fun c hc => ?_
  · obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    exact mem_componentsSubcomplex_zero.1 (mem_fullSimplices_zero.1 x.2)
  · obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    exact ⟨SSet.π₀.mk ⟨x, mem_fullSimplices_zero.2 (mem_componentsSubcomplex_zero.2 hc)⟩, rfl⟩

/-- **Fully faithful maps restrict to equivalences of full parts.** -/
theorem segalEquivalent_fullPart_image (hφ : ∀ N, IsFullyFaithfulAt φ N)
    (A : Set (SSet.π₀ (X _⦋0⦌))) :
    SegalEquivalent (fullPart X A) (fullPart Y (SSet.mapπ₀ (φ.app (op ⦋0⦌)) '' A)) := by
  have h := segalEquivalent_fullPart_range (φ := fullPartι X A ≫ φ) fun N =>
    (hφ N).comp_iff.2 (isFullyFaithfulAt_fullPartι N)
  have e : range (SSet.mapπ₀ ((fullPartι X A ≫ φ).app (op ⦋0⦌))) =
      SSet.mapπ₀ (φ.app (op ⦋0⦌)) '' A := by
    conv_rhs => rw [← range_mapπ₀_fullPartι A, ← range_comp]
    exact congrArg range (funext fun c => SSet.mapπ₀_comp_apply _ _ c)
  exact e ▸ h

end HigherCat
