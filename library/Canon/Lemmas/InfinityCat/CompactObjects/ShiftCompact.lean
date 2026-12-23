import Canon.InfinityCat.TStructure
import Canon.Lemmas.InfinityCat.CompactTriangulated

/-!
# Shifts of compact objects

In a stable infinity-category with pushouts an object is compact exactly when its shifts are.

## Main results

* `InfinityCat.IsShift.isCardinalCompact_iff`: compactness of shifts.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-- **An object is compact exactly when its shift is.** -/
theorem IsShift.isCardinalCompact_iff (hC : IsStableCategory C)
    (hp : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C) {n : ℤ} {x y : C _⦋0⦌}
    (h : IsShift C n x y) :
    SSet.IsCardinalCompact.{w} Cardinal.aleph0 x ↔
      SSet.IsCardinalCompact.{w} Cardinal.aleph0 y := by
  have := hC.quasicategory
  have key : ∀ (m : ℕ) {a b : C _⦋0⦌}, IsIteratedSuspension C m a b →
      (SSet.IsCardinalCompact.{w} Cardinal.aleph0 a ↔
        SSet.IsCardinalCompact.{w} Cardinal.aleph0 b) := by
    intro m
    induction m with
    | zero =>
      rintro a b ⟨e⟩
      exact ⟨isCardinalCompact_of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩,
        isCardinalCompact_of_retract ⟨e.hom, e.inv, e.hom_inv_id⟩⟩
    | succ m ih =>
      rintro a b ⟨c, hac, hcb⟩
      exact (isCardinalCompact_iff_of_isSuspension hC hp hac).trans (ih hcb)
  match n with
  | .ofNat m => exact key m h
  | .negSucc m => exact (key (m + 1) h).symm

end InfinityCat
