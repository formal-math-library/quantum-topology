/-
The Bruschlinsky group of a union of two compact sets.
-/
import Mathlib.Topology.Homotopy.Contractible

/-!
# The Bruschlinsky group of a union of two compact sets

If two compact subsets `A` and `B` of a Hausdorff space meet in a contractible set, then a class
of maps from `A ∪ B` to the circle is the same thing as a pair of classes on `A` and on `B`: the
Mayer–Vietoris sequence of the closed cover, whose end terms vanish.

## Main results

* `Bruschlinsky.exists_continuousMap_union`: continuous maps on two closed sets that agree on
  the intersection paste to a continuous map on the union.
-/

open Topology Module

noncomputable section

namespace FurtherProofs.RationalSurgery.Bruschlinsky

variable {Y : Type*} [TopologicalSpace Y]

/-- **Pasting on a closed cover.**  Continuous maps on two closed sets that agree on the
intersection are the restrictions of one continuous map on the union. -/
theorem exists_continuousMap_union {Z : Type*} [TopologicalSpace Z] {A B : Set Y}
    (hA : IsClosed A) (hB : IsClosed B) (f : C(↥A, Z)) (g : C(↥B, Z))
    (hfg : ∀ (x : Y) (ha : x ∈ A) (hb : x ∈ B), f ⟨x, ha⟩ = g ⟨x, hb⟩) :
    ∃ w : C(↥(A ∪ B), Z), (∀ a : ↥A, w (Set.inclusion Set.subset_union_left a) = f a) ∧
      ∀ b : ↥B, w (Set.inclusion Set.subset_union_right b) = g b := by
  classical
  let w : ↥(A ∪ B) → Z := fun x =>
    if h : (x : Y) ∈ A then f ⟨x, h⟩ else g ⟨x, x.2.resolve_left h⟩
  have hwA : ∀ a : ↥A, w (Set.inclusion Set.subset_union_left a) = f a := fun a => by
    simp [w, a.2]
  have hwB : ∀ b : ↥B, w (Set.inclusion Set.subset_union_right b) = g b := fun b => by
    by_cases h : (b : Y) ∈ A
    · simp only [w, h, dite_true]
      exact hfg b h b.2
    · simp [w, h]
  have hcA : ContinuousOn w (Subtype.val ⁻¹' A) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Subtype.val ⁻¹' A : Set ↥(A ∪ B)).domRestrict w
        = fun x : ↥(Subtype.val ⁻¹' A : Set ↥(A ∪ B)) => f ⟨(x : ↥(A ∪ B)), x.2⟩ := by
      funext x
      have hx : ((x : ↥(A ∪ B)) : Y) ∈ A := x.2
      simp [w, hx]
    rw [this]
    exact f.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  have hcB : ContinuousOn w (Subtype.val ⁻¹' B) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Subtype.val ⁻¹' B : Set ↥(A ∪ B)).domRestrict w
        = fun x : ↥(Subtype.val ⁻¹' B : Set ↥(A ∪ B)) => g ⟨(x : ↥(A ∪ B)), x.2⟩ := by
      funext x
      have hx : ((x : ↥(A ∪ B)) : Y) ∈ B := x.2
      exact hwB ⟨_, hx⟩
    rw [this]
    exact g.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  have hcov : (Subtype.val ⁻¹' A : Set ↥(A ∪ B)) ∪ Subtype.val ⁻¹' B = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
    exact x.2
  have hw : Continuous w := by
    rw [← continuousOn_univ, ← hcov]
    exact hcA.union_of_isClosed hcB (hA.preimage continuous_subtype_val)
      (hB.preimage continuous_subtype_val)
  exact ⟨⟨w, hw⟩, hwA, hwB⟩

end FurtherProofs.RationalSurgery.Bruschlinsky
