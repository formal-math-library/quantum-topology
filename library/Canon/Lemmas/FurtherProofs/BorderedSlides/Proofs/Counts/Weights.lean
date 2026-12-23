/-
Weights of domains on the darts of a map.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Turn

/-!
# Weights

The weight of a domain is at least the sum of its values around any points of the two generators,
and at every point of only one of them this sum is positive.  If no domain without corners is
non-negative but zero, a domain is determined by a smaller function with the same corners.

## Main results

* `FurtherProofs.BorderedSlides.sum_around_le`: the values around some points.
* `FurtherProofs.BorderedSlides.IsDomain.one_le_around`: the values around a corner.
* `FurtherProofs.BorderedSlides.IsDomain.eq_of_le`: uniqueness.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {F X Y : Set M.Dart} {v w : M.Dart → ℤ}

/-- A dart at the crossing of another has the same crossing. -/
theorem crossing_eq {x y : M.Dart} (h : y ∈ crossing x) : crossing y = crossing x := by
  ext d
  rcases h with rfl | rfl | rfl | rfl <;> simp only [mem_crossing, M.fA_fB, M.fA_fA, M.fB_fB]
  all_goals tauto

/-- A dart lies at its crossing. -/
theorem self_mem_crossing (x : M.Dart) : x ∈ crossing x := .inl rfl

/-- Lying at one crossing is symmetric. -/
theorem mem_crossing_comm {x y : M.Dart} : y ∈ crossing x ↔ x ∈ crossing y :=
  ⟨fun h => crossing_eq h ▸ self_mem_crossing x, fun h => crossing_eq h ▸ self_mem_crossing y⟩

/-- The sum of the values around the crossing of a dart. -/
def around (v : M.Dart → ℤ) (d : M.Dart) : ℤ := v d + v (M.fA d) + v (M.fB d) + v (M.fA (M.fB d))

/-- Sums of non-negative functions. -/
theorem dartSum_nonneg (hv : ∀ d, 0 ≤ v d) (X : Set M.Dart) : 0 ≤ dartSum X v :=
  finsum_mem_induction _ le_rfl (fun _ _ => add_nonneg) fun d _ => hv d

/-- Sums over disjoint sets. -/
theorem dartSum_union {X Y : Set M.Dart} (h : Disjoint X Y) (v : M.Dart → ℤ) :
    dartSum (X ∪ Y) v = dartSum X v + dartSum Y v :=
  finsum_mem_union h X.toFinite Y.toFinite

/-- The sum over a crossing. -/
theorem dartSum_crossing (d : M.Dart) (v : M.Dart → ℤ) : dartSum (crossing d) v = around v d := by
  classical
  have h : crossing d = ({d, M.fA d, M.fB d, M.fA (M.fB d)} : Finset M.Dart) := by
    ext x
    simp [mem_crossing]
  rw [dartSum, h, finsum_mem_coe_finset, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton, around]
  · ring
  · simpa using (fA_ne (M.fB d)).symm
  · simpa [M.fA_ne_fB d, M.fA_injective.eq_iff] using (fB_ne d).symm
  · simpa [(fA_ne d).symm, (fB_ne d).symm] using (fA_fB_ne d).symm

/-- **The values around some points** of a set of crossings. -/
theorem sum_around_le (hv : ∀ d, 0 ≤ v d) (l : List M.Dart) :
    ∀ X : Set M.Dart, (∀ x ∈ l, crossing x ⊆ X) → l.Pairwise (fun x y => y ∉ crossing x) →
      (l.map (around v)).sum ≤ dartSum X v := by
  induction l with
  | nil => exact fun X _ _ => dartSum_nonneg hv X
  | cons d l ih =>
    intro X hX hl
    rw [List.pairwise_cons] at hl
    have hd := hX d (by simp)
    rw [← Set.union_sdiff_cancel hd, dartSum_union Set.disjoint_sdiff_right, dartSum_crossing,
      List.map_cons, List.sum_cons]
    have hsub : ∀ x ∈ l, crossing x ⊆ X \ crossing d := fun x hx y hy =>
      ⟨hX x (by simp [hx]) hy, fun h => hl.1 x hx (crossing_eq h ▸ mem_crossing_comm.1 hy)⟩
    linarith [ih _ hsub hl.2]

/-- The values at some darts of a set. -/
theorem dartSum_le {s : Finset M.Dart} (hv : ∀ d, 0 ≤ v d) (hs : ↑s ⊆ X) :
    ∑ d ∈ s, v d ≤ dartSum X v := by
  rw [← Set.union_sdiff_cancel hs, dartSum_union Set.disjoint_sdiff_right, dartSum,
    finsum_mem_coe_finset]
  exact le_add_of_nonneg_right (dartSum_nonneg hv _)

/-- A sign is one or minus one. -/
theorem dartSign_eq (d : M.Dart) : dartSign d = 1 ∨ dartSign d = -1 := by
  cases h : M.parity d <;> simp [dartSign, h]

namespace IsDomain

variable (hv : IsDomain F X Y v)
include hv

/-- **The values around a corner.** -/
theorem one_le_around {d : M.Dart} (hd : d ∈ F) (h : ¬ (d ∈ X ↔ d ∈ Y)) : 1 ≤ around v d := by
  classical
  have hc := hv.corner d hd
  have h0 := hv.nonneg d
  have h1 := hv.nonneg (M.fA d)
  have h2 := hv.nonneg (M.fB d)
  have h3 := hv.nonneg (M.fA (M.fB d))
  unfold cornerSum at hc
  unfold around
  by_cases hX : d ∈ X <;> by_cases hY : d ∈ Y <;> rcases dartSign_eq d with hs | hs <;>
    simp [hX, hY, hs] at hc h <;> omega

/-- The drop across the circle along its side. -/
theorem drop_turn (d : M.Dart) :
    v (turn M d) - v (M.fB (turn M d)) = v d - v (M.fB d) - cornerSum v d := by
  rw [turn_apply, hv.sB, ← M.sB_fB, hv.sB, ← M.fA_fB, cornerSum]
  ring

/-- **Uniqueness.**  A function with the same corners that is not larger is the same, if only zero
is a domain without corners. -/
theorem eq_of_le (hF : ∀ u : M.Dart → ℤ, IsDomain F ∅ ∅ u → u = 0) (hA : ∀ d, w (M.sA d) = w d)
    (hB : ∀ d, w (M.sB d) = w d) (hc : ∀ d ∈ F, cornerSum w d = cornerSum v d)
    (h0 : ∀ d, 0 ≤ w d) (hle : ∀ d, w d ≤ v d) : v = w := by
  refine sub_eq_zero.1 <|
    hF _ ⟨fun d => ?_, fun d => ?_, fun d hd => ?_, fun d => ?_, fun d hd => ?_⟩
  · simp [hA, hv.sA]
  · simp [hB, hv.sB]
  · have h1 := hv.marked d hd
    have h2 := hle d
    have h3 := h0 d
    simp only [Pi.sub_apply]
    omega
  · exact sub_nonneg.2 (hle d)
  · have := hc d hd
    simp only [cornerSum, Pi.sub_apply] at this ⊢
    simp only [Set.indicator_empty, sub_self, mul_zero]
    linarith

end IsDomain

end FurtherProofs.BorderedSlides
