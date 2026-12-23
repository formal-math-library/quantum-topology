/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.DiscBands

/-!
# A disc with flaps is simply connected

Let `C` be a compact simply connected subset of a Hausdorff space and let `f i` be finitely many
embedded squares, pairwise disjoint, each of which meets `C` exactly in its side `s = 0`: a
*flap* of `C`.  The union of `C` and of the flaps is pushed into `C`, each flap towards its side
on `C`, so it is simply connected.

## Main results

* `FundamentalGroup.isSimplyConnected_union_flaps`: the set `C` with its flaps is simply
  connected.
-/

open Set Function unitInterval Topology

noncomputable section

namespace FundamentalGroup

namespace DiscFlaps

/-- The push of the unit square towards its side `s = 0`, at time `s`: the first coordinate is
multiplied by `1 - s`. -/
def pushSquare (s : I) (p : I × I) : I × I :=
  (⟨(1 - (s : ℝ)) * p.1, mul_nonneg (by linarith [s.2.2]) p.1.2.1,
    mul_le_one₀ (by linarith [s.2.1]) p.1.2.1 p.1.2.2⟩, p.2)

/-- The push of the square is continuous in the time and in the point. -/
theorem continuous_pushSquare : Continuous fun z : I × (I × I) => pushSquare z.1 z.2 := by
  unfold pushSquare
  fun_prop

/-- At time `0` the points of the square are in place. -/
theorem pushSquare_zero (p : I × I) : pushSquare 0 p = p := by
  refine Prod.ext (Subtype.ext ?_) rfl
  show (1 - ((0 : I) : ℝ)) * (p.1 : ℝ) = p.1
  rw [Icc.coe_zero, sub_zero, one_mul]

/-- The points of the side `s = 0` of the square stay in place. -/
theorem pushSquare_of_fst_eq {p : I × I} (h : p.1 = 0) (s : I) : pushSquare s p = p := by
  refine Prod.ext (Subtype.ext ?_) rfl
  show (1 - (s : ℝ)) * (p.1 : ℝ) = p.1
  rw [h, Icc.coe_zero, mul_zero]

/-- At time `1` every point of the square has arrived on the side `s = 0`. -/
theorem pushSquare_one_fst (p : I × I) : (pushSquare 1 p).1 = 0 := by
  refine Subtype.ext ?_
  show (1 - ((1 : I) : ℝ)) * (p.1 : ℝ) = ((0 : I) : ℝ)
  rw [Icc.coe_one, sub_self, zero_mul, Icc.coe_zero]

section Flaps

variable {X : Type*} [TopologicalSpace X] {ι : Type*} (f : ι → C(I × I, X))

open Classical in
/-- The push of the flaps towards their sides `s = 0`, at time `s`; the points outside the flaps
stay in place. -/
def push (s : I) (x : X) : X :=
  if h : ∃ i, x ∈ range (f i) then f h.choose (pushSquare s (invFun (f h.choose) x)) else x

variable {f} {C : Set X}

/-- The points outside the flaps stay in place. -/
theorem push_of_forall_notMem (s : I) {x : X} (hx : ∀ i, x ∉ range (f i)) : push f s x = x := by
  rw [push, dif_neg]
  rintro ⟨i, hi⟩
  exact hx i hi

variable (hf : ∀ i, Injective (f i))
  (hdisj : ∀ i j, i ≠ j → Disjoint (range (f i)) (range (f j)))
  (hfC : ∀ i, range (f i) ∩ C = f i '' {p | p.1 = 0})

include hf hfC in
/-- A point of a flap lies in `C` if and only if it lies on the side `s = 0` of the flap. -/
theorem apply_mem_iff {i : ι} {p : I × I} : f i p ∈ C ↔ p.1 = 0 := by
  constructor
  · intro h
    have h1 : f i p ∈ f i '' {p | p.1 = 0} := by
      rw [← hfC]
      exact ⟨mem_range_self p, h⟩
    exact (hf i).mem_set_image.1 h1
  · intro h
    have h1 : f i p ∈ range (f i) ∩ C := by
      rw [hfC]
      exact mem_image_of_mem _ h
    exact h1.2

include hf hdisj in
/-- The push of a point of a flap is the point of this flap with the pushed coordinates. -/
theorem push_apply (s : I) (i : ι) (p : I × I) : push f s (f i p) = f i (pushSquare s p) := by
  have h : ∃ j, f i p ∈ range (f j) := ⟨i, mem_range_self p⟩
  have hi : h.choose = i := by
    by_contra hne
    exact (hdisj _ _ hne).le_bot ⟨h.choose_spec, mem_range_self p⟩
  rw [push, dif_pos h, hi, leftInverse_invFun (hf i) p]

include hf hdisj in
/-- At time `0` all points are in place. -/
theorem push_zero (x : X) : push f 0 x = x := by
  by_cases h : ∃ i, x ∈ range (f i)
  · obtain ⟨i, p, rfl⟩ := h
    rw [push_apply hf hdisj, pushSquare_zero]
  · exact push_of_forall_notMem 0 fun i hi => h ⟨i, hi⟩

include hf hdisj hfC in
/-- The points of `C` stay in place. -/
theorem push_of_mem (s : I) {x : X} (hx : x ∈ C) : push f s x = x := by
  by_cases h : ∃ i, x ∈ range (f i)
  · obtain ⟨i, p, rfl⟩ := h
    rw [push_apply hf hdisj, pushSquare_of_fst_eq ((apply_mem_iff hf hfC).1 hx)]
  · exact push_of_forall_notMem s fun i hi => h ⟨i, hi⟩

include hf hdisj hfC in
/-- The push preserves the set `C` with its flaps. -/
theorem push_mem (s : I) {x : X} (hx : x ∈ C ∪ ⋃ i, range (f i)) :
    push f s x ∈ C ∪ ⋃ i, range (f i) := by
  rcases hx with hC | hR
  · rw [push_of_mem hf hdisj hfC s hC]
    exact Or.inl hC
  · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hR
    rw [push_apply hf hdisj]
    exact Or.inr (mem_iUnion.2 ⟨i, mem_range_self _⟩)

include hf hdisj hfC in
/-- At time `1` every point has arrived in `C`. -/
theorem push_one_mem {x : X} (hx : x ∈ C ∪ ⋃ i, range (f i)) : push f 1 x ∈ C := by
  rcases hx with hC | hR
  · rw [push_of_mem hf hdisj hfC 1 hC]
    exact hC
  · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hR
    rw [push_apply hf hdisj, apply_mem_iff hf hfC]
    exact pushSquare_one_fst p

variable [T2Space X]

include hf hdisj hfC in
/-- The push is continuous in the time and in the point on the set `C` with its flaps. -/
theorem continuous_push [Finite ι] (hC : IsCompact C) :
    Continuous fun z : I × ↥(C ∪ ⋃ i, range (f i)) => push f z.1 z.2 := by
  let F : Option ι → Set (I × ↥(C ∪ ⋃ i, range (f i))) := fun o =>
    o.elim {z | (z.2 : X) ∈ C} fun i => {z | (z.2 : X) ∈ range (f i)}
  refine (locallyFinite_of_finite F).continuous ?_ ?_ ?_
  · refine eq_univ_of_forall fun z => ?_
    rcases z.2.2 with h | h
    · exact mem_iUnion.2 ⟨none, h⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨some i, hi⟩
  · rintro (_ | i)
    · exact hC.isClosed.preimage (by fun_prop)
    · exact (isCompact_range (f i).continuous).isClosed.preimage (by fun_prop)
  · rintro (_ | i)
    · refine (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun z hz => ?_
      exact push_of_mem hf hdisj hfC z.1 hz
    · have h1 : ContinuousOn
          (fun z : I × ↥(C ∪ ⋃ i, range (f i)) => (z.1, invFun (f i) (z.2 : X)))
          (F (some i)) :=
        continuousOn_fst.prodMk ((DiscBands.continuousOn_invFun hf i).comp
          (continuous_subtype_val.comp continuous_snd).continuousOn fun z hz => hz)
      refine ((f i).continuous.comp_continuousOn
        (continuous_pushSquare.comp_continuousOn h1)).congr fun z hz => ?_
      obtain ⟨p, hp⟩ : ∃ p, f i p = (z.2 : X) := hz
      show push f z.1 (z.2 : X) = f i (pushSquare z.1 (invFun (f i) (z.2 : X)))
      rw [← hp, push_apply hf hdisj, leftInverse_invFun (hf i) p]

end Flaps

end DiscFlaps

open DiscFlaps in
/-- **A disc with flaps.**  Let `C` be a compact simply connected subset of a Hausdorff space
and let `f i` be finitely many embedded squares, pairwise disjoint, each meeting `C` exactly in
its side `s = 0`.  Then the union of `C` and of the squares is simply connected. -/
theorem isSimplyConnected_union_flaps {X : Type*} [TopologicalSpace X] [T2Space X] {ι : Type*}
    [Finite ι] {C : Set X} (hC : IsCompact C) (hCsc : IsSimplyConnected C)
    (f : ι → C(I × I, X)) (hf : ∀ i, Injective (f i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (range (f i)) (range (f j)))
    (hfC : ∀ i, range (f i) ∩ C = f i '' {p | p.1 = 0}) :
    IsSimplyConnected (C ∪ ⋃ i, range (f i)) :=
  DiscBands.isSimplyConnected_of_deformation_into hCsc subset_union_left (push f)
    (continuous_push hf hdisj hfC hC) (fun s _ hx => push_mem hf hdisj hfC s hx)
    (fun x _ => push_zero hf hdisj x) (fun _ hx => push_one_mem hf hdisj hfC hx)
    fun _ hx => push_of_mem hf hdisj hfC 1 hx

end FundamentalGroup
