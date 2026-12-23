/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The exposed face around a point of a polyhedron

Near a point `x` of a polyhedron only the inequalities count that are equalities at `x`.  The
face that has `x` in its relative interior is parallel to the common kernel of their functionals.

## Main results

* `Published3.Links.exists_isExposed_iff_finrank`: the dimension of this face is the dimension of
  the common kernel.
-/

open Set Topology Module

namespace Published3.Links

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- From a point in the relative interior of `F` one can move a little in every direction of the
affine span of `F`. -/
theorem eventually_smul_add_mem {F : Set E} {x v : E} (hx : x ∈ intrinsicInterior ℝ F)
    (hv : v ∈ vectorSpan ℝ F) : ∀ᶠ t in 𝓝 (0 : ℝ), t • v + x ∈ F := by
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 hx
  have hmem : ∀ t : ℝ, t • v + (y : E) ∈ affineSpan ℝ F := fun t =>
    AffineSubspace.vadd_mem_of_mem_direction
      (by rw [direction_affineSpan]; exact Submodule.smul_mem _ t hv) y.2
  have hc : Continuous fun t : ℝ => (⟨t • v + (y : E), hmem t⟩ : affineSpan ℝ F) := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have h0 : (⟨(0 : ℝ) • v + (y : E), hmem 0⟩ : affineSpan ℝ F) = y := Subtype.ext (by simp)
  have := hc.continuousAt (x := 0) |>.eventually_mem
    (s := interior ((↑) ⁻¹' F : Set (affineSpan ℝ F))) (by
      rw [h0]; exact isOpen_interior.mem_nhds hy)
  filter_upwards [this] with t ht
  exact interior_subset (s := ((↑) ⁻¹' F : Set (affineSpan ℝ F))) ht

/-- If `F` lies in the translate of a subspace `V` through its point `x` and fills it near `x`,
then `V` is the direction of `F` and `x` is in the relative interior of `F`. -/
theorem vectorSpan_eq_and_mem_intrinsicInterior {F : Set E} {x : E} {V : Submodule ℝ E}
    (hx : x ∈ F) (hF : ∀ y ∈ F, y - x ∈ V) (hnear : ∀ᶠ y in 𝓝 x, y - x ∈ V → y ∈ F) :
    vectorSpan ℝ F = V ∧ x ∈ intrinsicInterior ℝ F := by
  have hV : vectorSpan ℝ F = V := by
    refine le_antisymm ?_ fun v hv => ?_
    · rw [vectorSpan_eq_span_vsub_set_right ℝ hx, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      exact hF y hy
    · have hc : Filter.Tendsto (fun t : ℝ => t • v + x) (𝓝 0) (𝓝 x) := by
        have : Continuous fun t : ℝ => t • v + x := by fun_prop
        simpa using this.tendsto 0
      obtain ⟨t, ht, ht0⟩ := ((hc.eventually hnear).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
      have := vsub_mem_vectorSpan ℝ (ht (by simpa using V.smul_mem t hv)) hx
      rw [vsub_eq_sub, add_sub_cancel_right] at this
      exact (Submodule.smul_mem_iff _ ht0).1 this
  refine ⟨hV, mem_intrinsicInterior.2 ⟨⟨x, subset_affineSpan ℝ F hx⟩, ?_, rfl⟩⟩
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [continuous_subtype_val.continuousAt.eventually hnear] with y hy
  refine hy ?_
  rw [← hV, ← direction_affineSpan]
  exact AffineSubspace.vsub_mem_direction y.2 (subset_affineSpan ℝ F hx)

end

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- Let `x` be a point of `P` at which the functionals of a finite set `T` take their largest
values on `P`, let the points near `x` with no larger values lie in `P`, and let `V` be the common
kernel of `T`.  Then `x` is inside a face of dimension `k` exactly when `V` has dimension `k`. -/
theorem exists_isExposed_iff_finrank {P : Set E} {x : E} {T : Finset (Dual ℝ E)} {k : ℕ}
    {V : Submodule ℝ E} (hx : x ∈ P) (hle : ∀ a ∈ T, ∀ y ∈ P, a y ≤ a x)
    (hnear : ∀ᶠ y in 𝓝 x, (∀ a ∈ T, a y ≤ a x) → y ∈ P)
    (hV : ∀ v, v ∈ V ↔ ∀ a ∈ T, a v = 0) :
    (∃ F, IsExposed ℝ P F ∧ Module.rank ℝ (vectorSpan ℝ F) = k ∧ x ∈ intrinsicInterior ℝ F) ↔
      finrank ℝ V = k := by
  have hline : ∀ v ∈ V, ∀ᶠ t in 𝓝 (0 : ℝ), t • v + x ∈ P := by
    intro v hv
    have hc : Filter.Tendsto (fun t : ℝ => t • v + x) (𝓝 0) (𝓝 x) := by
      have : Continuous fun t : ℝ => t • v + x := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hc.eventually hnear] with t ht
    exact ht fun a ha => by rw [map_add, map_smul, (hV v).1 hv a ha, smul_zero, zero_add]
  have hneg := (continuous_neg (G := ℝ)).tendsto 0
  rw [neg_zero] at hneg
  constructor
  · rintro ⟨F, hF, hk, hxF⟩
    suffices h : vectorSpan ℝ F = V by
      rwa [h, ← finrank_eq_rank, Nat.cast_inj] at hk
    obtain ⟨l, rfl⟩ := hF ⟨x, intrinsicInterior_subset hxF⟩
    have hxm := intrinsicInterior_subset hxF
    refine le_antisymm (fun v hv => (hV v).2 fun a ha => ?_) fun v hv => ?_
    · have h1 := eventually_smul_add_mem hxF hv
      obtain ⟨t, ⟨h3, h4⟩, ht : 0 < t⟩ := ((h1.and (hneg.eventually h1)).filter_mono
        nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
      have h5 := hle a ha _ h3.1
      have h6 := hle a ha _ h4.1
      rw [map_add, map_smul, smul_eq_mul] at h5 h6
      nlinarith
    · have h1 := hline v hv
      obtain ⟨t, ⟨h3, h4⟩, ht : 0 < t⟩ := ((h1.and (hneg.eventually h1)).filter_mono
        nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
      have h5 := hxm.2 _ h3
      have h6 := hxm.2 _ h4
      rw [map_add, map_smul, smul_eq_mul] at h5 h6
      have h7 : t * l v = 0 := by nlinarith
      have h8 : ∀ y ∈ P, l y ≤ l (t • v + x) := fun y hy => (hxm.2 y hy).trans_eq (by
        rw [map_add, map_smul, smul_eq_mul, h7, zero_add])
      have := vsub_mem_vectorSpan ℝ (s := {z ∈ P | ∀ y ∈ P, l y ≤ l z}) ⟨h3, h8⟩ hxm
      rw [vsub_eq_sub, add_sub_cancel_right] at this
      exact (Submodule.smul_mem_iff _ ht.ne').1 this
  · intro hk
    set l : StrongDual ℝ E := LinearMap.toContinuousLinearMap (∑ a ∈ T, a) with hl
    have hl' : ∀ y, l y = ∑ a ∈ T, a y := fun y => by
      rw [hl, LinearMap.coe_toContinuousLinearMap', LinearMap.sum_apply]
    have hmax : ∀ y ∈ P, l y ≤ l x := fun y hy => by
      rw [hl', hl']; exact Finset.sum_le_sum fun a ha => hle a ha y hy
    have hmem : ∀ y ∈ P, l x ≤ l y ↔ y - x ∈ V := by
      intro y hy
      rw [hV, hl', hl']
      constructor
      · intro h a ha
        rw [map_sub, sub_eq_zero]
        exact (Finset.sum_eq_sum_iff_of_le fun a ha => hle a ha y hy).1
          (le_antisymm (Finset.sum_le_sum fun a ha => hle a ha y hy) h) a ha
      · intro h
        refine (Finset.sum_congr rfl fun a ha => ?_).le
        have := h a ha
        rw [map_sub, sub_eq_zero] at this
        exact this.symm
    obtain ⟨h1, h2⟩ := vectorSpan_eq_and_mem_intrinsicInterior (V := V)
      (F := l.toExposed P) (x := x) ⟨hx, hmax⟩ (fun y hy => (hmem y hy.1).1 (hy.2 x hx)) (by
        filter_upwards [hnear] with y hy hyV
        have hyP := hy fun a ha => by
          have := (hV _).1 hyV a ha
          rw [map_sub, sub_eq_zero] at this
          exact this.le
        exact ⟨hyP, fun z hz => (hmax z hz).trans ((hmem y hyP).2 hyV)⟩)
    exact ⟨l.toExposed P, ContinuousLinearMap.toExposed.isExposed,
      by rw [h1, ← finrank_eq_rank, hk], h2⟩

end Published3.Links
