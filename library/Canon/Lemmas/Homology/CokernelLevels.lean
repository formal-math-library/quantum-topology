/-
Classes below a level of the cokernel of a null-homotopic injective endomorphism.
-/
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel

/-!
# Levels of the cokernel of a null-homotopic map

Let `f = d H + H d` be an injective endomorphism of a complex `A` with levels indexed by the
reals and `p : A → B` a chain map that is its cokernel, with a section of levels.  A cycle of `B`
is `p a + p H w` for cycles `a`, `w` of `A` that are unique up to boundaries, and if division by
`f` lowers the levels by `δ` and `H` raises them by `δ`, a cycle in the level `s` has `a` in the
level `s` and `w` in the level `s - δ`.

## Main definitions

* `Homology.HasClassBelowLevel`: some cycle of a level does not bound.
* `Homology.SpannedBelowLevel`: every class has a cycle of a level.
* `Homology.IsLevelCokernel`: the setting.

## Main results

* `Homology.IsLevelCokernel.exists_decomposition`, `Homology.IsLevelCokernel.decomposition_unique`.
* `Homology.IsLevelCokernel.hasClassBelowLevel_or`, `Homology.IsLevelCokernel.hasClassBelowLevel_and`:
  the least levels of classes.
* `Homology.IsLevelCokernel.spannedBelowLevel_and`, `Homology.IsLevelCokernel.spannedBelowLevel_max`:
  the levels of all classes.

This file contains lemmas and auxiliary definitions for them only.
-/

namespace Homology

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Some cycle of the level `s` is not a boundary. -/
def HasClassBelowLevel (d : A →ₗ[R] A) (L : ℝ → Submodule R A) (s : ℝ) : Prop :=
  ∃ z ∈ L s, d z = 0 ∧ z ∉ LinearMap.range d

/-- Every class has a cycle in the level `s`. -/
def SpannedBelowLevel (d : A →ₗ[R] A) (L : ℝ → Submodule R A) (s : ℝ) : Prop :=
  ∀ z, d z = 0 → ∃ w ∈ L s, d w = 0 ∧ z - w ∈ LinearMap.range d

/-- The chain map `p` with the section `σ` is the cokernel of the injective map `f = d H + H d`;
division of boundaries by `f` lowers the levels by `δ` and `H` raises them by `δ`. -/
structure IsLevelCokernel (dA : A →ₗ[R] A) (dB : B →ₗ[R] B) (LA : ℝ → Submodule R A)
    (LB : ℝ → Submodule R B) (f H : A →ₗ[R] A) (p : A →ₗ[R] B) (σ : B →ₗ[R] A) (δ : ℝ) :
    Prop where
  dd : ∀ a, dA (dA a) = 0
  injective : Function.Injective f
  homotopy : ∀ a, dA (H a) + H (dA a) = f a
  map_d : ∀ a, p (dA a) = dB (p a)
  map_f : ∀ a, p (f a) = 0
  exact : ∀ a, p a = 0 → ∃ w, f w = a
  section_eq : ∀ b, p (σ b) = b
  mono : ∀ {s s' : ℝ}, s ≤ s' → LA s ≤ LA s'
  map_level : ∀ s, ∀ a ∈ LA s, p a ∈ LB s
  section_level : ∀ s, ∀ b ∈ LB s, σ b ∈ LA s
  div_level : ∀ s, ∀ a ∈ LA s, ∀ w, dA a = f w → w ∈ LA (s - δ)
  homotopy_level : ∀ s, ∀ a ∈ LA s, H a ∈ LA (s + δ)

namespace IsLevelCokernel

variable {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {LA : ℝ → Submodule R A} {LB : ℝ → Submodule R B}
  {f H : A →ₗ[R] A} {p : A →ₗ[R] B} {σ : B →ₗ[R] A} {δ : ℝ}
  (h : IsLevelCokernel dA dB LA LB f H p σ δ)

include h

/-- `f` commutes with the differential. -/
theorem map_comm (a : A) : dA (f a) = f (dA a) := by
  rw [← h.homotopy a, ← h.homotopy (dA a), map_add, h.dd, h.dd, map_zero, zero_add, add_zero]

/-- The image of the homotopy of a cycle is a cycle. -/
theorem differential_map_homotopy {w : A} (hw : dA w = 0) : dB (p (H w)) = 0 := by
  have h1 := h.homotopy w
  rw [hw, map_zero, add_zero] at h1
  rw [← h.map_d, h1, h.map_f]

/-- The image of the homotopy of a boundary is a boundary. -/
theorem map_homotopy_mem_range {w : A} (hw : w ∈ LinearMap.range dA) :
    p (H w) ∈ LinearMap.range dB := by
  obtain ⟨v, rfl⟩ := hw
  refine ⟨-p (H v), ?_⟩
  rw [eq_sub_of_add_eq' (h.homotopy v), map_sub, h.map_f, map_neg, h.map_d, zero_sub]

/-- The image of a boundary is a boundary. -/
theorem map_mem_range {a : A} (ha : a ∈ LinearMap.range dA) : p a ∈ LinearMap.range dB := by
  obtain ⟨v, rfl⟩ := ha
  exact ⟨p v, (h.map_d v).symm⟩

/-- **The decomposition of a cycle of the cokernel.** -/
theorem exists_decomposition {z : B} (hz : dB z = 0) :
    ∃ a w, dA a = 0 ∧ dA w = 0 ∧ p a + p (H w) = z ∧
      ∀ s, z ∈ LB s → a ∈ LA s ∧ w ∈ LA (s - δ) := by
  obtain ⟨w, hw⟩ := h.exact (dA (σ z)) (by rw [h.map_d, h.section_eq, hz])
  have hdw : dA w = 0 := h.injective (by rw [← h.map_comm, hw, h.dd, map_zero])
  refine ⟨σ z - H w, w, ?_, hdw, by rw [map_sub, sub_add_cancel, h.section_eq], fun s hs => ?_⟩
  · have h1 := h.homotopy w
    rw [hdw, map_zero, add_zero] at h1
    rw [map_sub, h1, hw, sub_self]
  · have h1 := h.div_level s _ (h.section_level s z hs) w hw.symm
    exact ⟨sub_mem (h.section_level s z hs) (by simpa using h.homotopy_level _ _ h1), h1⟩

/-- **The decomposition is unique up to boundaries.** -/
theorem decomposition_unique {a w : A} (ha : dA a = 0) (hw : dA w = 0)
    (hz : p a + p (H w) ∈ LinearMap.range dB) :
    a ∈ LinearMap.range dA ∧ w ∈ LinearMap.range dA := by
  obtain ⟨b, hb⟩ := hz
  obtain ⟨v, hv⟩ := h.exact (dA (σ b) - (a + H w)) (by
    rw [map_sub, h.map_d, h.section_eq, hb, map_add, sub_self])
  have hw' : w = -dA v := h.injective (by
    have h1 := h.homotopy w
    rw [hw, map_zero, add_zero] at h1
    rw [map_neg, ← h.map_comm, hv, map_sub, h.dd, map_add, ha, h1, zero_add, zero_sub, neg_neg])
  refine ⟨⟨σ b - H v, ?_⟩, -v, by rw [map_neg, hw']⟩
  have h1 : dA (H v) = f v - H (dA v) := eq_sub_of_add_eq (h.homotopy v)
  rw [map_sub, h1, hv, hw', map_neg]
  abel

/-- A class of the cokernel below `s` gives one of the complex below `s` or below `s - δ`. -/
theorem hasClassBelowLevel_or {s : ℝ} (hB : HasClassBelowLevel dB LB s) :
    HasClassBelowLevel dA LA s ∨ HasClassBelowLevel dA LA (s - δ) := by
  obtain ⟨z, hzs, hz, hzr⟩ := hB
  obtain ⟨a, w, ha, hw, rfl, hl⟩ := h.exists_decomposition hz
  obtain ⟨h1, h2⟩ := hl s hzs
  by_cases har : a ∈ LinearMap.range dA
  · refine Or.inr ⟨w, h2, hw, fun hwr => hzr ?_⟩
    exact add_mem (h.map_mem_range har) (h.map_homotopy_mem_range hwr)
  · exact Or.inl ⟨a, h1, ha, har⟩

/-- A class of the complex below `s` gives classes of the cokernel below `s` and `s + δ`. -/
theorem hasClassBelowLevel_and {s : ℝ} (hA : HasClassBelowLevel dA LA s) :
    HasClassBelowLevel dB LB s ∧ HasClassBelowLevel dB LB (s + δ) := by
  obtain ⟨a, hs, ha, har⟩ := hA
  refine ⟨⟨p a, h.map_level s a hs, by rw [← h.map_d, ha, map_zero], fun hr => har ?_⟩,
    ⟨p (H a), h.map_level _ _ (h.homotopy_level s a hs), h.differential_map_homotopy ha,
      fun hr => har ?_⟩⟩
  · exact (h.decomposition_unique ha (map_zero dA) (w := 0) (by simpa using hr)).1
  · exact (h.decomposition_unique (map_zero dA) ha (a := 0) (by simpa using hr)).2

/-- If the classes of the cokernel lie below `s`, those of the complex lie below `s` and
`s - δ`. -/
theorem spannedBelowLevel_and {s : ℝ} (hB : SpannedBelowLevel dB LB s) :
    SpannedBelowLevel dA LA s ∧ SpannedBelowLevel dA LA (s - δ) := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨z, hzs, hz, hcz⟩ := hB (p c) (by rw [← h.map_d, hc, map_zero])
    obtain ⟨a, w, ha, hw, rfl, hl⟩ := h.exists_decomposition hz
    refine ⟨a, (hl s hzs).1, ha, (h.decomposition_unique (a := c - a) (w := -w)
      (by rw [map_sub, hc, ha, sub_self]) (by rw [map_neg, hw, neg_zero]) ?_).1⟩
    rw [map_sub, map_neg, map_neg, ← sub_eq_add_neg, sub_sub]
    exact hcz
  · obtain ⟨z, hzs, hz, hcz⟩ := hB (p (H c)) (h.differential_map_homotopy hc)
    obtain ⟨a, w, ha, hw, rfl, hl⟩ := h.exists_decomposition hz
    refine ⟨w, (hl s hzs).2, hw, (h.decomposition_unique (a := -a) (w := c - w)
      (by rw [map_neg, ha, neg_zero]) (by rw [map_sub, hc, hw, sub_self]) ?_).2⟩
    rw [map_neg, map_sub, map_sub]
    convert hcz using 1
    abel

/-- If the classes of the complex lie below `s`, those of the cokernel lie below the larger of
`s` and `s + δ`. -/
theorem spannedBelowLevel_max {s : ℝ} (hA : SpannedBelowLevel dA LA s) :
    SpannedBelowLevel dB LB (max s (s + δ)) := by
  intro z hz
  obtain ⟨a, w, ha, hw, rfl, -⟩ := h.exists_decomposition hz
  obtain ⟨a', ha's, ha', haa⟩ := hA a ha
  obtain ⟨w', hw's, hw', hww⟩ := hA w hw
  refine ⟨p a' + p (H w'), add_mem (h.map_level _ _ (h.mono (le_max_left _ _) ha's))
      (h.map_level _ _ (h.mono (le_max_right _ _) (h.homotopy_level s w' hw's))),
    by rw [map_add, ← h.map_d, ha', map_zero, h.differential_map_homotopy hw', add_zero], ?_⟩
  convert add_mem (h.map_mem_range haa) (h.map_homotopy_mem_range hww) using 1
  rw [map_sub, map_sub, map_sub]
  abel

end IsLevelCokernel

end Homology
