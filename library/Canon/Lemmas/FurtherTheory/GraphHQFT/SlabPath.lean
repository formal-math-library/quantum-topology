/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.SimplyConnectedCover
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Affine

/-!
# Paths in a slab off a set of its middle plane

Let `O` be a convex set of the plane and `S` any set of the plane.  The slab over `O` off `S`
consists of the points over `O` of height between `-1` and `1` that are not at height `0` over `S`.
A path from the top of the slab to its bottom is determined up to homotopy by the place where it
passes the middle plane, up to moving this place off `S`.

## Main definitions

* `FurtherTheory.GraphHQFT.slab`: the slab.
* `FurtherTheory.GraphHQFT.passPath`: a path from the top to the bottom that passes the middle plane
  at a given place.

## Main results

* `FurtherTheory.GraphHQFT.passPath_homotopic`: the place can be moved along segments.
* `FurtherTheory.GraphHQFT.conj_passPath`: the loop by which two such paths differ does not depend
  on the ends of the paths.
* `FurtherTheory.GraphHQFT.conj_ellipse`: an ellipse around a place passes the middle plane twice.
-/

open Set
open scoped unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT

section Straight

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {T : Set V}

/-- At every time the segment between the points of the two paths lies in `T`. -/
def IsNear {a b a' b' : ↥T} (p : Path a b) (q : Path a' b') : Prop :=
  ∀ s, segment ℝ (p s : V) (q s) ⊆ T

theorem IsNear.trans {a b c a' b' c' : ↥T} {p : Path a b} {q : Path a' b'} {p₁ : Path b c}
    {q₁ : Path b' c'} (h : IsNear p q) (h₁ : IsNear p₁ q₁) :
    IsNear (p.trans p₁) (q.trans q₁) := by
  intro s
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact h _
  · exact h₁ _

theorem IsNear.symm {a b a' b' : ↥T} {p : Path a b} {q : Path a' b'} (h : IsNear p q) :
    IsNear p.symm q.symm :=
  fun s => h (σ s)

variable [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

theorem IsNear.homotopic {a b : ↥T} {p q : Path a b} (h : IsNear p q) : p.Homotopic q := by
  have hm : ∀ x : I × I, AffineMap.lineMap (p x.2 : V) (q x.2 : V) (x.1 : ℝ) ∈ T := fun x =>
    h x.2 (by
      rw [segment_eq_image_lineMap]
      exact mem_image_of_mem _ x.1.2)
  refine ⟨⟨⟨⟨fun x => ⟨_, hm x⟩, ?_⟩, fun s => ?_, fun s => ?_⟩, fun t s hs => ?_⟩⟩
  · refine Continuous.subtype_mk ?_ _
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    fun_prop
  · simp
  · simp
  · rcases hs with rfl | rfl <;> simp

/-- The straight path between two points of `T`. -/
def straight {a b : V} (h : segment ℝ a b ⊆ T) :
    Path (⟨a, h (left_mem_segment ℝ a b)⟩ : ↥T) ⟨b, h (right_mem_segment ℝ a b)⟩ where
  toFun s := ⟨AffineMap.lineMap a b (s : ℝ), h (by
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ s.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    fun_prop
  source' := by simp
  target' := by simp

@[simp]
theorem straight_apply {a b : V} (h : segment ℝ a b ⊆ T) (s : I) :
    (straight h s : V) = AffineMap.lineMap a b (s : ℝ) :=
  rfl

end Straight

/-- The points over `O`, of height between `-1` and `1`, that are not at height `0` over `S`. -/
def slab (O S : Set (ℝ × ℝ)) : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1, p.2.1) ∈ O ∧ p.2.2 ∈ Icc (-1 : ℝ) 1 ∧ (p.2.2 = 0 → (p.1, p.2.1) ∉ S)}

variable {O S : Set (ℝ × ℝ)}

theorem level_mem_slab {m : ℝ × ℝ} (hm : m ∈ O) {z : ℝ} (hz : z = 1 ∨ z = -1) :
    (m.1, m.2, z) ∈ slab O S := by
  rcases hz with rfl | rfl <;> exact ⟨hm, by norm_num, by norm_num⟩

theorem segment_subset_slab (hO : Convex ℝ O) {p q : ℝ × ℝ × ℝ} (hp : (p.1, p.2.1) ∈ O)
    (hq : (q.1, q.2.1) ∈ O) (hp' : p.2.2 ∈ Icc (-1 : ℝ) 1) (hq' : q.2.2 ∈ Icc (-1 : ℝ) 1)
    (h : p.2.2 = q.2.2 ∧ p.2.2 ≠ 0 ∨ 0 < p.2.2 * q.2.2 ∨
      Disjoint (segment ℝ (p.1, p.2.1) (q.1, q.2.1)) S) :
    segment ℝ p q ⊆ slab O S := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨hO hp hq ha hb hab, convex_Icc _ _ hp' hq' ha hb hab, fun h0 => ?_⟩
  rcases h with ⟨h, h'⟩ | h | h
  · refine absurd ?_ h'
    rw [← h0]
    simp [← h, ← add_mul, hab]
  · exfalso
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact (convex_Ioi (0 : ℝ) h₁ h₂ ha hb hab).ne' h0
    · exact (convex_Iio (0 : ℝ) h₁ h₂ ha hb hab).ne h0
  · exact h.notMem_of_mem_left ⟨a, b, ha, hb, hab, rfl⟩

theorem segment_level_subset_slab (hO : Convex ℝ O) {m y : ℝ × ℝ} (hm : m ∈ O) (hy : y ∈ O)
    {z : ℝ} (hz : z = 1 ∨ z = -1) : segment ℝ (m.1, m.2, z) (y.1, y.2, z) ⊆ slab O S := by
  rcases hz with rfl | rfl <;>
    exact segment_subset_slab hO hm hy (by norm_num) (by norm_num) (.inl (by norm_num))

theorem segment_vertical_subset_slab (hO : Convex ℝ O) {y : ℝ × ℝ} (hy : y ∈ O) (hS : y ∉ S) :
    segment ℝ (y.1, y.2, (1 : ℝ)) (y.1, y.2, -1) ⊆ slab O S :=
  segment_subset_slab hO hy hy (by norm_num) (by norm_num) <| .inr <| .inr <| by
    rw [segment_same]
    exact disjoint_singleton_left.2 hS

theorem isNear_slab (hO : Convex ℝ O) {a b a' b' : ↥(slab O S)} {p : Path a b} {q : Path a' b'}
    (h : ∀ s, (p s).1.2.2 = (q s).1.2.2 ∧ (p s).1.2.2 ≠ 0 ∨ 0 < (p s).1.2.2 * (q s).1.2.2 ∨
      Disjoint (segment ℝ ((p s).1.1, (p s).1.2.1) ((q s).1.1, (q s).1.2.1)) S) :
    IsNear p q :=
  fun s => segment_subset_slab hO (p s).2.1 (q s).2.1 (p s).2.2.1 (q s).2.2.1 (h s)

theorem isNear_level (hO : Convex ℝ O) {m y m' y' : ℝ × ℝ} (hm : m ∈ O) (hy : y ∈ O)
    (hm' : m' ∈ O) (hy' : y' ∈ O) {z : ℝ} (hz : z = 1 ∨ z = -1) :
    IsNear (straight (segment_level_subset_slab (S := S) hO hm hy hz))
      (straight (segment_level_subset_slab hO hm' hy' hz)) :=
  isNear_slab hO fun s => .inl (by rcases hz with rfl | rfl <;> simp [AffineMap.lineMap_apply])

theorem straight_trans_homotopic (hO : Convex ℝ O) {a b c : ℝ × ℝ} (ha : a ∈ O) (hb : b ∈ O)
    (hc : c ∈ O) {z : ℝ} (hz : z = 1 ∨ z = -1) :
    ((straight (segment_level_subset_slab (S := S) hO ha hb hz)).trans
      (straight (segment_level_subset_slab hO hb hc hz))).Homotopic
      (straight (segment_level_subset_slab hO ha hc hz)) := by
  refine (isNear_slab hO fun s => .inl ?_).homotopic
  have h0 : z ≠ 0 := by rcases hz with rfl | rfl <;> norm_num
  rw [Path.trans_apply]
  split_ifs <;> simp [AffineMap.lineMap_apply, h0]

/-- A path from the top to the bottom of the slab that passes the middle plane at `y`. -/
def passPath (hO : Convex ℝ O) {m y : ℝ × ℝ} (hm : m ∈ O) (hy : y ∈ O) (hS : y ∉ S) :
    Path (⟨(m.1, m.2, 1), level_mem_slab hm (.inl rfl)⟩ : ↥(slab O S))
      ⟨(m.1, m.2, -1), level_mem_slab hm (.inr rfl)⟩ :=
  (straight (segment_level_subset_slab hO hm hy (.inl rfl))).trans
    ((straight (segment_vertical_subset_slab hO hy hS)).trans
      (straight (segment_level_subset_slab hO hy hm (.inr rfl))))

/-- At every time the path is over the same part of the segment from `m` to `y`. -/
theorem exists_passPath_apply (s : I) : ∃ u ∈ Icc (0 : ℝ) 1, ∃ z ∈ Icc (-1 : ℝ) 1,
    ∀ {O S : Set (ℝ × ℝ)} (hO : Convex ℝ O) {m y : ℝ × ℝ} (hm : m ∈ O) (hy : y ∈ O) (hS : y ∉ S),
      (passPath hO hm hy hS s : ℝ × ℝ × ℝ) =
        (AffineMap.lineMap m.1 y.1 u, AffineMap.lineMap m.2 y.2 u, z) := by
  by_cases h : (s : ℝ) ≤ 1 / 2
  · refine ⟨2 * s, ⟨by linarith [s.2.1], by linarith⟩, 1, by norm_num,
      fun hO m y hm hy hS => ?_⟩
    rw [passPath, Path.trans_apply, dif_pos h]
    simp [AffineMap.lineMap_apply]
  by_cases h' : 2 * (s : ℝ) - 1 ≤ 1 / 2
  · refine ⟨1, by norm_num, 1 - 2 * (2 * (2 * s - 1)), ?_, fun hO m y hm hy hS => ?_⟩
    · constructor <;> linarith
    · rw [passPath, Path.trans_apply, dif_neg h, Path.trans_apply, dif_pos h']
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [AffineMap.lineMap_apply]
      ring
  · refine ⟨1 - (2 * (2 * s - 1) - 1), ?_, -1, by norm_num, fun hO m y hm hy hS => ?_⟩
    · have := s.2.2
      constructor <;> linarith
    · rw [passPath, Path.trans_apply, dif_neg h, Path.trans_apply, dif_neg h']
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [AffineMap.lineMap_apply] <;> ring

theorem passPath_homotopic (hO : Convex ℝ O) {m y y' : ℝ × ℝ} (hm : m ∈ O) (hy : y ∈ O)
    (hy' : y' ∈ O) (h : Disjoint (segment ℝ y y') S) :
    (passPath hO hm hy (h.notMem_of_mem_left (left_mem_segment ℝ _ _))).Homotopic
      (passPath hO hm hy' (h.notMem_of_mem_left (right_mem_segment ℝ _ _))) := by
  refine ((isNear_level hO hm hy hm hy' (.inl rfl)).trans
    ((isNear_slab hO fun s => .inr (.inr ?_)).trans
      (isNear_level hO hy hm hy' hm (.inr rfl)))).homotopic
  simpa [AffineMap.lineMap_apply] using h

/-- Two paths that pass the middle plane differ by a loop that does not depend on their ends. -/
theorem conj_passPath (hO : Convex ℝ O) {m m' y y' : ℝ × ℝ} (hm : m ∈ O) (hm' : m' ∈ O)
    (hy : y ∈ O) (hS : y ∉ S) (hy' : y' ∈ O) (hS' : y' ∉ S) :
    ((Path.Homotopic.Quotient.mk (straight (segment_level_subset_slab hO hm hm' (.inl rfl)))).trans
      ((Path.Homotopic.Quotient.mk (passPath hO hm' hy hS)).trans
        (Path.Homotopic.Quotient.mk (passPath hO hm' hy' hS')).symm)).trans
        (Path.Homotopic.Quotient.mk
          (straight (segment_level_subset_slab hO hm hm' (.inl rfl)))).symm =
      (Path.Homotopic.Quotient.mk (passPath hO hm hy hS)).trans
        (Path.Homotopic.Quotient.mk (passPath hO hm hy' hS')).symm := by
  have h : ∀ {y : ℝ × ℝ} (hy : y ∈ O) (hS : y ∉ S), Path.Homotopic.Quotient.mk
      (passPath hO hm hy hS) =
      (Path.Homotopic.Quotient.mk (straight (segment_level_subset_slab hO hm hm' (.inl rfl)))).trans
        ((Path.Homotopic.Quotient.mk (passPath hO hm' hy hS)).trans
          (.mk (straight (segment_level_subset_slab hO hm' hm (.inr rfl))))) := fun hy hS => by
    simp only [passPath, Path.Homotopic.Quotient.mk_trans]
    rw [← Path.Homotopic.Quotient.eq.2 (straight_trans_homotopic hO hm hm' hy (.inl rfl)),
      ← Path.Homotopic.Quotient.eq.2 (straight_trans_homotopic hO hy hm' hm (.inr rfl))]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rw [h hy hS, h hy' hS']
  simp only [Path.Homotopic.Quotient.symm_trans_rev, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (.mk (straight _)) (Path.Homotopic.Quotient.mk
    (straight (segment_level_subset_slab hO hm' hm (.inr rfl)))).symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- Half an ellipse around the point over `y` at height `0`, from the top of the slab to its bottom
on the side of `-a`. -/
def halfEllipse (hO : Convex ℝ O) {y : ℝ × ℝ} (hy : y ∈ O) {a : ℝ} (ha : (y.1 - a, y.2) ∈ O)
    (hS : (y.1 - a, y.2) ∉ S) :
    Path (⟨(y.1, y.2, 1), level_mem_slab hy (.inl rfl)⟩ : ↥(slab O S))
      ⟨(y.1, y.2, -1), level_mem_slab hy (.inr rfl)⟩ where
  toFun s := ⟨(y.1 - a * Real.sin (Real.pi * s), y.2, Real.cos (Real.pi * s)), by
    have h₀ : 0 ≤ Real.sin (Real.pi * s) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by have := s.2.1; positivity)
        (mul_le_of_le_one_right Real.pi_pos.le s.2.2)
    refine ⟨?_, ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, fun h => ?_⟩
    · convert hO hy ha (sub_nonneg.2 (Real.sin_le_one (Real.pi * s))) h₀ (by ring) using 1
      refine Prod.ext ?_ ?_ <;> simp <;> ring
    · have h : Real.cos (Real.pi * s) = 0 := h
      have h₁ : Real.sin (Real.pi * s) = 1 := by
        have := Real.sin_sq_add_cos_sq (Real.pi * s)
        rw [h] at this
        nlinarith
      simpa [h₁] using hS⟩
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem halfEllipse_homotopic (hO : Convex ℝ O) {m y : ℝ × ℝ} (hm : m ∈ O) (hy : y ∈ O) {a : ℝ}
    (ha : (y.1 - a, y.2) ∈ O) (hS : (y.1 - a, y.2) ∉ S) :
    ((straight (segment_level_subset_slab hO hm hy (.inl rfl))).trans
      ((halfEllipse hO hy ha hS).trans
        (straight (segment_level_subset_slab hO hy hm (.inr rfl))))).Homotopic
      (passPath hO hm ha hS) := by
  refine ((isNear_level hO hm hy hm ha (.inl rfl)).trans
    ((isNear_slab hO fun s => .inr ?_).trans
      (isNear_level hO hy hm ha hm (.inr rfl)))).homotopic
  have h1 : (halfEllipse hO hy ha hS s).1 =
    (y.1 - a * Real.sin (Real.pi * s), y.2, Real.cos (Real.pi * s)) := rfl
  have h2 : (straight (segment_vertical_subset_slab hO ha hS) s : ℝ × ℝ × ℝ) =
      (y.1 - a, y.2, 1 - 2 * (s : ℝ)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [AffineMap.lineMap_apply]
    ring
  rw [h1, h2]
  have hs0 := s.2.1
  have hs1 := s.2.2
  rcases lt_trichotomy (s : ℝ) (1 / 2) with h | h | h
  · refine .inl (mul_pos (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) (by linarith)) <;>
      nlinarith [Real.pi_pos]
  · refine .inr ?_
    rw [h, mul_one_div, Real.sin_pi_div_two]
    simpa using hS
  · refine .inl (mul_pos_of_neg_of_neg (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_)
      (by linarith)) <;> nlinarith [Real.pi_pos]

/-- An ellipse around the point over `y` at height `0`, which starts at the top of the slab and
passes the middle plane first at the side of `-a` and then at that of `a`. -/
def ellipse (hO : Convex ℝ O) {y : ℝ × ℝ} (hy : y ∈ O) {a : ℝ} (ha : (y.1 - a, y.2) ∈ O)
    (hS : (y.1 - a, y.2) ∉ S) (ha' : (y.1 - -a, y.2) ∈ O) (hS' : (y.1 - -a, y.2) ∉ S) :
    Path (⟨(y.1, y.2, 1), level_mem_slab hy (.inl rfl)⟩ : ↥(slab O S))
      ⟨(y.1, y.2, 1), level_mem_slab hy (.inl rfl)⟩ :=
  (halfEllipse hO hy ha hS).trans (halfEllipse hO hy ha' hS').symm

theorem ellipse_apply (hO : Convex ℝ O) {y : ℝ × ℝ} (hy : y ∈ O) {a : ℝ} (ha : (y.1 - a, y.2) ∈ O)
    (hS : (y.1 - a, y.2) ∉ S) (ha' : (y.1 - -a, y.2) ∈ O) (hS' : (y.1 - -a, y.2) ∉ S) (s : I) :
    (ellipse hO hy ha hS ha' hS' s : ℝ × ℝ × ℝ) =
      (y.1 - a * Real.sin (2 * Real.pi * s), y.2, Real.cos (2 * Real.pi * s)) := by
  rw [ellipse, Path.trans_apply]
  split_ifs with h
  · change (y.1 - a * Real.sin (Real.pi * (2 * s)), y.2, Real.cos (Real.pi * (2 * s))) = _
    rw [← mul_assoc, mul_comm Real.pi]
  · change (y.1 - -a * Real.sin (Real.pi * (1 - (2 * s - 1))), y.2,
      Real.cos (Real.pi * (1 - (2 * s - 1)))) = _
    rw [show Real.pi * (1 - (2 * (s : ℝ) - 1)) = 2 * Real.pi - 2 * Real.pi * s by ring,
      Real.sin_two_pi_sub, Real.cos_two_pi_sub]
    simp

/-- An ellipse passes the middle plane at two places. -/
theorem conj_ellipse (hO : Convex ℝ O) {m y : ℝ × ℝ} (hm : m ∈ O) (hy : y ∈ O) {a : ℝ}
    (ha : (y.1 - a, y.2) ∈ O) (hS : (y.1 - a, y.2) ∉ S) (ha' : (y.1 - -a, y.2) ∈ O)
    (hS' : (y.1 - -a, y.2) ∉ S) :
    ((Path.Homotopic.Quotient.mk (straight (segment_level_subset_slab hO hm hy (.inl rfl)))).trans
      (.mk (ellipse hO hy ha hS ha' hS'))).trans
        (Path.Homotopic.Quotient.mk
          (straight (segment_level_subset_slab hO hm hy (.inl rfl)))).symm =
      (Path.Homotopic.Quotient.mk (passPath hO hm ha hS)).trans
        (Path.Homotopic.Quotient.mk (passPath hO hm ha' hS')).symm := by
  rw [← Path.Homotopic.Quotient.eq.2 (halfEllipse_homotopic hO hm hy ha hS),
    ← Path.Homotopic.Quotient.eq.2 (halfEllipse_homotopic hO hm hy ha' hS')]
  simp only [ellipse, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.symm_trans_rev, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (.mk (straight _)) (Path.Homotopic.Quotient.mk
    (straight _)).symm, Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

end FurtherTheory.GraphHQFT
