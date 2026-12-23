/-
The complement of a full subcomplex retracts onto the full subcomplex on the other vertices.
-/
import Canon.Published2.InducedSubcomplex
import Canon.Triangulation.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Homotopy.Equiv

/-!
# The complement of a full subcomplex

Let the vertices of a finite simplicial complex `K` be divided into two sets `A` and `B`.  A point
of the polyhedron of `K` off the full subcomplex on `A` has a positive weight at a vertex in `B`.
When its weights at the vertices in `A` shrink to zero, it moves into the full subcomplex on `B`.
So this subcomplex has the homotopy type of the complement.
-/

open AbstractSimplicialComplex

namespace Published2.Links.FullSubcomplex

variable {W : Type*} [Fintype W] {K : PreAbstractSimplicialComplex W} {A : Set W}

/-- The polyhedron of a finite simplicial complex. -/
def polyhedron (K : PreAbstractSimplicialComplex W) : Set (W → ℝ) :=
  ⋃ s ∈ K.faces, closedFace s

theorem mem_polyhedron {x : W → ℝ} : x ∈ polyhedron K ↔
    x ∈ stdSimplex ℝ W ∧ ∃ s ∈ K.faces, ∀ i, i ∉ s → x i = 0 := by
  simp only [polyhedron, Set.mem_iUnion₂]
  exact ⟨fun ⟨s, hs, hx, h⟩ => ⟨hx, s, hs, h⟩, fun ⟨hx, s, hs, h⟩ => ⟨s, hs, hx, h⟩⟩

theorem mem_polyhedron_inducedSubcomplex {x : W → ℝ} :
    x ∈ polyhedron (inducedSubcomplex K A) ↔ x ∈ polyhedron K ∧ ∀ i, i ∉ A → x i = 0 := by
  classical
  rw [mem_polyhedron, mem_polyhedron]
  constructor
  · rintro ⟨hx, s, hs, h⟩
    exact ⟨⟨hx, s, hs.1, h⟩, fun i hi => h i fun hi' => hi (hs.2 hi')⟩
  · rintro ⟨⟨hx, s, hs, h⟩, h'⟩
    refine ⟨hx, s.filter (· ∈ A), ⟨(K.isRelLowerSet_faces hs).2 (Finset.filter_subset _ _) ?_,
      fun i hi => (Finset.mem_filter.mp hi).2⟩, fun i hi => ?_⟩
    · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx.2 ▸ one_ne_zero)
      exact ⟨i, Finset.mem_filter.mpr ⟨by_contra fun h1 => hi (h i h1),
        by_contra fun h1 => hi (h' i h1)⟩⟩
    · by_cases hiA : i ∈ A
      · exact h i fun his => hi (Finset.mem_filter.mpr ⟨his, hiA⟩)
      · exact h' i hiA

/-- The weights at the vertices in `A` shrink, the sum of all weights remains one. -/
noncomputable def push (A : Set W) (t : ℝ) (x : W → ℝ) (i : W) : ℝ :=
  (x i - t * A.indicator x i) / (1 - t * ∑ j, A.indicator x j)

theorem push_zero (x : W → ℝ) : push A 0 x = x := by
  funext i
  simp [push]

theorem push_of_forall_mem {x : W → ℝ} (h : ∀ i ∈ A, x i = 0) (t : ℝ) : push A t x = x := by
  have h0 : A.indicator x = 0 := funext fun i => by
    by_cases hi : i ∈ A <;> simp [hi, h]
  funext i
  simp [push, h0]

variable {x : W → ℝ} {t : ℝ}

theorem denominator_pos (hx : x ∈ polyhedron K \ polyhedron (inducedSubcomplex K A))
    (ht : t ∈ Set.Icc 0 1) : 0 < 1 - t * ∑ j, A.indicator x j := by
  obtain ⟨hx, h⟩ := hx
  have h0 := (mem_polyhedron.mp hx).1
  obtain ⟨i, hi, hxi⟩ : ∃ i, i ∉ A ∧ x i ≠ 0 := by
    by_contra! h'
    exact h (mem_polyhedron_inducedSubcomplex.mpr ⟨hx, h'⟩)
  have h1 : ∑ j, A.indicator x j < 1 := by
    rw [← h0.2]
    refine Finset.sum_lt_sum (fun j _ => Set.indicator_le_self' (fun k _ => h0.1 k) j)
      ⟨i, Finset.mem_univ i, ?_⟩
    rw [Set.indicator_of_notMem hi]
    exact (h0.1 i).lt_of_ne' hxi
  have h2 : 0 ≤ ∑ j, A.indicator x j :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun k _ => h0.1 k) j
  nlinarith [ht.1, ht.2]

theorem push_mem (hx : x ∈ polyhedron K \ polyhedron (inducedSubcomplex K A))
    (ht : t ∈ Set.Icc 0 1) : push A t x ∈ polyhedron K := by
  have hpos := denominator_pos hx ht
  obtain ⟨h0, s, hs, h⟩ := mem_polyhedron.mp hx.1
  refine mem_polyhedron.mpr ⟨⟨fun i => ?_, ?_⟩, s, hs, fun i hi => ?_⟩
  · refine div_nonneg (sub_nonneg.mpr ?_) hpos.le
    exact (mul_le_of_le_one_left (Set.indicator_nonneg (fun k _ => h0.1 k) i) ht.2).trans
      (Set.indicator_le_self' (fun k _ => h0.1 k) i)
  · simp only [push]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, h0.2, div_self hpos.ne']
  · have : A.indicator x i = 0 := by
      by_cases hiA : i ∈ A <;> simp [hiA, h i hi]
    simp [push, h i hi, this]

theorem push_notMem (hx : x ∈ polyhedron K \ polyhedron (inducedSubcomplex K A))
    (ht : t ∈ Set.Icc 0 1) : push A t x ∉ polyhedron (inducedSubcomplex K A) := by
  have hpos := denominator_pos hx ht
  intro h
  have h' := (mem_polyhedron_inducedSubcomplex.mp h).2
  refine hx.2 (mem_polyhedron_inducedSubcomplex.mpr ⟨hx.1, fun i hi => ?_⟩)
  have := h' i hi
  rw [push, Set.indicator_of_notMem hi, mul_zero, sub_zero, div_eq_zero_iff] at this
  exact this.resolve_right hpos.ne'

theorem push_one_mem (hx : x ∈ polyhedron K \ polyhedron (inducedSubcomplex K A)) :
    push A 1 x ∈ polyhedron (inducedSubcomplex K Aᶜ) := by
  refine mem_polyhedron_inducedSubcomplex.mpr ⟨push_mem hx (by simp), fun i hi => ?_⟩
  rw [push, Set.indicator_of_mem (Set.notMem_compl_iff.mp hi), one_mul, sub_self, zero_div]

theorem mem_diff (hx : x ∈ polyhedron (inducedSubcomplex K Aᶜ)) :
    x ∈ polyhedron K \ polyhedron (inducedSubcomplex K A) := by
  obtain ⟨hx, h⟩ := mem_polyhedron_inducedSubcomplex.mp hx
  refine ⟨hx, fun h' => ?_⟩
  have h0 := (mem_polyhedron.mp hx).1
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h0.2 ▸ one_ne_zero)
  by_cases hiA : i ∈ A
  · exact hi (h i (Set.notMem_compl_iff.mpr hiA))
  · exact hi ((mem_polyhedron_inducedSubcomplex.mp h').2 i hiA)

theorem continuous_push : Continuous fun p : unitInterval ×
    ↥(polyhedron K \ polyhedron (inducedSubcomplex K A)) => push A p.1 p.2.1 := by
  have hx (i : W) : Continuous fun p : unitInterval ×
      ↥(polyhedron K \ polyhedron (inducedSubcomplex K A)) => p.2.1 i :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous fun p : unitInterval ×
      ↥(polyhedron K \ polyhedron (inducedSubcomplex K A)) => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hi (i : W) : Continuous fun p : unitInterval ×
      ↥(polyhedron K \ polyhedron (inducedSubcomplex K A)) => A.indicator p.2.1 i := by
    by_cases h : i ∈ A
    · simpa only [Set.indicator_of_mem h] using hx i
    · simpa only [Set.indicator_of_notMem h] using continuous_const
  exact continuous_pi fun i => ((hx i).sub (ht.mul (hi i))).div
    (continuous_const.sub (ht.mul (continuous_finsetSum _ fun j _ => hi j)))
    fun p => (denominator_pos p.2.2 p.1.2).ne'

/-- **The full subcomplex on the vertices outside `A` has the homotopy type of the complement** of
the full subcomplex on `A`. -/
theorem nonempty_homotopyEquiv (K : PreAbstractSimplicialComplex W) (A : Set W) :
    Nonempty (ContinuousMap.HomotopyEquiv (polyhedron (inducedSubcomplex K Aᶜ))
      ↥(polyhedron K \ polyhedron (inducedSubcomplex K A))) := by
  let f : C(polyhedron (inducedSubcomplex K Aᶜ),
      ↥(polyhedron K \ polyhedron (inducedSubcomplex K A))) :=
    ⟨fun x => ⟨x.1, mem_diff x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let g : C(↥(polyhedron K \ polyhedron (inducedSubcomplex K A)),
      polyhedron (inducedSubcomplex K Aᶜ)) :=
    ⟨fun x => ⟨push A 1 x.1, push_one_mem x.2⟩, Continuous.subtype_mk
      (continuous_push.comp (continuous_const (y := (1 : unitInterval)).prodMk continuous_id)) _⟩
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · have : g.comp f = .id _ := by
      ext1 x
      exact Subtype.ext (push_of_forall_mem (fun i hi =>
        (mem_polyhedron_inducedSubcomplex.mp x.2).2 i (Set.notMem_compl_iff.mpr hi)) 1)
    rw [this]
  · refine ⟨⟨⟨fun p => ⟨push A (unitInterval.symm p.1) p.2.1,
      push_mem p.2.2 (unitInterval.symm p.1).2, push_notMem p.2.2 (unitInterval.symm p.1).2⟩, ?_⟩,
      fun x => ?_, fun x => ?_⟩⟩
    · exact (continuous_push.comp (.prodMk (unitInterval.continuous_symm.comp continuous_fst)
        continuous_snd)).subtype_mk _
    · exact Subtype.ext (by simp [f, g])
    · exact Subtype.ext (by simp [push_zero])

end Published2.Links.FullSubcomplex
