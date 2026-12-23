import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Separable invariant subspaces

## Main results

* `FurtherNotions.exists_separable_submodule`: a separable set of vectors lies in a closed separable
  subspace that a separable set of operators preserves.
* `FurtherNotions.isSeparable_range_of_separableSpace`,
  `FurtherNotions.isSeparable_range_of_isCompactOperator`: the values of a continuous family of
  operators over a compact space are separable if the operators are compact or act on a separable
  space.
-/

open TopologicalSpace

namespace FurtherNotions

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]

/-- A separable set of vectors lies in a closed separable subspace that a separable set of operators
preserves. -/
theorem exists_separable_submodule {A : Set (V →L[ℝ] V)} (hA : IsSeparable A) {C : Set V}
    (hC : IsSeparable C) : ∃ E : Submodule ℂ V, IsClosed (E : Set V) ∧ IsSeparable (E : Set V) ∧
      C ⊆ E ∧ ∀ a ∈ A, ∀ v ∈ E, a v ∈ E := by
  obtain ⟨D, hD, hAD⟩ := hA
  obtain ⟨C', hC', hCC'⟩ := hC
  let D' : Set (V →L[ℝ] V) :=
    insert ((Complex.I • ContinuousLinearMap.id ℂ V).restrictScalars ℝ) D
  have : Countable D' := (hD.insert _).to_subtype
  have : Countable C' := hC'.to_subtype
  let g : List D' × C' → V := fun p => (p.1.map Subtype.val).prod p.2
  let E := (Submodule.span ℝ (Set.range g)).topologicalClosure
  have h₁ (a : D') (v : V) (hv : v ∈ E) : a.1 v ∈ E := by
    have h : Submodule.span ℝ (Set.range g) ≤
        (Submodule.span ℝ (Set.range g)).comap a.1.toLinearMap :=
      Submodule.span_le.2 (by
        rintro _ ⟨⟨l, c⟩, rfl⟩
        exact Submodule.subset_span ⟨(a :: l, c), by simp [g]⟩)
    exact map_mem_closure a.1.continuous hv h
  have h₂ (v : V) (hv : v ∈ E) : Complex.I • v ∈ E := h₁ ⟨_, Set.mem_insert _ _⟩ v hv
  refine ⟨{ E with
    smul_mem' := fun c v hv => ?_ }, Submodule.isClosed_topologicalClosure _,
    ((Set.countable_range g).isSeparable.span (R := ℝ)).closure, ?_, fun a ha v hv => ?_⟩
  · have e : c • v = c.re • v + c.im • Complex.I • v := by
      conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    show c • v ∈ E
    rw [e]
    exact E.add_mem (E.smul_mem _ hv) (E.smul_mem _ (h₂ v hv))
  · exact hCC'.trans (closure_mono fun c hc => Submodule.subset_span ⟨([], ⟨c, hc⟩), by simp [g]⟩)
  · have hE : IsClosed {a : V →L[ℝ] V | a v ∈ E} :=
      (Submodule.isClosed_topologicalClosure _).preimage
        (ContinuousLinearMap.apply ℝ V v).continuous
    exact hE.closure_subset_iff.2 (fun a ha => h₁ ⟨a, Set.mem_insert_of_mem _ ha⟩ v hv) (hAD ha)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {k : X → V →L[ℂ] W}

/-- The values of a continuous family of operators on a separable space over a compact one are
separable. -/
lemma isSeparable_range_of_separableSpace [SeparableSpace V] (hk : Continuous k) :
    IsSeparable (Set.range fun p : X × V => k p.1 p.2) := by
  have h (n : ℕ) : IsSeparable (Set.range fun x => k x (denseSeq V n)) :=
    (isCompact_range (hk.clm_apply continuous_const)).isSeparable
  refine (isSeparable_iUnion.2 h).closure.mono ?_
  rintro _ ⟨p, rfl⟩
  refine map_mem_closure (k p.1).continuous (denseRange_denseSeq V p.2) ?_
  rintro _ ⟨n, rfl⟩
  exact Set.mem_iUnion.2 ⟨n, p.1, rfl⟩

/-- The values of a continuous family of compact operators over a compact space are separable. -/
lemma isSeparable_range_of_isCompactOperator (hk : Continuous k)
    (hk₁ : ∀ x, IsCompactOperator (k x)) : IsSeparable (Set.range fun p : X × V => k p.1 p.2) := by
  obtain ⟨D, hD, hD', h⟩ := (isCompact_range hk).isSeparable.exists_countable_dense_subset
  have := hD'.to_subtype
  have h₁ (a : D) (n : ℕ) : IsSeparable (a.1 '' Metric.closedBall 0 n) := by
    obtain ⟨x, hx⟩ := hD a.2
    rw [← hx]
    exact ((hk₁ x).isCompact_closure_image_closedBall n).isSeparable.mono subset_closure
  refine (isSeparable_iUnion.2 fun a => isSeparable_iUnion.2 (h₁ a)).closure.mono ?_
  rintro _ ⟨⟨x, v⟩, rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ‖v‖
  exact map_mem_closure (f := fun a : V →L[ℂ] W => a v)
    (ContinuousLinearMap.apply ℂ W v).continuous (h ⟨x, rfl⟩) fun a ha =>
      Set.mem_iUnion.2 ⟨⟨a, ha⟩, Set.mem_iUnion.2 ⟨n, v, by simpa using hn, rfl⟩⟩

end FurtherNotions
