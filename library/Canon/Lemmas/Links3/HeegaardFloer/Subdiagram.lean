import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.ExtraCurve
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.Multi.CrossingTransfer
import Canon.Published2.MultiDiagram.Families

/-!
# Multi-periodic domains of sub-diagrams

A multi-periodic domain of some of the families of a multi-diagram is one of the whole diagram,
since its boundary has no part on the other families. So sub-diagrams of an admissible
multi-diagram are admissible.

## Main results

* `Published3.isMultiPeriodicDomain_of_subdiagram`
* `Published3.isAdmissible_subdiagram`
-/

namespace Published3

open FloerAnalysis FloerTheory.BorderedUniqueness.Cap Manifold3 Set
open Published2.MultiDiagram (subdiagram)

variable {n m : ℕ} {D : MultiDiagram n} {hm : 2 ≤ m} {f : Fin m ↪ Fin n}

/-- The set of the points of one family is closed. -/
private theorem isClosed_family (j : Fin n) : IsClosed (⋃ c, range (D.curve j c)) :=
  isClosed_iUnion_of_finite fun c =>
    (isCompact_range (D.curve_isSmoothEmbedding j c).isEmbedding.continuous).isClosed

/-- A multi-periodic domain of a sub-diagram is a multi-periodic domain of the diagram. -/
theorem isMultiPeriodicDomain_of_subdiagram {φ : D.Surface → ℤ}
    (h : (subdiagram D f hm).IsMultiPeriodicDomain φ) : D.IsMultiPeriodicDomain φ := by
  intro i
  set A : Fin n → Set D.Surface := fun j => ⋃ c, range (D.curve j c) with hA
  have hB : IsClosed (⋃ j ∈ {j | j ∈ range f ∧ j ≠ i}, A j) :=
    (Set.toFinite _).isClosed_biUnion fun j _ => isClosed_family j
  have hE : IsClosed (⋃ j ∈ {j | j ∉ range f ∧ j ≠ i}, A j) :=
    (Set.toFinite _).isClosed_biUnion fun j _ => isClosed_family j
  have h1 : IsPeriodicDomain univ (A i) (⋃ j ∈ {j | j ∈ range f ∧ j ≠ i}, A j) (range D.w) φ := by
    by_cases hi : i ∈ range f
    · obtain ⟨a, rfl⟩ := hi
      have hs : (⋃ j ∈ {j | j ∈ range f ∧ j ≠ f a}, A j) = ⋃ b ∈ {b | b ≠ a}, A (f b) := by
        ext x
        simp
      rw [hs]
      exact h a
    · have h0 := h ⟨0, by omega⟩
      have hs : (⋃ j ∈ {j | j ∈ range f ∧ j ≠ i}, A j) =
          A (f ⟨0, by omega⟩) ∪ ⋃ b ∈ {b | b ≠ ⟨0, by omega⟩}, A (f b) := by
        refine Eq.trans (b := ⋃ b, A (f b)) ?_ (iSup_split_single (A ∘ f) _)
        ext x
        simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
        constructor
        · rintro ⟨j, ⟨⟨b, rfl⟩, -⟩, hx⟩
          exact ⟨b, hx⟩
        · rintro ⟨b, hx⟩
          exact ⟨f b, ⟨⟨b, rfl⟩, fun e => hi ⟨b, e⟩⟩, hx⟩
      have h2 : IsPeriodicDomain univ ∅ (⋃ j ∈ {j | j ∈ range f ∧ j ≠ i}, A j) (range D.w) φ := by
        refine ⟨?_, h0.2.1, fun p hp => absurd hp.1 (notMem_empty p)⟩
        rw [empty_union, hs]
        exact h0.1
      simpa using isPeriodicDomain_union h2 isClosed_empty (isClosed_family i) (disjoint_empty _)
  have h3 := isPeriodicDomain_union (isPeriodicDomain_swap h1) hB hE
    (disjoint_left.2 fun p hp hpB => by
      obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 hp.1
      obtain ⟨l, hl, hpl⟩ := mem_iUnion₂.1 hpB
      obtain ⟨a, ha⟩ := mem_iUnion.1 hpj
      obtain ⟨b, hb⟩ := mem_iUnion.1 hpl
      obtain ⟨c, hc⟩ := mem_iUnion.1 hp.2
      exact (D.no_triple_point j l i (fun e => hj.1 (e ▸ hl.1)) hl.2 hj.2 a b c).subset
        ⟨⟨ha, hb⟩, hc⟩)
  have hs : (⋃ j ∈ {j | j ∈ range f ∧ j ≠ i}, A j) ∪ (⋃ j ∈ {j | j ∉ range f ∧ j ≠ i}, A j) =
      ⋃ j ∈ {j | j ≠ i}, A j := by
    ext x
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro (⟨j, hj, hx⟩ | ⟨j, hj, hx⟩) <;> exact ⟨j, hj.2, hx⟩
    · rintro ⟨j, hj, hx⟩
      by_cases hf : j ∈ range f
      exacts [Or.inl ⟨j, ⟨hf, hj⟩, hx⟩, Or.inr ⟨j, ⟨hf, hj⟩, hx⟩]
  exact hs ▸ isPeriodicDomain_swap h3

/-- A sub-diagram of an admissible multi-diagram is admissible. -/
theorem isAdmissible_subdiagram (h : D.IsAdmissible) : (subdiagram D f hm).IsAdmissible := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  rintro φ hφ ⟨p, hp, hne⟩
  have hsub : (⋃ a, ⋃ c, range (D.curve (f a) c)) ⊆ ⋃ i, ⋃ c, range (D.curve i c) :=
    iUnion_subset fun a => subset_iUnion (fun i => ⋃ c, range (D.curve i c)) (f a)
  have hcl : IsClosed (⋃ a, ⋃ c, range (D.curve (f a) c)) :=
    isClosed_iUnion_of_finite fun a => isClosed_family (f a)
  obtain ⟨q, hq, hqc⟩ := D.dense_compl_curves.inter_open_nonempty _
    hcl.isOpen_compl.connectedComponentIn ⟨p, mem_connectedComponentIn hp⟩
  have hs : (univ : Set D.Surface) \ ((⋃ c, range (D.curve (f ⟨0, by omega⟩) c)) ∪
      ⋃ b ∈ {b | b ≠ ⟨0, by omega⟩}, ⋃ c, range (D.curve (f b) c)) =
      (⋃ a, ⋃ c, range (D.curve (f a) c))ᶜ := by
    rw [← compl_eq_univ_sdiff]
    exact congrArg _ (iSup_split_single (fun a => ⋃ c, range (D.curve (f a) c)) _).symm
  have hqp : φ q = φ p := (hφ ⟨0, by omega⟩).1 p (hs.superset hp) q (hs.symm ▸ hq)
  obtain ⟨⟨x, hx, hx0⟩, y, hy, hy0⟩ :=
    h φ (isMultiPeriodicDomain_of_subdiagram hφ) ⟨q, hqc, hqp ▸ hne⟩
  exact ⟨⟨x, fun hx' => hx (hsub hx'), hx0⟩, y, fun hy' => hy (hsub hy'), hy0⟩

end Published3
