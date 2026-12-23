/-
The class of a union of curve diagrams that cross one another.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Resolve
import Canon.Lemmas.MarkedSurface.SkeinBasic

/-!
# Families of diagrams that cross one another

* `FurtherNotions.isCurveDiagram_biUnion_and_mk`: a finite union of curve diagrams without marked
  points, of which any two cross at their common points and no three have a common point, is a curve
  diagram, and its class in the skein algebra is the product of their classes.
-/

open Set Topology MarkedSurface

namespace FurtherNotions

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- A set that agrees near `p` with a set that has a given form in a chart at `p` has that form in
a chart at `p`. -/
private theorem exists_chart_of_inter_eq {K L W : Set S} {A : Set ℂ} {p : S}
    (h : ∃ e : OpenPartialHomeomorph S ℂ, p ∈ e.source ∧ e p = 0 ∧
      e '' (K ∩ e.source) = A ∩ e.target)
    (hW : IsOpen W) (hp : p ∈ W) (hKL : K ∩ W = L ∩ W) :
    ∃ e : OpenPartialHomeomorph S ℂ, p ∈ e.source ∧ e p = 0 ∧
      e '' (L ∩ e.source) = A ∩ e.target := by
  obtain ⟨e, hpe, hp0, he⟩ := h
  rw [image_inter_source_eq_iff] at he
  refine ⟨e.restrOpen W hW, ⟨hpe, hp⟩, hp0, (image_inter_source_eq_iff _).2 fun x hx => ?_⟩
  have hx' : x ∈ e.source ∧ x ∈ W := hx
  have h1 : x ∈ K ∩ W ↔ x ∈ L ∩ W := by rw [hKL]
  exact ⟨fun hxL => (he x hx'.1).1 (h1.2 ⟨hxL, hx'.2⟩).1,
    fun hxA => (h1.1 ⟨(he x hx'.1).2 hxA, hx'.2⟩).1⟩

/-- The union of two curve diagrams without marked points that cross at their common points is a
curve diagram, and its class is the product of their classes. -/
theorem isCurveDiagram_union_and_mk [T2Space S] {K L : Set S} (hK : IsCurveDiagram M K)
    (hL : IsCurveDiagram M L) (hKM : Disjoint K M) (hLM : Disjoint L M)
    (h : ∀ p ∈ K ∩ L, CrossesAt K L p) :
    IsCurveDiagram M (K ∪ L) ∧
      SkeinAlgebra.mk M (K ∪ L) = SkeinAlgebra.mk M K * SkeinAlgebra.mk M L := by
  have hM : ∀ p ∈ K ∪ L, p ∉ M := fun p hp hpM =>
    hp.elim (fun hp => disjoint_left.1 hKM hp hpM) fun hp => disjoint_left.1 hLM hp hpM
  have hu : IsCurveDiagram M (K ∪ L) := by
    refine ⟨hK.isCompact.union hL.isCompact, fun p hp hpM => ?_,
      fun p hp hpM => absurd hpM (hM p hp), by
        rw [(disjoint_left.2 hM : Disjoint (K ∪ L) M).inter_eq]
        exact finite_empty⟩
    by_cases hpL : p ∈ L
    · by_cases hpK : p ∈ K
      · obtain ⟨e, hpe, hp0, hKe, hLe⟩ := h p ⟨hpK, hpL⟩
        rw [image_inter_source_eq_iff] at hKe hLe
        exact Or.inr ⟨e, hpe, hp0, (image_inter_source_eq_iff e).2 fun x hx =>
          (or_congr (hKe x hx) (hLe x hx)).trans or_comm⟩
      · have h1 : L ∩ Kᶜ = (K ∪ L) ∩ Kᶜ := by
          ext x
          exact ⟨fun hx => ⟨Or.inr hx.1, hx.2⟩, fun hx => ⟨hx.1.resolve_left hx.2, hx.2⟩⟩
        exact (hL.unmarked p hpL hpM).imp
          (fun h2 => exists_chart_of_inter_eq h2 hK.isCompact.isClosed.isOpen_compl hpK h1)
          fun h2 => exists_chart_of_inter_eq h2 hK.isCompact.isClosed.isOpen_compl hpK h1
    · have h1 : K ∩ Lᶜ = (K ∪ L) ∩ Lᶜ := by
        ext x
        exact ⟨fun hx => ⟨Or.inl hx.1, hx.2⟩, fun hx => ⟨hx.1.resolve_right hx.2, hx.2⟩⟩
      exact (hK.unmarked p (hp.resolve_right hpL) hpM).imp
        (fun h2 => exists_chart_of_inter_eq h2 hL.isCompact.isClosed.isOpen_compl hpL h1)
        fun h2 => exists_chart_of_inter_eq h2 hL.isCompact.isClosed.isOpen_compl hpL h1
  exact ⟨hu, SkeinAlgebra.mk_union_of_transverse hK hL hu ⟨fun p hp _ => h p hp, fun p hp hpM =>
    absurd hpM (hM p (Or.inl hp.1))⟩⟩

/-- **The class of a family of crossing diagrams.**  Let finitely many curve diagrams without marked
points be given, of which any two cross at their common points and no three have a common point.
Their union is a curve diagram, and its class is the product of their classes. -/
theorem isCurveDiagram_biUnion_and_mk [T2Space S] {ι : Type*} (s : Finset ι) {K : ι → Set S}
    (hK : ∀ i ∈ s, IsCurveDiagram M (K i)) (hM : ∀ i ∈ s, Disjoint (K i) M)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ p ∈ K i ∩ K j, CrossesAt (K i) (K j) p)
    (h3 : ∀ i ∈ s, ∀ j ∈ s, ∀ l ∈ s, i ≠ j → i ≠ l → j ≠ l → ∀ p ∈ K i ∩ K j, p ∉ K l) :
    IsCurveDiagram M (⋃ i ∈ s, K i) ∧
      SkeinAlgebra.mk M (⋃ i ∈ s, K i) = ∏ i ∈ s, SkeinAlgebra.mk M (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨isCurveDiagram_empty M, SkeinAlgebra.mk_empty M⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => hK i (Finset.mem_insert_of_mem hi))
      (fun i hi => hM i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj => h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      fun i hi j hj l hl => h3 i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) l
        (Finset.mem_insert_of_mem hl)
    have haM := Finset.mem_insert_self a s
    rw [Finset.set_biUnion_insert, Finset.prod_insert ha, ← h2]
    refine isCurveDiagram_union_and_mk (hK a haM) h1 (hM a haM)
      (disjoint_iUnion₂_left.2 fun i hi => hM i (Finset.mem_insert_of_mem hi)) fun p hp => ?_
    -- near a common point the union is one of the diagrams
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 hp.2
    have hai : a ≠ i := fun e => ha (e ▸ hi)
    have hU : IsClosed (⋃ j ∈ s.erase i, K j) :=
      isClosed_biUnion_finset fun j hj => (hK j (Finset.mem_insert_of_mem
        (Finset.mem_of_mem_erase hj))).isCompact.isClosed
    refine (h a haM i (Finset.mem_insert_of_mem hi) hai p ⟨hp.1, hpi⟩).of_inter_eq hU.isOpen_compl
      (fun h4 => ?_) rfl ?_
    · obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 h4
      have hjs := Finset.mem_of_mem_erase hj
      exact h3 a haM i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hjs) hai
        (fun e => ha (e ▸ hjs)) (Finset.ne_of_mem_erase hj).symm p ⟨hp.1, hpi⟩ hpj
    · ext x
      refine ⟨fun hx => ⟨mem_iUnion₂.2 ⟨i, hi, hx.1⟩, hx.2⟩, fun hx => ⟨?_, hx.2⟩⟩
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx.1
      by_cases hji : j = i
      · exact hji ▸ hxj
      · exact absurd (mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨hji, hj⟩, hxj⟩) hx.2

end FurtherNotions
