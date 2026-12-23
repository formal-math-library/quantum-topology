/-
Even sets and patterns of faces in a graph given by two-element sets.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineFaces
import Canon.Published2.CycleSpace.Basic

/-!
# The cycle space of a family of two-element sets

A finite family of two-element sets is a graph, with its members as edges.  For such a family the
even sets used for the links of special polyhedra are the even sets of this graph, and the patterns
of faces are the cycle double covers without empty members that generate its cycle space.

## Main results

* `Published2.Links.CycleSpace.isEvenSet_iff`: the two notions of an even set agree.
* `Published2.Links.CycleSpace.isFacePattern_iff`: the patterns of faces as cycle double covers.
-/

namespace Published2.Links.CycleSpace

open Published2.CycleSpace Canon.GluingSpines
open scoped Graph

variable {α ι : Type*} [DecidableEq α] {Γ z : Finset (Finset α)}

/-- The graph whose edges are the two-element members of a family of finite sets; the ends of an
edge are its elements. -/
def edgeGraph (Γ : Finset (Finset α)) : Graph α (Finset α) where
  vertexSet := Set.univ
  IsLink e x y := e ∈ Γ ∧ x ≠ y ∧ e = {x, y}
  isLink_symm e _ := ⟨fun x y ⟨h, hne, he⟩ => ⟨h, hne.symm, by rw [he, Finset.pair_comm]⟩⟩
  eq_or_eq_of_isLink_of_isLink e x y v w h h' := by
    have : x ∈ ({v, w} : Finset α) := h'.2.2 ▸ h.2.2 ▸ by simp
    simpa using this
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The edges of the graph are the members of the family, if these have two elements. -/
theorem edgeSet_edgeGraph (hΓ : ∀ e ∈ Γ, e.card = 2) : E(edgeGraph Γ) = Γ := by
  ext e
  constructor
  · rintro ⟨x, y, h, -⟩
    exact h
  · intro he
    obtain ⟨x, y, hxy, h⟩ := Finset.card_eq_two.1 (hΓ e he)
    exact ⟨x, y, he, hxy, h⟩

/-- The ends of an edge are its elements. -/
theorem isNonloopAt_edgeGraph_iff (hΓ : ∀ e ∈ Γ, e.card = 2) {e : Finset α} {x : α} :
    (edgeGraph Γ).IsNonloopAt e x ↔ e ∈ Γ ∧ x ∈ e := by
  constructor
  · rintro ⟨y, -, he, -, rfl⟩
    exact ⟨he, by simp⟩
  · rintro ⟨he, hx⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 (hΓ e he)
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨v, huv.symm, he, huv, rfl⟩
    · obtain rfl := Finset.mem_singleton.1 hx
      exact ⟨u, huv, he, huv.symm, Finset.pair_comm _ _⟩

/-- For a family of two-element sets, the sets of edges that meet every vertex an even number of
times are the even sets of the graph with these edges. -/
theorem isEvenSet_iff (hΓ : ∀ e ∈ Γ, e.card = 2) :
    IsEvenSet Γ z ↔ IsEven (edgeGraph Γ) z := by
  rw [IsEvenSet, IsEven, edgeSet_edgeGraph hΓ, Finset.coe_subset]
  refine and_congr_right fun hz => forall_congr' fun x => ?_
  have h1 : {e | e ∈ z ∧ (edgeGraph Γ).IsNonloopAt e x} = (z.filter (x ∈ ·) : Finset _) := by
    ext e
    simp only [isNonloopAt_edgeGraph_iff hΓ, Set.mem_ofPred_eq, Finset.coe_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hz h.1, h.2⟩⟩
  rw [h1, Set.ncard_coe_finset]

omit [DecidableEq α] in
/-- The elements of the cycle space of a graph are its even sets of edges. -/
theorem indicator_mem_cycleSpace_iff {β : Type*} {G : Graph α β} (F : Finset β) :
    (Finsupp.indicator F fun _ _ => (1 : ZMod 2)) ∈ cycleSpace G ↔ IsEven G F := by
  classical
  have hs : (Finsupp.indicator F fun _ _ => (1 : ZMod 2)).support = F := by
    ext e
    simp [Finsupp.indicator_apply]
  rw [cycleSpace, Submodule.mem_inf, Finsupp.mem_supported, hs, IsEven, LinearMap.mem_ker,
    funext_iff]
  refine and_congr_right fun _ => forall_congr' fun v => ?_
  have h2 : {e | e ∈ F ∧ G.IsNonloopAt e v} =
      (F.filter fun e => G.IsNonloopAt e v : Finset β) := by
    ext e
    simp
  rw [h2, Set.ncard_coe_finset, ← ZMod.natCast_eq_zero_iff_even, Finset.card_filter,
    Finsupp.linearCombination_apply, Finsupp.sum, hs, Finset.sum_apply, Pi.zero_apply,
    Nat.cast_sum]
  refine Eq.congr (Finset.sum_congr rfl fun e he => ?_) rfl
  simp [Finsupp.indicator_apply, he]

/-- The sum modulo two of some sets of edges consists of the edges in an odd number of them. -/
theorem sum_indicator_apply {β : Type*} [DecidableEq β] (D : Finset ι) (B : ι → Finset β) (f : β) :
    (∑ i ∈ D, Finsupp.indicator (B i) fun _ _ => (1 : ZMod 2)) f =
      ((D.filter (f ∈ B ·)).card : ZMod 2) := by
  rw [Finsupp.finsetSum_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Finsupp.indicator_apply]

/-- For a family of two-element sets, the patterns of faces are the cycle double covers of the graph
with these edges that have no empty member and generate the cycle space. -/
theorem isFacePattern_iff (hΓ : ∀ e ∈ Γ, e.card = 2) {C : Finset ι} {z : ι → Finset (Finset α)} :
    IsFacePattern Γ C z ↔ IsCycleDoubleCover (edgeGraph Γ) (fun i : C => z i) ∧
      (∀ i : C, (z i).Nonempty) ∧
        Submodule.span (ZMod 2) (Set.range fun i : C => Finsupp.indicator (z i) fun _ _ => 1) =
          cycleSpace (edgeGraph Γ) := by
  classical
  have hcard (f : Finset α) : {i : C | f ∈ z i}.ncard = (C.filter (f ∈ z ·)).card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext i
    simp [and_comm]
  constructor
  · intro h
    refine ⟨⟨fun i => (isEvenSet_iff hΓ).1 (h.even i i.2), fun f hf => ?_⟩,
      fun i => h.nonempty i i.2, le_antisymm (Submodule.span_le.2 ?_) ?_⟩
    · rw [hcard]
      exact h.two f (by simpa [edgeSet_edgeGraph hΓ] using hf)
    · rintro _ ⟨i, rfl⟩
      exact (indicator_mem_cycleSpace_iff _).2 ((isEvenSet_iff hΓ).1 (h.even i i.2))
    · intro x hx
      have hx1 : x = Finsupp.indicator x.support fun _ _ => (1 : ZMod 2) := by
        ext f
        rw [Finsupp.indicator_apply]
        split_ifs with hf
        · exact Fin.eq_one_of_ne_zero _ (Finsupp.mem_support_iff.1 hf)
        · exact Finsupp.notMem_support_iff.1 hf
      rw [hx1] at hx ⊢
      have hw := (isEvenSet_iff hΓ).2 ((indicator_mem_cycleSpace_iff _).1 hx)
      obtain ⟨D, hD, hDw⟩ := h.span _ hw
      have hsum : (Finsupp.indicator x.support fun _ _ => (1 : ZMod 2)) =
          ∑ i ∈ D, Finsupp.indicator (z i) fun _ _ => (1 : ZMod 2) := by
        ext f
        rw [sum_indicator_apply, Finsupp.indicator_apply]
        by_cases hf : f ∈ Γ
        · split_ifs with hfx
          · exact ((ZMod.natCast_eq_one_iff_odd).2 ((hDw f hf).1 hfx)).symm
          · refine ((ZMod.natCast_eq_zero_iff_even).2 ?_).symm
            exact Nat.not_odd_iff_even.1 (mt (hDw f hf).2 hfx)
        · rw [dif_neg fun hfx => hf (hw.1 hfx), Finset.filter_false_of_mem fun i hi hfi =>
            hf ((h.even i (hD hi)).1 hfi)]
          simp
      rw [hsum]
      exact Submodule.sum_mem _ fun i hi => Submodule.subset_span ⟨⟨i, hD hi⟩, rfl⟩
  · rintro ⟨h, hne, hspan⟩
    refine ⟨fun i hi => (isEvenSet_iff hΓ).2 (h.isEven ⟨i, hi⟩), fun i hi => hne ⟨i, hi⟩,
      fun f hf => ?_, fun w hw => ?_⟩
    · rw [← hcard]
      exact h.ncard_eq_two f (by simpa [edgeSet_edgeGraph hΓ] using hf)
    · rw [isEvenSet_iff hΓ, ← indicator_mem_cycleSpace_iff, ← hspan,
        Finsupp.mem_span_range_iff_exists_finsupp] at hw
      obtain ⟨c, hc⟩ := hw
      refine ⟨c.support.map (Function.Embedding.subtype _), fun i hi => ?_, fun f _ => ?_⟩
      · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
        exact j.2
      · have h1 : (c.sum fun i a => a • Finsupp.indicator (z i) fun _ _ => (1 : ZMod 2)) =
            ∑ i ∈ c.support.map (Function.Embedding.subtype _),
              Finsupp.indicator (z i) fun _ _ => (1 : ZMod 2) := by
          rw [Finset.sum_map, Finsupp.sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hci : c i = 1 := Fin.eq_one_of_ne_zero _ (Finsupp.mem_support_iff.1 hi)
          simp [hci]
        have h2 := DFunLike.congr_fun (h1.symm.trans hc) f
        rw [sum_indicator_apply, Finsupp.indicator_apply] at h2
        rw [← ZMod.natCast_eq_one_iff_odd, h2]
        split_ifs with hf <;> simp [hf]

end Published2.Links.CycleSpace
