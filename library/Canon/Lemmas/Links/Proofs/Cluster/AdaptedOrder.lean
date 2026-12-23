import Canon.Lemmas.Cluster.FiniteType.RootOrder
import Canon.Lemmas.Links.Proofs.Cluster.EulerForm
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Published.RootSystem.AdaptedOrder

/-!
# Adapted orders of the positive roots given by numbers

For a positive definite symmetrized Cartan matrix, `Cluster.PosCartan.IsRootKey` singles out the
functions with natural numbers as values that order the positive roots so that the Euler form is
non-negative forwards and non-positive backwards. `Published.RootSystem.IsAdaptedOrder` is the same
condition for the functions from the positive roots of a Cartan datum to any linearly ordered set.

## Main results

* `Published.Links.AdaptedOrder.isRootKey_iff`: the two conditions agree for natural numbers.
* `Published.Links.AdaptedOrder.exists_isRootKey`: every adapted order of the positive roots is
  given by natural numbers.
-/

namespace Published.Links.AdaptedOrder

open Cluster QuantumGroup Published.Links.Root Published.Links.EulerForm

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (M : PosCartan ι) {r : ι → ℕ} (hr : StrictMono r)

omit [LinearOrder ι] in
/-- The positive roots are the roots that are positive vectors. -/
theorem mem_positiveRoots_iff {β : ι → ℤ} :
    β ∈ (equivFiniteType M).1.positiveRoots ↔ M.IsRoot β ∧ IsPosVec β :=
  ⟨fun h => ⟨(isRoot_iff M β).2 h.1, h.2, CartanDatum.ne_zero_of_mem_roots h.1⟩,
    fun h => ⟨(isRoot_iff M β).1 h.1, h.2.1⟩⟩

include hr

/-- **The adapted orders agree.** If the map `r` is increasing for the linear order of the indices,
a function `key` to the natural numbers satisfies `Cluster.PosCartan.IsRootKey` exactly when its
restriction to the positive roots satisfies `Published.RootSystem.IsAdaptedOrder`. -/
theorem isRootKey_iff (key : (ι → ℤ) → ℕ) :
    M.IsRootKey r key ↔
      RootSystem.IsAdaptedOrder (equivFiniteType M).1 fun β => key β := by
  have h (α : (equivFiniteType M).1.positiveRoots) := (mem_positiveRoots_iff M).1 α.2
  have h' (a) (ha : M.IsRoot a) (ha' : IsPosVec a) := (mem_positiveRoots_iff M).2 ⟨ha, ha'⟩
  simp only [RootSystem.IsAdaptedOrder, ← euler_eq M hr]
  constructor
  · intro H
    exact ⟨fun α β e => Subtype.ext ((H α β (h α).1 (h α).2 (h β).1 (h β).2).1 e),
      fun α β => (H α β (h α).1 (h α).2 (h β).1 (h β).2).2⟩
  · rintro ⟨H, H'⟩ a b ha ha' hb hb'
    exact ⟨fun e => congrArg Subtype.val (@H ⟨a, h' a ha ha'⟩ ⟨b, h' b hb hb'⟩ e),
      H' ⟨a, h' a ha ha'⟩ ⟨b, h' b hb hb'⟩⟩

/-- Every adapted order `Published.RootSystem.IsAdaptedOrder` of the positive roots, with values in
any linearly ordered set, is the order that some function `Cluster.PosCartan.IsRootKey` defines. -/
theorem exists_isRootKey {T : Type*} [LinearOrder T] {f : (equivFiniteType M).1.positiveRoots → T}
    (hf : RootSystem.IsAdaptedOrder (equivFiniteType M).1 f) :
    ∃ key, M.IsRootKey r key ∧
      ∀ α β : (equivFiniteType M).1.positiveRoots, key α < key β ↔ f α < f β := by
  classical
  have := (equivFiniteType M).2.finite_positiveRoots.fintype
  let g (a : ι → ℤ) : ℕ :=
    if h : a ∈ (equivFiniteType M).1.positiveRoots then Finset.card {γ | f γ < f ⟨a, h⟩} else 0
  have hmono (α β : (equivFiniteType M).1.positiveRoots) (h : f α < f β) : g α < g β := by
    simp only [g, Subtype.coe_prop, dif_pos, Subtype.coe_eta]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun γ hγ => ?_) |>.2 ⟨α, ?_, ?_⟩)
    · simpa using (Finset.mem_filter.1 hγ).2.trans h
    · simpa using h
    · simp
  have hg (α β : (equivFiniteType M).1.positiveRoots) : g α < g β ↔ f α < f β := by
    refine ⟨fun h => ?_, hmono α β⟩
    rcases lt_trichotomy (f α) (f β) with h' | h' | h'
    · exact h'
    · exact absurd h (hf.1 h' ▸ lt_irrefl _)
    · exact absurd h (hmono β α h').not_gt
  refine ⟨g, (isRootKey_iff M hr g).2 ⟨fun α β e => ?_, fun α β h => hf.2 α β ((hg α β).1 h)⟩, hg⟩
  refine hf.1 (le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_))
  · exact (hmono β α h).ne' e
  · exact (hmono α β h).ne e

end Published.Links.AdaptedOrder
