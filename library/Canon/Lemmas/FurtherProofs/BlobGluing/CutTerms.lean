/-
Successive cuts.
-/
import Canon.StatementNotions.AInfinityTensorProduct
import Mathlib.Order.Filter.Basic

/-!
# Successive cuts

Let an element be cut at the members of a list, one after the other.  If each element can be cut at
almost all further places, then almost all places can be inserted in the list.

## Main definitions

* `FurtherProofs.BlobGluing.cutTerms D R u l`: the elements that can be cut at the members of `l`.

## Main results

* `FurtherProofs.BlobGluing.eventually_mem_cutTerms`: inserting a cut.
* `FurtherProofs.BlobGluing.exists_labelled_eq`: lists of labelled cuts.
-/

namespace FurtherProofs.BlobGluing

variable {T Λ : Type} [LinearOrder T] (τ : Λ → T) {Δ : Option Λ → Type} (D : ∀ u, Set (Δ u))
  (R : ∀ u v, Δ u → Δ (some v) → Prop)

/-- The elements of `Δ u` that can be cut successively at the elements of a list. -/
def cutTerms : ∀ u : Option Λ, List Λ → Set (Δ u)
  | u, [] => D u
  | u, v :: l => {d | ∃ b ∈ cutTerms (some v) l, R u v d b}

variable {τ D R}

theorem forall_of_mem_cutTerms {P : ∀ u, Λ → Δ u → Prop} (h : ∀ u v d b, R u v d b → P u v d)
    (h' : ∀ u v w d b, R u v d b → P (some v) w b → P u w d) {u : Option Λ} {l : List Λ} {d : Δ u}
    (hd : d ∈ cutTerms D R u l) : ∀ w ∈ l, P u w d := by
  induction l generalizing u with
  | nil => simp
  | cons v l ih =>
    obtain ⟨b, hb, hdb⟩ := hd
    exact List.forall_mem_cons.2 ⟨h u v d b hdb, fun w hw => h' u v w d b hdb (ih hb w hw)⟩

/-- **Inserting a cut.** -/
theorem eventually_mem_cutTerms {N : ∀ u, Set (Δ u)} {F : Filter T} (hF : ∀ a, ∀ᶠ t in F, t ≠ a)
    (hN : ∀ u v d b, R u v d b → d ∈ N u → b ∈ N (some v))
    (hend : ∀ u, ∀ d ∈ D u ∩ N u, ∀ᶠ t in F, (∀ w ∈ u, τ w < t) →
      ∃ v, τ v = t ∧ ∃ b ∈ D (some v), R u v d b)
    (hmid : ∀ u v d b, R u v d b → d ∈ N u → ∀ᶠ t in F, (∀ w ∈ u, τ w < t) → t < τ v →
      ∃ v', τ v' = t ∧ ∃ b', R u v' d b' ∧ R (some v') v b' b)
    {u : Option Λ} {l : List Λ} {d : Δ u} (hd : d ∈ cutTerms D R u l) (hdN : d ∈ N u) :
    ∀ᶠ t in F, (∀ w ∈ u, τ w < t) →
      ∃ l' : List Λ, l'.map τ = (l.map τ).orderedInsert (· ≤ ·) t ∧ d ∈ cutTerms D R u l' := by
  induction l generalizing u with
  | nil =>
    filter_upwards [hend u d ⟨hd, hdN⟩] with t ht htu
    obtain ⟨v, rfl, b, hb, h⟩ := ht htu
    exact ⟨[v], rfl, b, hb, h⟩
  | cons v l ih =>
    obtain ⟨b, hb, h⟩ := hd
    filter_upwards [hmid u v d b h hdN, ih hb (hN u v d b h hdN), hF (τ v)] with t h₁ h₂ hv htu
    rcases hv.lt_or_gt with hv | hv
    · obtain ⟨v', rfl, b', h₁, h₂⟩ := h₁ htu hv
      exact ⟨v' :: v :: l, by simp [hv.le], b', ⟨b, hb, h₂⟩, h₁⟩
    · obtain ⟨l', hl', hb'⟩ := h₂ (by simpa using hv)
      exact ⟨v :: l', by simp [hl', hv], b, hb', h⟩

open PLBlob.CutDiagram in
/-- A list of labelled cuts is given by the set of cuts and a labelling. -/
theorem exists_labelled_eq {C Obj : Type} [LinearOrder C] {x : Finset C} {l : List (C × Obj)}
    (h : l.map Prod.fst = x.sort) : ∃ β, labelled x β = l := by
  have hx (t : x) : ∃ b, (t.1, b) ∈ l := by
    obtain ⟨p, hp, hpt⟩ := List.mem_map.1 (h ▸ (Finset.mem_sort _).2 t.2 : t.1 ∈ l.map Prod.fst)
    exact ⟨p.2, hpt ▸ hp⟩
  choose β hβ using hx
  have hl : l.Pairwise (·.1 < ·.1) := List.pairwise_map.1 (h ▸ (Finset.sortedLT_sort x).pairwise)
  have hs : (labelled x β).Sublist l := List.sublist_of_subperm_of_pairwise
    (r := fun a b => a.1 < b.1) (List.subperm_of_subset ((pairwise_labelled x β).imp fun h e =>
      h.ne (congrArg Prod.fst e)) fun p hp => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
        exact hβ t) (pairwise_labelled x β) hl
  refine ⟨β, hs.eq_of_length ?_⟩
  rw [← l.length_map Prod.fst, h]
  simp [labelled]

end FurtherProofs.BlobGluing
