import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort

/-!
# Ordered products over the fibres of partial maps of finite linear orders

For a partial map `α` from `Fin m` to `Fin k` the values of a family in a monoid over the fibre
of `α` over `j` are multiplied in increasing order.  For partial maps that are monotone where
they are defined this is compatible with composition.

## Main definitions and results

* `FoundationalLemmas.fibreMul α j x`: the product over the fibre, in increasing order.
* `FoundationalLemmas.fibreMul_bind`: the product over a composite is the product of the products.
-/

namespace FoundationalLemmas

variable {l m k : ℕ}

/-- The points over `j` of a partial map, in increasing order. -/
def fibreList (α : Fin m → Option (Fin k)) (j : Fin k) : List (Fin m) :=
  (List.finRange m).filter fun i => decide (α i = some j)

/-- The points in the list of a fibre are those over the given point. -/
theorem mem_fibreList {α : Fin m → Option (Fin k)} {j : Fin k} {i : Fin m} :
    i ∈ fibreList α j ↔ α i = some j := by
  simp [fibreList]

/-- The list of a fibre is strictly increasing. -/
theorem pairwise_fibreList (α : Fin m → Option (Fin k)) (j : Fin k) :
    (fibreList α j).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange m).filter _

/-- A strictly increasing list of the points over `j` is the list of the fibre. -/
theorem fibreList_eq (α : Fin m → Option (Fin k)) (j : Fin k) (L : List (Fin m))
    (hmem : ∀ i, i ∈ L ↔ α i = some j) (hL : L.Pairwise (· < ·)) : fibreList α j = L :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => absurd h' (lt_asymm h))
    (pairwise_fibreList α j) hL
    ((List.perm_ext_iff_of_nodup ((pairwise_fibreList α j).imp ne_of_lt)
      (hL.imp ne_of_lt)).2 fun i => mem_fibreList.trans (hmem i).symm)

/-- A partial map is monotone where it is defined. -/
def IsMonotonePartial (α : Fin m → Option (Fin k)) : Prop :=
  ∀ ⦃i i' j j'⦄, i < i' → α i = some j → α i' = some j' → j ≤ j'

/-- The fibre of a composite is the concatenation of the fibres over the fibre. -/
theorem fibreList_bind {α : Fin l → Option (Fin m)} (hα : IsMonotonePartial α)
    (β : Fin m → Option (Fin k)) (j : Fin k) :
    fibreList (fun i => (α i).bind β) j = (fibreList β j).flatMap (fibreList α) := by
  refine fibreList_eq _ _ _ (fun i => ?_) ?_
  · rw [List.mem_flatMap, Option.bind_eq_some_iff]
    exact ⟨fun ⟨b, hb, hi⟩ => ⟨b, mem_fibreList.1 hi, mem_fibreList.1 hb⟩,
      fun ⟨b, hi, hb⟩ => ⟨b, mem_fibreList.2 hb, mem_fibreList.2 hi⟩⟩
  · refine List.pairwise_flatMap.2 ⟨fun b _ => pairwise_fibreList α b,
      (pairwise_fibreList β j).imp fun {b b'} hbb i hi i' hi' => ?_⟩
    rw [mem_fibreList] at hi hi'
    rcases lt_trichotomy i i' with h | h | h
    · exact h
    · subst h
      exact absurd (Option.some.inj (hi.symm.trans hi')) hbb.ne
    · exact absurd (hα h hi' hi) (not_le.2 hbb)

variable {M : Type*} [Monoid M]

/-- The product in increasing order of values over a fibre. -/
def fibreMul (α : Fin m → Option (Fin k)) (j : Fin k) (x : ∀ i, α i = some j → M) : M :=
  ((fibreList α j).map fun i => if h : α i = some j then x i h else 1).prod

/-- The product over a fibre with one point is the value at that point. -/
theorem fibreMul_eq_of_unique {α : Fin m → Option (Fin k)} {j : Fin k}
    (x : ∀ i, α i = some j → M) {i : Fin m} (hi : α i = some j)
    (hu : ∀ i', α i' = some j → i' = i) : fibreMul α j x = x i hi := by
  rw [fibreMul, fibreList_eq α j [i] (fun i' => by
    rw [List.mem_singleton]
    exact ⟨fun h => h ▸ hi, hu i'⟩) (List.pairwise_singleton _ _),
    List.map_singleton, List.prod_singleton, dif_pos hi]

/-- The product over a composite is the product of the products. -/
theorem fibreMul_bind {α : Fin l → Option (Fin m)} (hα : IsMonotonePartial α)
    (β : Fin m → Option (Fin k)) (j : Fin k) (x : ∀ i, (α i).bind β = some j → M) :
    fibreMul (fun i => (α i).bind β) j x =
      fibreMul β j fun b hb => fibreMul α b fun i hi => x i (by rw [hi]; exact hb) := by
  unfold fibreMul
  rw [fibreList_bind hα, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun b hb => ?_)
  rw [Function.comp_apply, dif_pos (mem_fibreList.1 hb)]
  refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
  rw [dif_pos (mem_fibreList.1 hi)]
  exact dif_pos ((congrArg (Option.bind · β) (mem_fibreList.1 hi)).trans (mem_fibreList.1 hb))

/-- Products over equal maps of equal values are equal. -/
theorem fibreMul_congr {α β : Fin m → Option (Fin k)} (h : α = β) (j : Fin k)
    (x : ∀ i, α i = some j → M) :
    fibreMul α j x = fibreMul β j fun i hi => x i (by rw [h]; exact hi) := by
  subst h
  rfl

/-- The product over a fibre with one point is bijective in the values. -/
theorem bijective_fibreMul {α : Fin m → Option (Fin k)} {j : Fin k}
    (h : ∃! i, α i = some j) : Function.Bijective (fibreMul (M := M) α j) := by
  obtain ⟨i, hi, hu⟩ := h
  refine ⟨fun x y hxy => funext fun i' => funext fun hi' => ?_,
    fun a => ⟨fun _ _ => a, fibreMul_eq_of_unique _ hi hu⟩⟩
  obtain rfl := hu i' hi'
  exact (fibreMul_eq_of_unique x hi hu).symm.trans (hxy.trans (fibreMul_eq_of_unique y hi hu))

end FoundationalLemmas
