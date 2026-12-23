/-
Lemmas only: acyclicity from a matching that is triangular for an order on a basis.
-/
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.Data.Fintype.Card
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Abel

/-!
# Acyclicity from a triangular matching

Let `d` square to zero on the free module on a type `α`, let `S` and `T` be sets of basis elements
in two neighbouring degrees and `N` and `N₀` sets of basis elements below `S` and below its
boundaries.  Suppose that a map `h` makes `d h + h d - 1` triangular on `S`, modulo `N`, for a key
`κ`.  Then every element of `S` that is a cycle modulo `N₀` is a boundary from `T` modulo `N`.

* `Grid.exists_boundary_mod_of_triangular`.
-/

open Finsupp

namespace Grid

variable {α K k : Type*} [CommRing k] [LinearOrder K]

/-- Let `h` map the chains on `S` to chains on `T`, and the chains on `N₀` to chains on `N`, let
`d d = 0` on `T` and let `d` map the chains on `N` to chains on `N₀`.  If for every `g ∈ S` the
element `d h g + h d g - g` involves only elements of `N` and elements of `S` of smaller key, then
every chain on the finite set `S` whose boundary is a chain on `N₀` is the boundary of a chain on
`T` up to a chain on `N`. -/
theorem exists_boundary_mod_of_triangular (κ : α → K) (d h : (α →₀ k) →ₗ[k] (α →₀ k))
    {S T N N₀ : Set α} (hS : S.Finite) (hdd : ∀ z ∈ supported k k T, d (d z) = 0)
    (hdN : ∀ z ∈ supported k k N, d z ∈ supported k k N₀)
    (hhN : ∀ z ∈ supported k k N₀, h z ∈ supported k k N)
    (hh : ∀ g ∈ S, h (single g 1) ∈ supported k k T)
    (herr : ∀ g ∈ S, d (h (single g 1)) + h (d (single g 1)) - single g 1 ∈
      supported k k ({g' ∈ S | κ g' < κ g} ∪ N))
    {z : α →₀ k} (hz : z ∈ supported k k S) (hdz : d z ∈ supported k k N₀) :
    ∃ w ∈ supported k k T, d w - z ∈ supported k k N := by
  classical
  have hmapsTo : ∀ y ∈ supported k k S, h y ∈ supported k k T := by
    intro y hy
    rw [supported_eq_span_single] at hy
    refine Submodule.span_induction (p := fun y _ => h y ∈ supported k k T) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨g, hg, rfl⟩
      exact hh g hg
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ a hx
  suffices H : ∀ m : ℕ, ∀ y : α →₀ k,
      y ∈ supported k k {g ∈ S | (hS.toFinset.filter fun g' => κ g' < κ g).card < m} →
        d y ∈ supported k k N₀ → ∃ w ∈ supported k k T, d w - y ∈ supported k k N by
    refine H (hS.toFinset.card + 1) z ?_ hdz
    have hsub : S ⊆ {g ∈ S |
        (hS.toFinset.filter fun g' => κ g' < κ g).card < hS.toFinset.card + 1} :=
      fun g hg => ⟨hg, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
    exact supported_mono hsub hz
  intro m
  induction m with
  | zero =>
    intro y hy _
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    have : y = 0 := by
      have h0 : {g ∈ S | (hS.toFinset.filter fun g' => κ g' < κ g).card < 0} = (∅ : Set α) := by
        ext g
        simp
      rw [h0, supported_empty] at hy
      exact hy
    rw [this, map_zero, sub_zero]
    exact Submodule.zero_mem _
  | succ m ih =>
    intro y hy hdy
    have hyS : y ∈ supported k k S := supported_mono (fun g hg => hg.1) hy
    have hlow : d (h y) + h (d y) - y ∈ supported k k
        {g ∈ S | (hS.toFinset.filter fun g' => κ g' < κ g).card < m} ⊔ supported k k N := by
      rw [supported_eq_span_single] at hy
      refine Submodule.span_induction
        (p := fun y _ => d (h y) + h (d y) - y ∈ supported k k
          {g ∈ S | (hS.toFinset.filter fun g' => κ g' < κ g).card < m} ⊔ supported k k N)
        ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨g, ⟨hgS, hgm⟩, rfl⟩
        rw [← supported_union]
        refine supported_mono ?_ (herr g hgS)
        rintro g' (⟨hg'S, hg'⟩ | hN)
        · refine Or.inl ⟨hg'S, lt_of_lt_of_le ?_ (Nat.le_of_lt_succ hgm)⟩
          refine Finset.card_lt_card
            ((Finset.ssubset_iff_of_subset fun x hx => ?_).2 ⟨g', ?_, ?_⟩)
          · exact Finset.mem_filter.2
              ⟨(Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2.trans hg'⟩
          · exact Finset.mem_filter.2 ⟨hS.mem_toFinset.2 hg'S, hg'⟩
          · simp
        · exact Or.inr hN
      · simp
      · intro x y _ _ hx hy
        have e : d (h (x + y)) + h (d (x + y)) - (x + y) =
            (d (h x) + h (d x) - x) + (d (h y) + h (d y) - y) := by
          simp only [map_add]
          abel
        rw [e]
        exact Submodule.add_mem _ hx hy
      · intro a x _ hx
        have e : d (h (a • x)) + h (d (a • x)) - a • x = a • (d (h x) + h (d x) - x) := by
          simp only [map_smul, smul_sub, smul_add]
        rw [e]
        exact Submodule.smul_mem _ a hx
    obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.1 hlow
    have hde : d e ∈ supported k k N₀ := by
      have : d e = d (d (h y)) + d (h (d y)) - d y - d f := by
        rw [← map_add, ← map_sub, ← map_sub, ← hef, add_sub_cancel_right]
      rw [this, hdd _ (hmapsTo y hyS), zero_add]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (hdN _ (hhN _ hdy)) hdy) (hdN _ hf)
    obtain ⟨w, hw, hdw⟩ := ih e he hde
    refine ⟨h y - w, Submodule.sub_mem _ (hmapsTo y hyS) hw, ?_⟩
    have : d (h y - w) - y = f - h (d y) - (d w - e) := by
      have hf' : f = d (h y) + h (d y) - y - e := by rw [← hef, add_sub_cancel_left]
      rw [map_sub, hf']
      abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hf (hhN _ hdy)) hdw

end Grid
