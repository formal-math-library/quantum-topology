import Canon.Lemmas.Jacobi.Resolution.Independence
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Values of states and maps of graphs

An injective map of half-edges that commutes with the edges and carries the slots of each vertex
left to resolve to the slots of one vertex, up to a permutation, multiplies the value of a state
by the product of the signs of these permutations.

## Main statements

* `Jacobi.Diagram.resolve_map`: naturality of the values.
-/

noncomputable section

namespace Jacobi

open ChordDiagram

namespace Diagram

/-- An even permutation of three slots keeps their cyclic order, an odd one reverses it. -/
theorem perm_fin_three_add (π : Equiv.Perm (Fin 3)) (i : Fin 3) :
    (Equiv.Perm.sign π = 1 ∧ π (i + 1) = π i + 1 ∧ π (i + 2) = π i + 2) ∨
      (Equiv.Perm.sign π = -1 ∧ π (i + 1) = π i + 2 ∧ π (i + 2) = π i + 1) := by
  revert π i; decide

variable {V L V' L' : Type*} [DecidableEq V] [DecidableEq L] [DecidableEq V'] [DecidableEq L']
variable {k : Type*} [CommRing k] {G : Diagram V L} {G' : Diagram V' L'}

omit [DecidableEq V] [DecidableEq L] [DecidableEq L'] in
/-- A map of graphs carries states to states. -/
theorem IsState.map {φ : HalfEdge V L → HalfEdge V' L'} {f : V → V'}
    {π : V → Equiv.Perm (Fin 3)} {R : Finset V} {ls : List (HalfEdge V L)}
    (hS : G.IsState R ls) (hφ : Function.Injective φ)
    (hpair : ∀ x, G'.pair (φ x) = φ (G.pair x))
    (hslot : ∀ u ∈ R, ∀ i, φ (Sum.inl (u, i)) = Sum.inl (f u, π u i)) :
    G'.IsState (R.image f) (ls.map φ) := by
  have live : ∀ y, IsLive (R.image f) (ls.map φ) y ↔ ∃ x, IsLive R ls x ∧ φ x = y := by
    intro y
    constructor
    · rintro (h | ⟨⟨w, j⟩, hw, rfl⟩)
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
        exact ⟨x, Or.inl hx, rfl⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        refine ⟨Sum.inl (u, (π u).symm j), Or.inr ⟨_, hu, rfl⟩, ?_⟩
        rw [hslot u hu, Equiv.apply_symm_apply]
    · rintro ⟨x, hx | ⟨⟨u, i⟩, hu, rfl⟩, rfl⟩
      · exact Or.inl (List.mem_map_of_mem hx)
      · exact Or.inr ⟨_, Finset.mem_image_of_mem f hu, hslot u hu i⟩
  refine ⟨hS.nodup.map hφ, ?_, fun y hy => ?_⟩
  · rintro ⟨w, j⟩ hw hm
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
    have e' : φ x = φ (Sum.inl (u, (π u).symm j)) := by
      rw [e, hslot u hu, Equiv.apply_symm_apply]
    exact hS.notMem (u, (π u).symm j) hu (hφ e' ▸ hx)
  · obtain ⟨x, hx, rfl⟩ := (live y).mp hy
    exact (live _).mpr ⟨G.pair x, hS.closed x hx, (hpair x).symm⟩

/-- Naturality of the values: a map of graphs multiplies the value of a state by the product of
the signs of the permutations of the slots at the vertices left to resolve. -/
theorem resolve_map {φ : HalfEdge V L → HalfEdge V' L'} {f : V → V'}
    (π : V → Equiv.Perm (Fin 3)) {R : Finset V} {ls : List (HalfEdge V L)}
    (hS : G.IsState R ls) (hφ : Function.Injective φ) (hf : Set.InjOn f R)
    (hpair : ∀ x, G'.pair (φ x) = φ (G.pair x))
    (hslot : ∀ u ∈ R, ∀ i, φ (Sum.inl (u, i)) = Sum.inl (f u, π u i)) :
    G'.resolve k (R.image f) (ls.map φ) =
      ((∏ u ∈ R, Equiv.Perm.sign (π u) : ℤˣ) : ℤ) • G.resolve k R ls := by
  suffices H : ∀ (n : ℕ) (R : Finset V) (ls : List (HalfEdge V L)), R.card ≤ n →
      G.IsState R ls → Set.InjOn f R →
      (∀ u ∈ R, ∀ i, φ (Sum.inl (u, i)) = Sum.inl (f u, π u i)) →
      G'.resolve k (R.image f) (ls.map φ) =
        ((∏ u ∈ R, Equiv.Perm.sign (π u) : ℤˣ) : ℤ) • G.resolve k R ls from
    H R.card R ls le_rfl hS hf hslot
  intro n
  induction n with
  | zero =>
    intro R ls hR hS _ _
    obtain rfl : R = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hR)
    rw [Finset.image_empty, resolve_empty, resolve_empty, Finset.prod_empty, Units.val_one,
      one_smul]
    refine Eq.trans ?_ (G.chordWord_eq k (c := G'.edgeName ∘ φ) fun x _ y _ => ?_)
    · simp [chordWord, List.map_map]
    · rw [Function.comp_apply, Function.comp_apply, G'.edgeName_eq_iff, hpair, hφ.eq_iff,
        hφ.eq_iff]
  | succ n ih =>
    intro R ls hR hS hf hslot
    by_cases h : ∃ s, G.IsSite R ls s
    swap
    · by_cases h0 : R = ∅
      · subst h0
        exact ih ∅ ls (by simp) hS hf hslot
      · rw [G.resolve_eq_zero k h0 (not_exists.mp h), smul_zero]
        refine G'.resolve_eq_zero k (fun e => h0 (Finset.image_eq_empty.mp e)) ?_
        rintro ⟨w, j⟩ ⟨hw, hm⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        rw [← (π u).apply_symm_apply j, ← hslot u hu, hpair, List.mem_map_of_injective hφ] at hm
        exact h ⟨_, hu, hm⟩
    obtain ⟨⟨v, i⟩, hs⟩ := h
    have hv : v ∈ R := hs.1
    have hpv : G'.pair (Sum.inl (f v, π v i)) = φ (G.pair (Sum.inl (v, i))) := by
      rw [← hslot v hv, hpair]
    have hs' : G'.IsSite (R.image f) (ls.map φ) (f v, π v i) :=
      ⟨Finset.mem_image_of_mem f hv, by rw [hpv]; exact List.mem_map_of_mem hs.2⟩
    have herase : (R.image f).erase (f v) = (R.erase v).image f := by
      ext w
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, u, hu, rfl⟩
        exact ⟨u, ⟨fun e => hne (e ▸ rfl), hu⟩, rfl⟩
      · rintro ⟨u, ⟨hne, hu⟩, rfl⟩
        exact ⟨fun e => hne (hf hu hv e), u, hu, rfl⟩
    have hc : (R.erase v).card ≤ n := by
      rw [Finset.card_erase_of_mem hv]; omega
    have hf' : Set.InjOn f (R.erase v : Finset V) :=
      hf.mono (Finset.coe_subset.mpr (Finset.erase_subset v R))
    have hslot' : ∀ u ∈ R.erase v, ∀ i, φ (Sum.inl (u, i)) = Sum.inl (f u, π u i) :=
      fun u hu => hslot u (Finset.mem_of_mem_erase hu)
    rw [resolve_eq_resolveAt (hS.map hφ hpair hslot) hs', resolve_eq_resolveAt hS hs,
      ← Finset.mul_prod_erase R (fun u => Equiv.Perm.sign (π u)) hv]
    have h1 := ih _ _ hc (hS.resolve hs) hf' hslot'
    have h2 := ih _ _ hc (hS.resolve_reverse hs) hf' hslot'
    rw [map_replaceEnd hφ] at h1 h2
    simp only [resolveAt, newEnds, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, herase, hpv, hslot v hv] at h1 h2 ⊢
    rcases perm_fin_three_add (π v) i with ⟨hsg, e1, e2⟩ | ⟨hsg, e1, e2⟩
    · rw [e1, e2] at h1 h2
      rw [h1, h2, hsg, one_mul, smul_sub]
    · rw [e1, e2] at h1 h2
      rw [h1, h2, hsg, neg_mul, one_mul, Units.val_neg, neg_smul, smul_sub]
      abel

end Diagram

end Jacobi
