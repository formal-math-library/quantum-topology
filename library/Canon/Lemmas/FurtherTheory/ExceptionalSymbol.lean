/-
The normalised symbols off the exceptional list.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreCharacteristic
import Canon.Manifold3.ExceptionalList

/-!
# Symbols off the exceptional list

Off the exceptional list the subgroup of the fibre is characteristic, but for three symbols: those
of the connected sum of two projective spaces, of the flat manifold over the projective plane and
of the 3-torus.

## Main results

* `FurtherTheory.isFibreRigid_or_eq`
-/

namespace FurtherTheory

open Manifold3 NormalSurfaces.SeifertClass

/-- Normalised pairs of multiplicity two are `(2, 1)`. -/
theorem eq_replicate_of_two {I : SeifertSymbol} (hI : I.IsNormalised) {s : Multiset (ℕ × ℤ)}
    (hs : s ≤ I.pairs) (h : ∀ x ∈ s, x.1 = 2) :
    s = Multiset.replicate (Multiset.card s) (2, 1) :=
  Multiset.eq_replicate_card.2 fun x hx => by
    obtain ⟨h0, h1, -⟩ := hI x (Multiset.mem_of_le hs hx)
    have h2 := h x hx
    exact Prod.ext h2 (by simp only; omega)

/-- Three normalised pairs, two of multiplicity two. -/
theorem exists_pairs_eq_of_count {I : SeifertSymbol} (hI : I.IsNormalised)
    (hc : Multiset.card I.pairs = 3) (h : 2 ≤ Multiset.count 2 (I.pairs.map Prod.fst)) :
    ∃ x, I.pairs = {(2, 1), (2, 1), x} := by
  set s := I.pairs.filter fun x => 2 = x.1 with hs
  set t := I.pairs.filter fun x => ¬ 2 = x.1
  have hst : s + t = I.pairs := Multiset.filter_add_not _ _
  rw [Multiset.count_map] at h
  have he := eq_replicate_of_two hI (Multiset.filter_le (fun x => 2 = x.1) _)
    fun x hx => (Multiset.mem_filter.1 hx).2.symm
  rw [← hs] at he h
  have hsum : Multiset.card s + Multiset.card t = 3 := by rw [← Multiset.card_add, hst, hc]
  obtain hs2 | hs3 : Multiset.card s = 2 ∨ Multiset.card s = 3 := by omega
  · obtain ⟨x, hx⟩ := Multiset.card_eq_one.1 (by omega : Multiset.card t = 1)
    exact ⟨x, by rw [← hst, he, hs2, hx]; rfl⟩
  · have ht := Multiset.card_eq_zero.1 (by omega : Multiset.card t = 0)
    exact ⟨(2, 1), by rw [← hst, he, hs3, ht]; rfl⟩

/-- **The symbols off the exceptional list** keep the subgroup of the fibre, or are one of
three. -/
theorem isFibreRigid_or_eq {I : SeifertSymbol} (hI : I.IsNormalised)
    (hg : I.orientableBase = false → I.genus ≠ 0) (hX : ¬ IsExceptionalManifold.IsSymbol I) :
    IsFibreRigid I ∨ I = ⟨0, false, 1, 0⟩ ∨ I = ⟨-1, false, 1, {(2, 1), (2, 1)}⟩ ∨
      I = ⟨0, true, 1, 0⟩ := by
  simp only [IsExceptionalManifold.IsSymbol, not_or, not_and] at hX
  obtain ⟨h1, h2, h3, h4, h5⟩ := hX
  by_cases hA : I = ⟨0, false, 1, 0⟩
  · exact Or.inr (Or.inl hA)
  by_cases hB : I = ⟨-1, false, 1, {(2, 1), (2, 1)}⟩
  · exact Or.inr (Or.inr (Or.inl hB))
  by_cases hC : I = ⟨0, true, 1, 0⟩
  · exact Or.inr (Or.inr (Or.inr hC))
  obtain ⟨b, ε, g, p⟩ := I
  simp only at h1 h2 h3
  refine Or.inl ⟨hI, hg, fun ho hg' => ?_, fun ho hg' hc => ?_, fun ho hg' => ?_, fun hX he => ?_⟩
  · have := h1 ho hg'
    simp only
    omega
  · by_contra! h
    exact h2 ho hg' (exists_pairs_eq_of_count hI hc h)
  · obtain rfl : ε = false := ho
    obtain rfl : g = 1 := hg'
    by_contra! h
    have := h3 rfl rfl (Nat.le_of_lt_succ h)
    push Not at this
    exact hA (by simp [this])
  have hrep : ∀ k, Multiset.card p = k → (∀ x ∈ p, x.1 = 2) → p = Multiset.replicate k (2, 1) :=
    fun k hk h => hk ▸ eq_replicate_of_two hI le_rfl h
  simp only at he
  rcases hX with (⟨ho, hg', hc⟩ | ⟨ho, hg', hc, hn⟩ | ⟨ho, hg', hc⟩ | ⟨ho, hg', hc, hall⟩ |
    ⟨ho, hg', hc, hall⟩ | ⟨ho, hg', hc⟩) | ⟨ho, hg', hp⟩ <;> simp only at ho hg' <;> subst ho hg'
  · exact h1 rfl rfl hc
  · exact h2 rfl rfl (exists_pairs_eq_of_count hI hc hn)
  · have := h3 rfl rfl hc
    push Not at this
    exact hA (by simp [this])
  · obtain rfl := hrep 4 hc hall
    have hb : (b : ℚ) = (-2 : ℤ) := by
      simp only [Multiset.map_replicate, Multiset.sum_replicate] at he
      norm_num at he ⊢
      linarith
    exact h5 (by rw [Int.cast_injective hb]; rfl)
  · obtain rfl := hrep 2 hc hall
    have hb : (b : ℚ) = (-1 : ℤ) := by
      simp only [Multiset.map_replicate, Multiset.sum_replicate] at he
      norm_num at he ⊢
      linarith
    exact hB (by rw [Int.cast_injective hb]; rfl)
  · obtain rfl : p = 0 := Multiset.card_eq_zero.1 hc
    exact h4 (by simpa using he)
  · obtain rfl : p = 0 := hp
    exact hC (by simpa using he)

end FurtherTheory
