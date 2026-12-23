/-
Inversions of a partial injection after two values are exchanged.
-/
import Canon.Lemmas.BorderedFloer.Inversions

/-!
# Undoing one inversion

Undoing an inversion lowers the number of inversions by exactly one when no value between its two
values stands between its two places.

## Main results

* `FurtherProofs.Generation.card_inversions_swap_add_one`
* `FurtherProofs.Generation.not_between_of_card_inversions_swap`
-/

namespace FurtherProofs.Generation

open BorderedFloer Finset

variable {n : ℕ} {v : Fin n → ℕ} {p : Fin n × Fin n}

/-- An inversion with nothing in between is undone alone. -/
theorem card_inversions_swap_add_one (hv : Set.InjOn v {m | 0 < v m}) (hp : p ∈ inversions v)
    (h : ∀ j, p.1 < j → j < p.2 → v p.2 < v j → ¬ v j < v p.1) :
    (inversions (swapValues v p)).card + 1 = (inversions v).card := by
  refine le_antisymm (card_inversions_swap_lt hp) ?_
  obtain ⟨hlt, h0, hgt⟩ := mem_inversions.1 hp
  let φ : Fin n × Fin n → Fin n × Fin n := fun q =>
    if q ∈ inversions (swapValues v p) then q
    else sortPair (Equiv.swap p.1 p.2 q.1) (Equiv.swap p.1 p.2 q.2)
  have hinj' : ∀ a b, 0 < v a → v a = v b → a = b := fun a b ha e =>
    hv ha (show 0 < v b from e ▸ ha) e
  have hmem : ∀ q ∈ (inversions v).erase p, φ q ∈ inversions (swapValues v p) := by
    intro q hq
    rw [Finset.mem_erase, mem_inversions, ne_eq, Prod.ext_iff] at hq
    by_cases hq' : q ∈ inversions (swapValues v p)
    · simpa only [φ, if_pos hq'] using hq'
    · simp only [φ, if_neg hq']
      rw [mem_inversions] at hq' ⊢
      simp only [swapValues, Equiv.swap_apply_def, sortPair] at hq' ⊢
      grind
  have hinj : Set.InjOn φ ↑((inversions v).erase p) := by
    intro q hq r hr e
    have hq1 := mem_inversions.1 (Finset.mem_of_mem_erase hq)
    have hr1 := mem_inversions.1 (Finset.mem_of_mem_erase hr)
    simp only [φ] at e
    have hs : ∀ a b : Fin n × Fin n, a.1 < a.2 → b.1 < b.2 →
        sortPair (Equiv.swap p.1 p.2 a.1) (Equiv.swap p.1 p.2 a.2) =
          sortPair (Equiv.swap p.1 p.2 b.1) (Equiv.swap p.1 p.2 b.2) → a = b := by
      intro a b ha hb h
      have hi := (Equiv.swap p.1 p.2).injective
      simp only [sortPair] at h
      split_ifs at h <;> obtain ⟨h1, h2⟩ := Prod.mk.inj h
      · exact Prod.ext (hi h1) (hi h2)
      · have := hi h1; have := hi h2; omega
      · have := hi h1; have := hi h2; omega
      · exact Prod.ext (hi h2) (hi h1)
    have hm : ∀ a b : Fin n × Fin n, a ∈ inversions v → a ∈ inversions (swapValues v p) →
        b ∈ inversions v → b ∉ inversions (swapValues v p) →
          a ≠ sortPair (Equiv.swap p.1 p.2 b.1) (Equiv.swap p.1 p.2 b.2) := by
      rintro a b ha ha' hb hb' rfl
      simp only [mem_inversions, swapValues, sortPair] at ha ha' hb hb'
      split_ifs at ha ha' with hlt'
      · exact hb' ⟨hb.1, ha.2⟩
      · simp only [Equiv.swap_apply_self] at ha'
        omega
    split_ifs at e with c1 c2 c2
    · exact e
    · exact absurd e (hm q r (Finset.mem_of_mem_erase hq) c1 (Finset.mem_of_mem_erase hr) c2)
    · exact absurd e.symm (hm r q (Finset.mem_of_mem_erase hr) c2 (Finset.mem_of_mem_erase hq) c1)
    · exact hs q r hq1.1 hr1.1 e
  rw [← Finset.card_erase_add_one hp]
  exact Nat.succ_le_succ (Finset.card_le_card_of_injOn φ hmem hinj)

/-- An inversion that is undone alone has nothing in between. -/
theorem not_between_of_card_inversions_swap (hp : p ∈ inversions v)
    (h : (inversions (swapValues v p)).card + 1 = (inversions v).card) {j : Fin n}
    (h₁ : p.1 < j) (h₂ : j < p.2) (h₃ : v p.2 < v j) : ¬ v j < v p.1 := by
  intro h₄
  obtain ⟨hlt, h0, hgt⟩ := mem_inversions.1 hp
  let φ : Fin n × Fin n → Fin n × Fin n := fun q =>
    if q ∈ inversions v then q
    else sortPair (Equiv.swap p.1 p.2 q.1) (Equiv.swap p.1 p.2 q.2)
  have hmem : ∀ q ∈ inversions (swapValues v p), φ q ∈ ((inversions v).erase p).erase (p.1, j) := by
    intro q hq
    rw [mem_inversions] at hq
    simp only [swapValues, Equiv.swap_apply_def] at hq
    simp only [φ, sortPair, Finset.mem_erase, mem_inversions, Equiv.swap_apply_def, ne_eq,
      Prod.ext_iff]
    grind
  have hinj : Set.InjOn φ ↑(inversions (swapValues v p)) := by
    intro q hq r hr h
    simp only [Finset.mem_coe, mem_inversions, swapValues, Equiv.swap_apply_def] at hq hr
    simp only [φ, sortPair, mem_inversions, Equiv.swap_apply_def] at h
    rw [Prod.ext_iff]
    grind
  have hj : (p.1, j) ∈ (inversions v).erase p :=
    Finset.mem_erase.2 ⟨fun e => h₂.ne (congrArg Prod.snd e),
      mem_inversions.2 ⟨h₁, h0.trans h₃, h₄⟩⟩
  have := Finset.card_le_card_of_injOn φ hmem hinj
  have := Finset.card_erase_add_one hj
  have := Finset.card_erase_add_one hp
  omega

end FurtherProofs.Generation
