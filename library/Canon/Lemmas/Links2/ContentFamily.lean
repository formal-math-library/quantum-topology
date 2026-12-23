import Canon.Published2.ContentFamily
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Push

/-!
# Local rules for content vectors

A set of sequences that is closed under admissible transpositions consists of content vectors as
soon as its sequences satisfy three rules for at most three neighbouring entries.

## Main results

* `Published2.IsContentVector.ne_next`, `Published2.IsContentVector.ne_next_next`: the rules hold
  for content vectors.
* `Published2.isContentFamily_of_local`: they are enough for a family.
-/

namespace Published2

variable {n : ℕ}

/-- Neighbouring entries of a content vector are different. -/
theorem IsContentVector.ne_next {a : Fin n → ℤ} (ha : IsContentVector a) {i j : Fin n}
    (hij : (i : ℕ) + 1 = j) : a i ≠ a j := fun h => by
  obtain ⟨r, h1, h2, -⟩ := (ha.exists_between i j (Fin.lt_def.2 (by omega)) h).1
  rw [Fin.lt_def] at h1 h2
  omega

/-- Three neighbouring entries of a content vector do not begin and end with the same number. -/
theorem IsContentVector.ne_next_next {a : Fin n → ℤ} (ha : IsContentVector a) {i k : Fin n}
    (hik : (i : ℕ) + 2 = k) : a i ≠ a k := fun h => by
  obtain ⟨⟨r, h1, h2, h3⟩, s, h4, h5, h6⟩ := ha.exists_between i k (Fin.lt_def.2 (by omega)) h
  rw [Fin.lt_def] at h1 h2 h4 h5
  obtain rfl : r = s := Fin.ext (by omega)
  omega

section Local

variable {S : Set (Fin n → ℤ)} (h0 : ∀ a ∈ S, ∀ i : Fin n, (i : ℕ) = 0 → a i = 0)
  (h1 : ∀ a ∈ S, ∀ i j : Fin n, (i : ℕ) + 1 = j → a i ≠ a j)
  (h2 : ∀ a ∈ S, ∀ i j k : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k →
    a j = a i + 1 ∨ a i = a j + 1 → a i ≠ a k)
  (hs : ∀ a ∈ S, ∀ i j : Fin n, (i : ℕ) + 1 = j → a j ≠ a i + 1 → a i ≠ a j + 1 →
    a ∘ Equiv.swap i j ∈ S)

include h0 h1 hs in
private theorem exists_neighbour (q : ℕ) :
    ∀ a ∈ S, ∀ i : Fin n, (i : ℕ) = q + 1 → ∃ p < i, a p = a i + 1 ∨ a i = a p + 1 := by
  induction q with
  | zero =>
    intro a ha i hi
    have hi0 : ((⟨0, by omega⟩ : Fin n) : ℕ) + 1 = i := by simp [hi]
    by_contra hcon
    push Not at hcon
    have hlt : (⟨0, by omega⟩ : Fin n) < i := Fin.lt_def.2 (by simp [hi])
    obtain ⟨h3, h4⟩ := hcon _ hlt
    have h5 := h0 _ (hs a ha _ i hi0 h4 h3) ⟨0, by omega⟩ rfl
    rw [Function.comp_apply, Equiv.swap_apply_left] at h5
    exact h1 a ha _ i hi0 ((h0 a ha _ rfl).trans h5.symm)
  | succ q ih =>
    intro a ha i hi
    by_contra hcon
    push Not at hcon
    let j : Fin n := ⟨q + 1, by omega⟩
    have hji : (j : ℕ) + 1 = i := by simp [j, hi]
    obtain ⟨h3, h4⟩ := hcon j (Fin.lt_def.2 (by omega))
    obtain ⟨p, hp, h5⟩ := ih _ (hs a ha j i hji h4 h3) j rfl
    have hpi : p < i := hp.trans (Fin.lt_def.2 (by omega))
    rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hp.ne hpi.ne] at h5
    exact h5.elim (hcon p hpi).1 (hcon p hpi).2

include h1 h2 hs in
private theorem exists_between {e : ℤ} (he : e = 1 ∨ e = -1) (d : ℕ) :
    ∀ a ∈ S, ∀ p q : Fin n, (p : ℕ) + d = q → p < q → a p = a q →
      ∃ r, p < r ∧ r < q ∧ a r = a p + e := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro a ha p q hd hpq h
  by_contra! hcon
  obtain ⟨j, hj⟩ : ∃ j : Fin n, (j : ℕ) + 1 = q := ⟨⟨q - 1, by omega⟩, by simp; omega⟩
  have hjq : j < q := Fin.lt_def.2 (by omega)
  have h3 := h1 a ha j q hj
  have hpj : p < j := Fin.lt_def.2 <| by
    by_contra hle
    obtain rfl : p = j := Fin.ext (by omega)
    exact h3 h
  have h4 := hcon j hpj hjq
  by_cases h5 : a j = a p - e
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, (p : ℕ) + 1 = i := ⟨⟨p + 1, by omega⟩, rfl⟩
    by_cases hij : i = j
    · subst hij
      exact h2 a ha p i q hi hj (by omega) h
    have hpi : p < i := Fin.lt_def.2 (by omega)
    have hij' : i < j := Fin.lt_def.2 (by omega)
    have h6 := h1 a ha p i hi
    have h7 := hcon i hpi (hij'.trans hjq)
    by_cases h8 : a i = a p - e
    · obtain ⟨r, hir, hrj, hr⟩ := ih (j - i) (by omega) a ha i j (by omega) hij' (h8.trans h5.symm)
      obtain ⟨r', h9, h10, h11⟩ :=
        ih (r - p) (by omega) a ha p r (by omega) (hpi.trans hir) (by omega)
      exact hcon r' h9 (h10.trans (hrj.trans hjq)) h11
    · obtain ⟨r, hir, hrq, hr⟩ := ih (q - i) (by omega) _
        (hs a ha p i hi (by omega) (by omega)) i q (by omega) (hij'.trans hjq) (by
          rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hpq.ne' (hij'.trans hjq).ne', h])
      rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (hpi.trans hir).ne' hir.ne'] at hr
      exact hcon r (hpi.trans hir) hrq hr
  · obtain ⟨r, hpr, hrj, hr⟩ := ih (j - p) (by omega) _
      (hs a ha j q hj (by omega) (by omega)) p j (by omega) hpj (by
        rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hpj.ne hpq.ne, h])
    rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hpj.ne hpq.ne,
      Equiv.swap_apply_of_ne_of_ne hrj.ne (hrj.trans hjq).ne] at hr
    exact hcon r hpr (hrj.trans hjq) hr

include h0 h1 h2 hs in
/-- **Local rules.** A set of sequences is a family of content vectors if their first entry is `0`,
neighbouring entries are different, there are no neighbouring entries `a, a ± 1, a`, and admissible
transpositions do not lead out of the set. -/
theorem isContentFamily_of_local : IsContentFamily S where
  isContentVector a ha := by
    refine ⟨h0 a ha, fun q hq => ?_, fun p q hpq h => ?_⟩
    · obtain ⟨p, hp, h⟩ := exists_neighbour h0 h1 hs (q - 1) a ha q (by omega)
      exact ⟨p, hp, by omega⟩
    · obtain ⟨r, hpr, hrq, hr⟩ :=
        exists_between h1 h2 hs (.inr rfl) (q - p) a ha p q (by omega) hpq h
      obtain ⟨t, hpt, htq, ht⟩ :=
        exists_between h1 h2 hs (.inl rfl) (q - p) a ha p q (by omega) hpq h
      exact ⟨⟨r, hpr, hrq, by omega⟩, t, hpt, htq, by omega⟩
  swap_mem := hs

end Local

end Published2
