/-
Alcove labels are separated by the contents of their successors modulo `l`.
-/
import Canon.Lemmas.KazhdanWenzl.AlcoveTableaux

/-!
# Separation of alcove labels

A relation between the alcove labels of each level is a *bisimulation for the contents modulo
`l`* when every step `μ → ν` from the first of two related labels is matched by a step
`μ' → ν'` from the second one to a related label, the two added cells having the same content
modulo `l`. Such a relation relates equal labels only: the residues modulo `l` of the numbers
`μ_i + n - 1 - i` and the number of cells determine an alcove diagram.

In the Verlinde category this separates the summands of the tensor powers of the vector object:
an isomorphism between the summands of two paths carries the eigenspaces of the Jucys–Murphy
element, whose eigenvalues are the powers of `q ^ 2` at the contents.

* `KazhdanWenzl.Alc.eq_of_bisim`: a bisimulation for the contents modulo `l` is contained in
  the equality.
-/

namespace KazhdanWenzl

namespace Alc

open YoungDiagram

variable {n l : ℕ}

/-- **Separation of alcove labels.** A relation between the alcove labels of each level such
that every step from the first of two related labels is matched by a step from the second one
to a related label, with the same content of the added cell modulo `l`, relates equal labels
only. -/
theorem eq_of_bisim (hn : 1 ≤ n) (hnl : n ≤ l) (R : ∀ m, Alc n l m → Alc n l m → Prop)
    (hstep : ∀ (m : ℕ) (μ μ' : Alc n l m), R m μ μ' → ∀ ν : Alc n l (m + 1), edge n l m μ ν →
      ∃ ν' : Alc n l (m + 1), edge n l m μ' ν' ∧ R (m + 1) ν ν' ∧
        ∃ c ∈ ν.1.1, c ∉ μ.1.1 ∧ ∃ c' ∈ ν'.1.1, c' ∉ μ'.1.1 ∧
          (c.2 : ℤ) - c.1 ≡ (c'.2 : ℤ) - c'.1 [ZMOD l])
    {m : ℕ} {μ μ' : Alc n l m} (h : R m μ μ') : μ = μ' := by
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · -- one row: the number of cells determines the diagram
    obtain rfl : n = 1 := by omega
    have hb : ∀ ν : Alc 1 l m,
        betaSet 1 (1 + (l - 1)) ν.1.1 = {((m : ℕ) : ZMod (1 + (l - 1)))} := by
      intro ν
      have h3 := sum_rowLen ν.1.2.2
      rw [Finset.sum_range_one, ν.1.2.1] at h3
      simp [betaSet, beta, h3]
    exact ext (IsAlcove.eq_of_betaSet_eq μ.isAlcove μ'.isAlcove (by rw [μ.1.2.1, μ'.1.2.1])
      (by rw [hb μ, hb μ']))
  · obtain ⟨K, rfl⟩ : ∃ K, l = n + K := ⟨l - n, by omega⟩
    have hα : ∀ {j : ℕ} (ν : Alc n (n + K) j), IsAlcove n K ν.1.1 := fun ν =>
      ⟨ν.isAlcove.1, by have := ν.isAlcove.2; omega⟩
    have key := eq_of_rel_of_isAlcove (K := K) h2
      (fun a b => ∃ (m : ℕ) (μ μ' : Alc n (n + K) m), μ.1.1 = a ∧ μ'.1.1 = b ∧ R m μ μ') ?_ ?_
      (hα μ) (hα μ') ⟨m, μ, μ', rfl, rfl, h⟩
    · exact ext key
    · rintro a b ⟨m, μ, μ', rfl, rfl, -⟩
      rw [μ.1.2.1, μ'.1.2.1]
    · rintro a b ⟨m, μ, μ', rfl, rfl, hR⟩ ν hcov hν
      have hc : ν.card = m + 1 := by rw [(covBy_iff.1 hcov).2, μ.1.2.1]
      have hν' : IsAlcove n (n + K - n) ν := ⟨hν.1, by have := hν.2; omega⟩
      obtain ⟨ν', he, hR', c, hc1, hc2, c', hc1', hc2', hcong⟩ :=
        hstep m μ μ' hR (ofIsAlcove hν' hc) hcov.le
      refine ⟨ν'.1.1, covBy_of_edge he, hα ν',
        ⟨m + 1, ofIsAlcove hν' hc, ν', rfl, rfl, hR'⟩, ?_⟩
      intro x hx hxμ x' hx' hxμ'
      have e1 : x = c := (eq_newCell hcov hx hxμ).trans (eq_newCell hcov hc1 hc2).symm
      have e2 : x' = c' := (eq_newCell (covBy_of_edge he) hx' hxμ').trans
        (eq_newCell (covBy_of_edge he) hc1' hc2').symm
      rw [e1, e2]
      exact (ZMod.intCast_eq_intCast_iff _ _ _).2 hcong

end Alc

end KazhdanWenzl
