import Canon.Lemmas.BMW.ContentSequence
import Canon.Lemmas.Links2.ContentFamily

/-!
# Families of content vectors

The proofs on modules of a Hecke algebra use rules for the sequences of contents that occur in such
a module, `BMW.ContentSystem`.  They say that these sequences are an official family of content
vectors.

## Main results

* `Published2.Links.ContentFamily.contentSystem_iff`
-/

namespace Published2.Links.ContentFamily

variable {m : ℕ}

/-- The first entries of a sequence in which two neighbours are exchanged. -/
theorem restrict_comp_swap (c : ℕ → ℤ) {i j : Fin m} (hij : (i : ℕ) + 1 = j) :
    (fun k : Fin m => (c ∘ Equiv.swap (i : ℕ) (i + 1)) k) =
      (fun k : Fin m => c k) ∘ Equiv.swap i j := by
  funext k
  rw [Function.comp_apply, Function.comp_apply, hij, Equiv.swap_apply_def, Equiv.swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs <;> rfl

/-- **Families of content vectors.**  The rules of the proofs hold for the first `m` entries of the
sequences in a set exactly when this set is an official family of content vectors. -/
theorem contentSystem_iff (S : Set (Fin m → ℤ)) :
    BMW.ContentSystem m (fun c => (fun i : Fin m => c i) ∈ S) ↔ IsContentFamily S := by
  constructor
  · intro h
    have hext (a : Fin m → ℤ) : ∃ c : ℕ → ℤ, a = fun i : Fin m => c i :=
      ⟨fun i => if hi : i < m then a ⟨i, hi⟩ else 0, funext fun i => by simp⟩
    have hne : ∀ c : ℕ → ℤ, (fun i : Fin m => c i) ∈ S → ∀ i, i + 1 < m → c i ≠ c (i + 1) :=
      fun c hc i hi he => by
        have h1 := h.addable i (by omega) c hc
        have h2 := h.addable (i + 1) hi c hc
        rw [← he] at h2
        exact h1.not_again h2
    refine isContentFamily_of_local (fun a ha i hi => ?_) (fun a ha i j hij => ?_)
      (fun a ha i j k hij hjk he hik => ?_) (fun a ha i j hij h1 h2 => ?_) <;>
        obtain ⟨c, rfl⟩ := hext a
    · have := h.first ha (by have := i.2; omega)
      simpa [hi] using this
    · have := hne c ha i (by have := j.2; omega)
      rwa [hij] at this
    · obtain ⟨i, hi⟩ := i
      obtain ⟨j, hj⟩ := j
      obtain ⟨k, hk⟩ := k
      obtain rfl : i + 1 = j := hij
      obtain rfl : i + 1 + 1 = k := hjk
      have hik : c i = c (i + 1 + 1) := hik
      have he : c (i + 1) = c i + 1 ∨ c i = c (i + 1) + 1 := he
      obtain ⟨h1, h2⟩ := h.addable i hi c ha
      obtain ⟨h3, h4⟩ := h.addable (i + 1 + 1) hk c ha
      rw [← hik] at h3 h4
      simp only [BMW.tally] at h3 h4
      rcases he with he | he
      · rw [he] at h3
        split_ifs at h1 h3 <;> omega
      · rw [eq_sub_of_add_eq he.symm] at h4
        split_ifs at h2 h4 <;> omega
    · have := hne c ha i (by have := j.2; omega)
      rw [← restrict_comp_swap c hij]
      refine h.exchange ha (by have := j.2; omega) ?_
      rw [le_abs]
      simp only [← hij] at h1 h2
      omega
  · intro h
    refine ⟨fun {c} hc hm => (h.isContentVector _ hc).first_eq_zero ⟨0, hm⟩ rfl,
      fun {c} hc hm =>
        ((h.isContentVector _ hc).ne_next (i := ⟨0, by omega⟩) (j := ⟨1, hm⟩) rfl).symm,
      fun {c i} hc hi h1 => ?_, fun {c i} hc hi h1 _ => ?_, fun {c i} hc hi h1 _ => ?_⟩
    · rw [restrict_comp_swap c (i := ⟨i, by omega⟩) (j := ⟨i + 1, hi⟩) rfl]
      rw [le_abs] at h1
      refine h.swap_mem _ hc _ _ rfl ?_ ?_ <;> simp only <;> omega
    · exact absurd h1
        ((h.isContentVector _ hc).ne_next (i := ⟨i + 1, by omega⟩) (j := ⟨i + 2, hi⟩) rfl)
    · exact absurd h1
        ((h.isContentVector _ hc).ne_next_next (i := ⟨i, by omega⟩) (k := ⟨i + 2, hi⟩) rfl)

end Published2.Links.ContentFamily
