import Canon.Lemmas.LMO.Respects

/-!
# The partner of a place in a Gauss code

In a Gauss code every letter stands at exactly two places, the two feet of a chord. So every
place has a partner, the other place with its letter, and the formula of Le, Murakami and Ohtsuki
for the map `ι_n` glues every leg of the elements `T_m^n` to another leg: on a Gauss code the
formula never takes its default value.

## Main results

* `LMO.partner_ne_of_isCode`: in a Gauss code the partner of a place is another place.
-/

namespace LMO

open ChordDiagram

/-- The number of places of a list that carry a given letter. -/
theorem length_filter_getElem_eq_count {L : List ℕ} {N : ℕ} (hN : L.length = N) (a : ℕ) :
    ((List.finRange N).filter (fun q : Fin N => L[(q : ℕ)]'(lt_of_lt_of_eq q.2 hN.symm) = a)).length = L.count a := by
  subst hN
  conv_rhs => rw [← List.map_getElem_finRange L]
  rw [List.count, List.countP_map, List.countP_eq_length_filter]
  congr 2

/-- A place whose letter stands at exactly two places has a partner, another place with the same
letter. -/
theorem partner_ne_of_length_filter {N : ℕ} (f : Fin N → ℕ) (p : Fin N)
    (h : ((List.finRange N).filter (fun q => f q = f p)).length = 2) : partner f p ≠ p := by
  have hnd : ((List.finRange N).filter (fun q => f q = f p)).Nodup :=
    (List.nodup_finRange N).filter _
  have hp : p ∈ (List.finRange N).filter (fun q => f q = f p) := by simp
  have h1 : ((List.finRange N).filter (fun q => q ≠ p ∧ f q = f p)).length = 1 := by
    have he : (List.finRange N).filter (fun q => q ≠ p ∧ f q = f p) =
        ((List.finRange N).filter (fun q => f q = f p)).erase p := by
      rw [hnd.erase_eq_filter, List.filter_filter]
      congr 1
      funext q
      rw [Bool.eq_iff_iff]
      simp [and_comm]
    rw [he, List.length_erase_of_mem hp, h]
  obtain ⟨q, hq⟩ := List.length_eq_one_iff.1 h1
  rw [partner_eq_of_filter f p q hq]
  have hq' : q ∈ (List.finRange N).filter (fun q => q ≠ p ∧ f q = f p) := by rw [hq]; simp
  rw [List.mem_filter, decide_eq_true_eq] at hq'
  exact hq'.2.1

/-- In a Gauss code every place has a partner: the other foot of its chord. -/
theorem partner_ne_of_isCode {k : ℕ} (w : Fin k → List ℕ) (h : IsCode w)
    (p : Fin (((List.ofFn w).map List.length).sum)) :
    partner (letters (List.ofFn w)) p ≠ p := by
  refine partner_ne_of_length_filter _ p ?_
  have hlen : (List.ofFn w).flatten.length = ((List.ofFn w).map List.length).sum :=
    List.length_flatten
  have hf : (fun q : Fin (((List.ofFn w).map List.length).sum) =>
      decide (letters (List.ofFn w) q = letters (List.ofFn w) p)) =
      fun q : Fin (((List.ofFn w).map List.length).sum) =>
        decide ((List.ofFn w).flatten[(q : ℕ)]'(lt_of_lt_of_eq q.2 hlen.symm) = letters (List.ofFn w) p) := by
    funext q
    rw [letters_eq_getElem]
  rw [hf, length_filter_getElem_eq_count hlen, List.count_flatten]
  have hmem : letters (List.ofFn w) p ∈ (List.ofFn w).flatten := by
    rw [letters_eq_getElem]
    exact List.getElem_mem _
  obtain ⟨u, hu, hau⟩ := List.mem_flatten.1 hmem
  obtain ⟨c, rfl⟩ := (List.mem_ofFn' w u).1 hu
  rw [← h c _ hau, List.map_ofFn, List.sum_ofFn]
  rfl

end LMO
