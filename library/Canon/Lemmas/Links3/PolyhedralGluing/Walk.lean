import Canon.Lemmas.Links3.PolyhedralGluing.Passes

/-!
# Walks along the boundary of a face in a gluing of polyhedra

* `Published3.PolyhedralGluing.iterate_nextPlace_of_le`,
  `Published3.PolyhedralGluing.iterate_nextPlace_of_eq`: the places on one side and on the next one.
* `Published3.PolyhedralGluing.Passes.not_passes`: a place is passed on one of two ways only.
-/

namespace Published3.PolyhedralGluing

variable {D : Type*} [Finite D] (G : PolyhedralGluing D) {count : D → ℕ}

/-- The places on the side of a given place. -/
theorem iterate_nextPlace_of_le (x : Place count) {k : ℕ} (h : x.2.1 + k ≤ count x.1) :
    ((G.nextPlace count)^[k] x).1 = x.1 ∧ ((G.nextPlace count)^[k] x).2.1 = x.2.1 + k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Function.iterate_succ_apply', nextPlace_of_lt G (by rw [h2, h1]; omega)]
    exact ⟨h1, congrArg (· + 1) h2⟩

/-- The places on the side after that of a given place. -/
theorem iterate_nextPlace_of_eq (x : Place count) {k m : ℕ} (h : m ≤ count (G.next x.1))
    (hk : x.2.1 + k = count x.1 + 1 + m) :
    ((G.nextPlace count)^[k] x).1 = G.next x.1 ∧ ((G.nextPlace count)^[k] x).2.1 = m := by
  have hx := x.2.2
  obtain ⟨h1, h2⟩ := G.iterate_nextPlace_of_le x (k := count x.1 - x.2.1) (by omega)
  have h3 : (G.nextPlace count)^[count x.1 - x.2.1 + 1] x = ⟨G.next x.1, 0⟩ := by
    rw [Function.iterate_succ_apply', nextPlace_of_eq G (by rw [h2, h1]; omega), h1]
  obtain rfl : k = m + (count x.1 - x.2.1 + 1) := by omega
  rw [Function.iterate_add_apply, h3]
  have h4 := G.iterate_nextPlace_of_le (count := count) ⟨G.next x.1, 0⟩ (k := m) (by simpa using h)
  exact ⟨h4.1, by simpa using h4.2⟩

variable {G} in
/-- On the boundary of a face a place is not passed on both ways between two other ones. -/
theorem Passes.not_passes {x y z : Place count} (h : G.Passes count x y z) :
    ¬ G.Passes count y x z := by
  rintro ⟨l, -, hl, hlx⟩
  obtain ⟨k, -, hk, hky⟩ := h
  obtain hkl | hkl := le_total k l
  · refine hlx (l - k) (Nat.sub_le _ _) ((G.nextPlace_injective.iterate k) ?_)
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hkl, hl, hk]
  · refine hky (k - l) (Nat.sub_le _ _) ((G.nextPlace_injective.iterate l) ?_)
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hkl, hl, hk]

end Published3.PolyhedralGluing
