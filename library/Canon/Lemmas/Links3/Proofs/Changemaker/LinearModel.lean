import Canon.Lemmas.Links3.Proofs.Changemaker.IntersectionGraph

/-!
# Identifications with a sum of linear lattices

Some proofs identify the orthogonal complement of an integer vector with a sum of linear lattices
that is presented on the positions `0, …, N`.  A numbering of the generators turns such an
identification into an official one, by `Published3.Links.IntersectionGraph.toOfficial`.  Every
official identification is obtained in this way.

## Main result

* `Published3.Links.LinearModel.exists_toOfficial_eq`.
-/

open Function Matrix

namespace Published3.Links.LinearModel

open Greene LinearIntervals

/-- The generators of a sum of linear lattices can be placed on positions with gaps between the
summands. -/
theorem exists_data {m : ℕ} {r : Fin m → ℕ} {a : (k : Fin m) → Fin (r k) → ℤ}
    (ha : ∀ k i, 2 ≤ a k i) : ∃ (D : LinearLatticeData) (p : (Σ k, Fin (r k)) → ℕ),
      IsNumbering D p ∧ ∀ s, (D.excess (p s) : ℤ) + 2 = a s.1 s.2 := by
  -- the generators of the summand `k` are placed after the position `N * k`
  let N := 2 + ∑ k, r k
  let p (s : Σ k, Fin (r k)) : ℕ := N * s.1 + (1 + s.2)
  have hN (s : Σ k, Fin (r k)) : 2 + (s.2 : ℕ) < N :=
    Nat.add_lt_add_left (s.2.2.trans_le (Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ s.1))) 2
  have key {k l x y : ℕ} (hx : x < N) (hy : y < N) (h : N * k + x = N * l + y) :
      k = l ∧ x = y := by
    have h1 := (Nat.div_mod_unique (x.zero_le.trans_lt hx)).2 ⟨add_comm x (N * k), hx⟩
    have h2 := (Nat.div_mod_unique (x.zero_le.trans_lt hx)).2 ⟨add_comm y (N * l), hy⟩
    exact ⟨h1.1.symm.trans (h ▸ h2.1), h1.2.symm.trans (h ▸ h2.2)⟩
  have hp : Injective p := fun ⟨k, i⟩ ⟨l, j⟩ h => by
    have h1 := hN ⟨k, i⟩
    have h2 := hN ⟨l, j⟩
    obtain ⟨h3, h4⟩ := key (by omega) (by omega) h
    obtain rfl : k = l := Fin.ext h3
    obtain rfl : i = j := Fin.ext (Nat.add_left_cancel h4)
    rfl
  have hlen (s : Σ k, Fin (r k)) : p s < N * m := by
    have h1 := hN s
    have h2 : N * s.1 + N ≤ N * m := Nat.mul_le_mul_left N s.1.2
    simp only [p]
    omega
  let D : LinearLatticeData :=
    { length := N * m
      excess := extend p (fun s => (a s.1 s.2 - 2).toNat) 0
      gap := fun j => j ∉ Set.range p
      gap_zero := by
        rintro ⟨s, hs⟩
        simp only [p] at hs
        omega
      gap_length := fun ⟨s, hs⟩ => (hlen s).ne hs }
  refine ⟨D, p, ⟨hp, fun j => ⟨fun ⟨s, hs⟩ => ⟨not_not.2 ⟨s, hs⟩, hs ▸ hlen s⟩, fun h =>
    not_not.1 h.1⟩, fun s t => ?_⟩, fun s => ?_⟩
  · have h1 := hN s
    have h2 := hN t
    constructor
    · intro h
      obtain ⟨h3, h4⟩ := key (k := s.1) (l := t.1) (x := 2 + s.2) (y := 1 + t.2) h1 (by omega)
        (by simp only [p] at h; omega)
      exact ⟨Fin.ext h3, by omega⟩
    · rintro ⟨h3, h4⟩
      simp only [p, h3]
      omega
  · have h1 := ha s.1 s.2
    simp only [D]
    rw [hp.extend_apply]
    omega

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- Every official identification of the orthogonal complement of `σ` with a sum of linear lattices
comes from an identification of the proofs. -/
theorem exists_toOfficial_eq (M' : Published3.LinearModel (perp σ)) :
    ∃ (M : Greene.LinearModel σ) (p : (Σ k, Fin (M'.rank k)) → ℕ) (hp : IsNumbering M.data p),
      IntersectionGraph.toOfficial M hp = M' := by
  obtain ⟨m, r, a, ha, e, he⟩ := M'
  obtain ⟨D, p, hp, hD⟩ := exists_data ha
  obtain rfl : (fun k i => (D.excess (p ⟨k, i⟩) : ℤ) + 2) = a :=
    funext fun k => funext fun i => hD ⟨k, i⟩
  let c := LinearLattice.coordEquiv D hp.injective hp.mem_range_iff
  refine ⟨⟨D, e.trans c, fun x y => (LinearLattice.form_coordEquiv hp.injective hp.mem_range_iff hD
    hp.succ_eq_iff _ _).trans (he x y)⟩, p, hp, ?_⟩
  have h : (e.trans c).trans c.symm = e := LinearEquiv.ext fun x => c.symm_apply_apply _
  rw [IntersectionGraph.toOfficial]
  congr

end Published3.Links.LinearModel
