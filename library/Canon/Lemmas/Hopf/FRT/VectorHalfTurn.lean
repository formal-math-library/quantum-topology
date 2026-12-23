/-
The half turn and the diagonal symmetries of a vector braiding datum.
-/
import Canon.Lemmas.BMW.ExteriorTop
import Canon.Lemmas.YangBaxter.VectorRep

/-!
# The half turn of a vector braiding datum

The braiding, the cup and the cap of a datum of a vector representation are unchanged by the half
turn, which reverses the order of the factors and replaces each index by the opposite one, and the
braiding commutes with `ν ⊗ ν` for a diagonal `ν` with `ν a * ν a'` constant. So both operations
keep the functions of words that kill the relations of the quantum exterior algebra. Whether a
function kills them depends on the parameters and the braiding alone.

## Main results

* `BMW.IsVector.X_rev`, `BMW.IsVector.C_rev`, `BMW.IsVector.D_rev`.
* `BMW.IsVector.killsRelations_halfTurn`, `BMW.IsVector.killsRelations_mul_prod`.
* `BMW.IsVector.isExteriorBounded`, `BMW.IsVector.exists_topForm`.
-/

open Finset YangBaxter

universe u

namespace BMW

variable {k : Type u} [Field k] {ε : ℤˣ} {N : ℕ} {q : k} {d : Datum k k (Fin N)}
  (h : IsVector ε N q d)
include h

/-- The braiding is invariant under the half turn. -/
theorem IsVector.X_rev (c e a b : Fin N) : d.X e.rev c.rev b.rev a.rev = d.X c e a b := by
  simp only [h.X_eq, vectorBraiding, Fin.rev_rev, Fin.rev_inj, Prod.mk.injEq, Fin.rev_lt_rev]
  congr 1
  · congr 1
    · by_cases hp : c = b ∧ e = a
      · obtain ⟨rfl, rfl⟩ := hp
        simp only [and_self, if_true]
        grind [Fin.rev_rev]
      · rw [if_neg hp, if_neg fun hp' => hp ⟨hp'.2, hp'.1⟩]
    · by_cases hp : (c = a ∧ e = b) ∧ a < b
      · rw [if_pos hp, if_pos ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩]
      · rw [if_neg hp, if_neg fun hp' => hp ⟨⟨hp'.1.2, hp'.1.1⟩, hp'.2⟩]
  · by_cases hp : b = a.rev ∧ c = e.rev ∧ a < e
    · obtain ⟨rfl, rfl, hlt⟩ := hp
      simp only [Fin.rev_rev, true_and, if_pos hlt, if_pos (Fin.rev_lt_rev.2 hlt)]
    · rw [if_neg hp, if_neg]
      rintro ⟨h1, h2, h3⟩
      refine hp ⟨h1.symm, h2.symm, ?_⟩
      rw [← h1, ← h2] at h3
      exact Fin.rev_lt_rev.1 h3

/-- The cup is invariant under the half turn. -/
theorem IsVector.C_rev (c e : Fin N) : d.C e.rev c.rev = d.C c e := by
  simp only [h.C_eq, Fin.rev_rev]
  by_cases hp : c = e.rev
  · subst hp
    simp
  · rw [if_neg hp, if_neg fun hp' => hp hp'.symm]

/-- The cap is invariant under the half turn. -/
theorem IsVector.D_rev (a b : Fin N) : d.D b.rev a.rev = d.D a b := by
  simp only [h.D_eq, Fin.rev_rev]
  by_cases hp : b = a.rev
  · subst hp
    simp
  · rw [if_neg hp, if_neg fun hp' => hp hp'.symm]

/-- The half turn keeps the functions that kill the relations. -/
theorem IsVector.killsRelations_halfTurn {m : ℕ} {g : List (Fin N) → k}
    (hg : d.KillsRelations m g) : d.KillsRelations m fun w => g (w.reverse.map Fin.rev) := by
  intro x y hxy u v
  have hr : ∀ i j, d.relCoeff u v i j = d.relCoeff v.rev u.rev j.rev i.rev := fun i j => by
    simp only [Datum.relCoeff, h.X_rev, Fin.rev_inj, and_comm]
  rw [Finset.sum_comm]
  simp only [hr, List.reverse_append, List.reverse_cons, List.map_append, List.map_cons,
    List.map_nil, List.append_assoc, List.singleton_append]
  have := hg (y.reverse.map Fin.rev) (x.reverse.map Fin.rev) (by simp; omega) v.rev u.rev
  refine Eq.trans ?_ this
  exact Fintype.sum_equiv Fin.revPerm _ _ fun j => Fintype.sum_equiv Fin.revPerm _ _ fun i => rfl

/-- A diagonal with constant products of opposite entries commutes with the braiding. -/
theorem IsVector.X_mul_diag {ν : Fin N → k} {c₀ : k} (hν : ∀ a, ν a * ν a.rev = c₀)
    (c e a b : Fin N) : ν c * ν e * d.X c e a b = ν a * ν b * d.X c e a b := by
  by_cases h1 : c = b ∧ e = a
  · rw [h1.1, h1.2, mul_comm (ν b)]
  by_cases h2 : c = a ∧ e = b
  · rw [h2.1, h2.2]
  by_cases h3 : b = a.rev ∧ c = e.rev
  · rw [h3.1, h3.2, hν, mul_comm (ν e.rev), hν]
  · have hX : d.X c e a b = 0 := by
      rw [h.X_eq, vectorBraiding, if_neg (by simpa using h1),
        if_neg (fun hh => h2 (by simpa using hh.1)), if_neg (fun hh => h3 ⟨hh.1, hh.2.1⟩)]
      ring
    simp [hX]

/-- Multiplication by such a diagonal keeps the functions that kill the relations. -/
theorem IsVector.killsRelations_mul_prod {ν : Fin N → k} {c₀ : k}
    (hν : ∀ a, ν a * ν a.rev = c₀) {m : ℕ} {g : List (Fin N) → k} (hg : d.KillsRelations m g) :
    d.KillsRelations m fun w => (w.map ν).prod * g w := by
  intro x y hxy u v
  have hr : ∀ i j, ν i * ν j * d.relCoeff u v i j = ν u * ν v * d.relCoeff u v i j := fun i j => by
    simp only [Datum.relCoeff, mul_add, h.X_mul_diag hν, mul_ite, mul_zero]
    split_ifs with hp
    · rw [hp.1, hp.2]
    · rfl
  calc ∑ i, ∑ j, d.relCoeff u v i j * (((x ++ i :: j :: y).map ν).prod * g (x ++ i :: j :: y))
      = (x.map ν).prod * (y.map ν).prod * (ν u * ν v) *
          ∑ i, ∑ j, d.relCoeff u v i j * g (x ++ i :: j :: y) := by
        simp only [Finset.mul_sum, List.map_append, List.map_cons, List.prod_append,
          List.prod_cons]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        linear_combination ((x.map ν).prod * (y.map ν).prod * g (x ++ i :: j :: y)) * hr i j
    _ = 0 := by rw [hg x y hxy u v, mul_zero]

omit h in
/-- Killing the relations depends only on the parameter and the braiding. -/
theorem Datum.KillsRelations.congr {d' : Datum k k (Fin N)} (hq : d'.q = d.q) (hX : d'.X = d.X)
    {m : ℕ} {g : List (Fin N) → k} (hg : d.KillsRelations m g) : d'.KillsRelations m g := by
  intro x y hxy u v
  simpa [Datum.relCoeff, hq, hX] using hg x y hxy u v

/-- The braiding and the parameter of another datum of the same formulas. -/
theorem IsVector.X_q_eq {d' : Datum k k (Fin N)} (h' : IsVector ε N q d') :
    d'.q = d.q ∧ d'.X = d.X :=
  ⟨h'.q_eq.trans h.q_eq.symm, by funext c e a b; rw [h.X_eq, h'.X_eq]⟩

/-- The exterior algebra of a vector datum is bounded by the number of letters. -/
theorem IsVector.isExteriorBounded (hε : ε = 1 ∨ 2 ∣ N) (hq' : q + q⁻¹ ≠ 0) :
    d.IsExteriorBounded N := by
  have hq : q ≠ 0 := h.q_eq ▸ d.hq
  have hz : q ^ 2 - 1 ≠ 0 := h.q_eq ▸ d.hz
  have key : ∀ d' : Datum k k (Fin N), IsVector ε N q d' → d'.IsExteriorBounded N →
      d.IsExteriorBounded N := fun d' h' hb => by
    obtain ⟨e1, e2⟩ := h.X_q_eq h'
    exact ⟨fun hm g hg w hw => hb.eq_zero hm g (hg.congr e1 e2) w hw,
      fun g g' hg hg' => hb.proportional g g' (hg.congr e1 e2) (hg'.congr e1 e2)⟩
  rcases Int.units_eq_one_or ε with h1 | h1
  · subst h1
    exact key _ (orthDatum_isVector k q hq hz N) (orthDatum_isExteriorBounded k q hq hz hq' N)
  · subst h1
    obtain ⟨r, rfl⟩ := hε.resolve_left (by decide)
    exact key _ (sympDatum_isVector k q hq hz r) (sympDatum_isExteriorBounded k q hq hz hq' r)

/-- In the orthogonal series some nonzero function of length `N` kills the relations. -/
theorem IsVector.exists_topForm (hε : ε = 1) :
    ∃ g, d.KillsRelations N g ∧ ∃ w : List (Fin N), w.length = N ∧ g w ≠ 0 := by
  subst hε
  have hq : q ≠ 0 := h.q_eq ▸ d.hq
  have hz : q ^ 2 - 1 ≠ 0 := h.q_eq ▸ d.hz
  obtain ⟨g, hg, hne⟩ := orthDatum_exists_topForm k q hq hz N
  obtain ⟨e1, e2⟩ := (orthDatum_isVector k q hq hz N).X_q_eq h
  exact ⟨g, hg.congr e1 e2, hne⟩

end BMW
