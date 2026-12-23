/-
Centres pass to weighted blow-ups.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Centre

/-!
# Chains on a weighted blow-up

On the weighted blow-up of a centre `(y₁, w₁), …, (y_k, w_k)` there are a function `s` and functions
`y_i'` with `y_i = s ^ (N w_i) y_i'`.  A function `g` of weight `c` is there divisible by
`s ^ (N c)`, and the quotients of the members of a weighted set have the `y_i'` as a chain with the
same weights.  Where the `y_i'` do not all vanish, this makes the set less singular than it was.

## Main results

* `FurtherNotions.WeightFiltration.IsChain.blowUp`
-/

namespace FurtherNotions.WeightFiltration

variable {A R : Type*} [CommRing A] [Algebra ℚ A] [CommRing R] [Algebra ℚ R]

/-- A derivation that kills `s` is compatible with division by powers of `s`. -/
theorem pow_mul_derivation_eq {s x : R} {n : ℕ} (δ : Derivation ℚ R R) (hs : δ s = 0) :
    δ (s ^ n * x) = s ^ n * δ x := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, hs]
  simp

/-- **Chains on a weighted blow-up.**  Let the functions on the blow-up `R` of `A` be such that a
derivation of `A`, times the power `s ^ (N w)`, extends to `R` when it lowers the weights of the
members of `L` by at most `w`.  If `l` is a chain of `E`, then the quotients by `s ^ (N w)` of the
members of `l` of weight `w` are a chain of the quotients by `s ^ (N c)` of the members of `E` of
weight `c`. -/
theorem IsChain.blowUp (φ : A →+* R) {s : R} (hs : s ∈ nonZeroDivisors R) {N : ℕ}
    {L : List (A × ℚ)}
    (lift : ∀ (D : Derivation ℚ A A) (w : ℚ) (r : ℕ), (r : ℚ) = N * w →
      (∀ p ∈ L, D p.1 = 0 ∨ p.2 ≤ w) →
        ∃ δ : Derivation ℚ R R, δ s = 0 ∧ ∀ a, δ (φ a) = s ^ r * φ (D a))
    {P : List A} {E : Set (ℚ × A)} {l : List (A × ℚ)} (h : IsChain P E l)
    (hL : ∀ p ∈ L, p.1 ∈ P ∨ p ∈ l) {P' : List R} {E' : Set (ℚ × R)} {l' : List (R × ℚ)}
    (hP : ∀ y' ∈ P', ∃ y ∈ P, ∃ r : ℕ, s ^ r * y' = φ y)
    (hE : ∀ p ∈ E, ∃ (n : ℕ) (x : R), (n : ℚ) = N * p.1 ∧ s ^ n * x = φ p.2 ∧ (p.1, x) ∈ E')
    (hl : List.Forall₂ (fun p' p => p'.2 = p.2 ∧
      ∃ r : ℕ, (r : ℚ) = N * p.2 ∧ s ^ r * p'.1 = φ p.1) l' l) :
    IsChain P' E' l' := by
  have hcancel : ∀ (n : ℕ) {x y : R}, s ^ n * x = s ^ n * y → x = y := fun n x y hxy =>
    (mul_cancel_left_mem_nonZeroDivisors (pow_mem hs n)).1 hxy
  induction h generalizing P' E' l' with
  | nil =>
    rw [List.forall₂_nil_right_iff] at hl
    subst hl
    exact .nil
  | @cons P E y w l hw hy hD hlw _ ih =>
    obtain ⟨⟨Y, w'⟩, l'', ⟨hw', r, hr, hY⟩, hl'', rfl⟩ := List.forall₂_cons_right_iff.1 hl
    dsimp only at hw' hr hY
    subst hw'
    have hdrop : ∀ D : Derivation ℚ A A, (∀ z ∈ P, D z = 0) → ∀ p ∈ L, D p.1 = 0 ∨ p.2 ≤ w' :=
      fun D hD p hp => by
        rcases hL p hp with h | h
        · exact .inl (hD _ h)
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inr le_rfl
          · exact .inr (hlw p h)
    have hkill : ∀ (D : Derivation ℚ A A) (δ : Derivation ℚ R R) (r : ℕ), (∀ z ∈ P, D z = 0) →
        δ s = 0 → (∀ a, δ (φ a) = s ^ r * φ (D a)) → ∀ z ∈ P', δ z = 0 := by
      intro D δ r hD hδ hδ' z hz
      obtain ⟨y, hy, n, hn⟩ := hP z hz
      refine hcancel n ?_
      rw [← pow_mul_derivation_eq δ hδ, hn, hδ', hD y hy, map_zero, mul_zero, mul_zero]
    -- the derivatives on the blow-up
    have key : ∀ {c : ℚ} {g : A}, derived P w' E c g →
        ∃ (n : ℕ) (x : R), (n : ℚ) = N * c ∧ s ^ n * x = φ g ∧ derived P' w' E' c x := by
      intro c g hg
      induction hg with
      | of h =>
        obtain ⟨n, x, hn, hx, hx'⟩ := hE _ h
        exact ⟨n, x, hn, hx, .of hx'⟩
      | @deriv c g D hD hc _ ih =>
        obtain ⟨n, x, hn, hx, hx'⟩ := ih
        obtain ⟨δ, hδ, hδ'⟩ := lift D w' r hr (hdrop D hD)
        have hrn : r ≤ n := by
          have : (r : ℚ) ≤ n := by
            rw [hr, hn]
            exact mul_le_mul_of_nonneg_left hc.le (Nat.cast_nonneg N)
          exact_mod_cast this
        refine ⟨n - r, δ x, by rw [Nat.cast_sub hrn, hn, hr, mul_sub], hcancel r ?_,
          .deriv δ (hkill D δ r hD hδ hδ') hc hx'⟩
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hrn, ← pow_mul_derivation_eq δ hδ, hx, hδ']
    refine .cons hw ?_ ?_ ?_ (ih (fun p hp => ?_) ?_ ?_ hl'')
    · obtain ⟨n, x, hn, hx, hx'⟩ := key hy
      have hnr : n = r := by exact_mod_cast hn.trans hr.symm
      subst hnr
      rwa [hcancel n (hY.trans hx.symm)]
    · obtain ⟨D, hD, hDy⟩ := hD
      obtain ⟨δ, hδ, hδ'⟩ := lift D w' r hr (hdrop D hD)
      refine ⟨δ, hkill D δ r hD hδ hδ', hcancel r ?_⟩
      rw [← pow_mul_derivation_eq δ hδ, hY, hδ', hDy, map_one]
    · intro q hq
      obtain ⟨p, hp, hpq, -⟩ : ∃ p ∈ l, q.2 = p.2 ∧ True := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
        have hi' : i < l.length := hl''.length_eq ▸ hi
        exact ⟨l[i], List.getElem_mem hi', (List.forall₂_iff_get.1 hl'' |>.2 i hi hi').1, trivial⟩
      exact hpq ▸ hlw p hp
    · rcases hL p hp with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inl List.mem_cons_self
        · exact .inr h
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨y, List.mem_cons_self, r, hY⟩
      · obtain ⟨y', hy', h⟩ := hP z hz
        exact ⟨y', List.mem_cons_of_mem _ hy', h⟩
    · rintro ⟨c, g⟩ hg
      exact key hg

end FurtherNotions.WeightFiltration
