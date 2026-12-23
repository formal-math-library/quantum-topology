import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finsupp.Multiset
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Polynomial relations between the entries of a matrix of rank one

Every polynomial relation between the products `s i * t j` of indeterminates follows from the
relations that the `2 × 2` minors of the matrix of these products vanish.

## Main results

* `Published3.Links.CommutingPair.prod_map_eq_of_minors`: products of entries.
* `Published3.Links.CommutingPair.aeval_eq_zero_of_minors`: polynomials in the entries.
-/

open MvPolynomial

namespace Published3.Links.CommutingPair

variable {ι κ : Type*}

/-- Let the `2 × 2` minors of the matrix `z` vanish. Then two products of entries of `z` are equal
if they have the same rows and the same columns, each with multiplicity. -/
theorem prod_map_eq_of_minors {R : Type*} [CommMonoid R] {z : ι → κ → R}
    (hz : ∀ i i' j j', z i j * z i' j' = z i j' * z i' j) (u v : Multiset (ι × κ))
    (h₁ : u.map Prod.fst = v.map Prod.fst) (h₂ : u.map Prod.snd = v.map Prod.snd) :
    (u.map fun x => z x.1 x.2).prod = (v.map fun x => z x.1 x.2).prod := by
  induction u using Multiset.induction_on generalizing v with
  | empty => rw [Multiset.map_eq_zero.1 h₁.symm]
  | cons x u ih =>
    obtain ⟨i, j⟩ := x
    simp only [Multiset.map_cons] at h₁ h₂
    obtain ⟨⟨i₁, j'⟩, hj', hi₁⟩ := Multiset.mem_map.1 (h₁ ▸ Multiset.mem_cons_self i _)
    obtain ⟨⟨i', j₁⟩, hi', hj₁⟩ := Multiset.mem_map.1 (h₂ ▸ Multiset.mem_cons_self j _)
    obtain rfl : i₁ = i := hi₁
    obtain rfl : j₁ = j := hj₁
    obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem hj'
    rcases Multiset.mem_cons.1 hi' with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp only [Multiset.map_cons, Multiset.cons_inj_right] at h₁ h₂
      simp only [Multiset.map_cons, Multiset.prod_cons, ih v h₁ h₂]
    · obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem h
      simp only [Multiset.map_cons, Multiset.cons_inj_right] at h₁ h₂
      rw [Multiset.cons_swap, Multiset.cons_inj_right] at h₂
      have := ih ((i', j') ::ₘ v) (by simpa using h₁) (by simpa using h₂)
      simp only [Multiset.map_cons, Multiset.prod_cons] at this ⊢
      rw [this, ← mul_assoc, ← mul_assoc, hz]

/-- The value of a monomial as a product over the multiset of its indeterminates. -/
theorem aeval_monomial_one {k σ R : Type*} [CommRing k] [CommRing R] [Algebra k R] (g : σ → R)
    (u : σ →₀ ℕ) : aeval g (monomial u (1 : k)) = (u.toMultiset.map g).prod := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add])]

/-- Let the `2 × 2` minors of the matrix `z` vanish. Then a polynomial that vanishes at the products
`s i * t j` of indeterminates vanishes at the entries of `z`. -/
theorem aeval_eq_zero_of_minors {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {z : ι → κ → R} (hz : ∀ i i' j j', z i j * z i' j' = z i j' * z i' j)
    {f : MvPolynomial (ι × κ) k}
    (hf : aeval (fun x : ι × κ => (X (Sum.inl x.1) * X (Sum.inr x.2) : MvPolynomial (ι ⊕ κ) k)) f =
      0) : aeval (fun x : ι × κ => z x.1 x.2) f = 0 := by
  classical
  let e (u : ι × κ →₀ ℕ) : ι ⊕ κ →₀ ℕ := Multiset.toFinsupp
    (u.toMultiset.map (Sum.inl ∘ Prod.fst) + u.toMultiset.map (Sum.inr ∘ Prod.snd))
  let ψ : MvPolynomial (ι ⊕ κ) k →ₗ[k] R := (basisMonomials (ι ⊕ κ) k).constr k fun w =>
    if h : ∃ u, e u = w then (h.choose.toMultiset.map fun x => z x.1 x.2).prod else 0
  have he (u v : ι × κ →₀ ℕ) (h : e u = e v) : (u.toMultiset.map fun x => z x.1 x.2).prod =
      (v.toMultiset.map fun x => z x.1 x.2).prod := by
    have h1 (m : Multiset (ι × κ)) : Multiset.filterMap Sum.getLeft?
        (m.map (Sum.inl ∘ Prod.fst) + m.map (Sum.inr ∘ Prod.snd)) = m.map Prod.fst := by
      rw [Multiset.filterMap_add, Multiset.filterMap_map, Multiset.filterMap_map,
        ← Multiset.filterMap_eq_map]
      exact add_eq_left.2 (m.induction_on rfl fun _ _ h =>
        (Multiset.filterMap_cons_none _ _ rfl).trans h)
    have h2 (m : Multiset (ι × κ)) : Multiset.filterMap Sum.getRight?
        (m.map (Sum.inl ∘ Prod.fst) + m.map (Sum.inr ∘ Prod.snd)) = m.map Prod.snd := by
      rw [Multiset.filterMap_add, Multiset.filterMap_map, Multiset.filterMap_map,
        ← Multiset.filterMap_eq_map]
      exact add_eq_right.2 (m.induction_on rfl fun _ _ h =>
        (Multiset.filterMap_cons_none _ _ rfl).trans h)
    have h3 := Multiset.toFinsupp.injective h
    refine prod_map_eq_of_minors hz _ _ ?_ ?_
    · rw [← h1, h3, h1]
    · rw [← h2, h3, h2]
  have h : ψ ∘ₗ (aeval fun x : ι × κ =>
      (X (Sum.inl x.1) * X (Sum.inr x.2) : MvPolynomial (ι ⊕ κ) k)).toLinearMap =
        (aeval fun x : ι × κ => z x.1 x.2).toLinearMap := by
    refine (basisMonomials (ι × κ) k).ext fun u => ?_
    simp only [coe_basisMonomials, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      aeval_monomial_one]
    have h1 : (u.toMultiset.map fun x : ι × κ =>
        (X (Sum.inl x.1) * X (Sum.inr x.2) : MvPolynomial (ι ⊕ κ) k)).prod = monomial (e u) 1 := by
      have h2 := aeval_monomial_one (k := k) (X : ι ⊕ κ → MvPolynomial (ι ⊕ κ) k) (e u)
      rw [aeval_X_left_apply] at h2
      rw [h2, Multiset.prod_map_mul]
      simp [e]
    rw [h1]
    have h2 : ψ (monomial (e u) 1) = _ := (basisMonomials (ι ⊕ κ) k).constr_basis k _ (e u)
    rw [h2, dif_pos ⟨u, rfl⟩]
    exact he _ _ (Exists.choose_spec (p := fun v => e v = e u) ⟨u, rfl⟩)
  have h3 := congrArg (fun t : MvPolynomial (ι × κ) k →ₗ[k] R => t f) h
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hf, map_zero] at h3
  exact h3.symm

end Published3.Links.CommutingPair
