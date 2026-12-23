/-
Products of weights sorted by the sum of two degrees.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Weighted pairs sorted by a sum of degrees

Two types with non-negative degrees and finitely many elements in each degree, where the other is
not empty, have finitely many pairs of one total degree, and the products of weights over them sum
to the Cauchy product of the sums in each degree.

## Main results

* `FloerTheory.TriangleLevels.finsum_mul_eq_sum_fibres`: the Cauchy product.
-/

namespace FloerTheory.TriangleLevels

variable {A B R : Type*} [CommRing R]

/-- The pairs of total degree `n` are finitely many, and the sum of the products of their weights
is the Cauchy product of the sums over the degrees. -/
theorem finsum_mul_eq_sum_fibres {P : A → ℤ → Prop} {Q : B → ℤ → Prop}
    (hP : ∀ a, ∃! k, P a k) (hQ : ∀ b, ∃! k, Q b k) (hP₀ : ∀ a k, P a k → 0 ≤ k)
    (hQ₀ : ∀ b k, Q b k → 0 ≤ k) (hPf : Nonempty B → ∀ k, Finite {a // P a k})
    (hQf : Nonempty A → ∀ k, Finite {b // Q b k})
    {S : A × B → Prop} {n : ℤ} (hS : ∀ a b k m, P a k → Q b m → (S (a, b) ↔ k + m = n))
    (wA : A → R) (wB : B → R) :
    Finite {t // S t} ∧ ∑ᶠ t : {t // S t}, wA t.1.1 * wB t.1.2 =
      ∑ k ∈ Finset.Icc 0 n, (∑ᶠ a : {a // P a k}, wA a.1) * ∑ᶠ b : {b // Q b (n - k)}, wB b.1 := by
  classical
  rcases isEmpty_or_nonempty (A × B) with hAB | ⟨⟨a₀, b₀⟩⟩
  · refine ⟨inferInstance, (finsum_of_isEmpty _).trans (Finset.sum_eq_zero fun k _ => ?_).symm⟩
    rcases isEmpty_prod.1 hAB with h | h
    · rw [finsum_of_isEmpty, zero_mul]
    · rw [finsum_of_isEmpty (α := {b // Q b (n - k)}), mul_zero]
  have := hPf ⟨b₀⟩
  have := hQf ⟨a₀⟩
  let f : (Σ k : ↥(Finset.Icc (0 : ℤ) n), {a // P a k.1} × {b // Q b (n - k.1)}) → {t // S t} :=
    fun s => ⟨(s.2.1.1, s.2.2.1), (hS _ _ _ _ s.2.1.2 s.2.2.2).2 (add_sub_cancel _ _)⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨k, hk⟩, ⟨a, ha⟩, b, hb⟩ ⟨⟨k', hk'⟩, ⟨a', ha'⟩, b', hb'⟩ e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val e)
      obtain rfl : k = k' := (hP a).unique ha ha'
      rfl
    · rintro ⟨⟨a, b⟩, ht⟩
      obtain ⟨k, hk, -⟩ := hP a
      obtain ⟨m, hm, -⟩ := hQ b
      have e := (hS a b k m hk hm).1 ht
      have := hP₀ a k hk
      have := hQ₀ b m hm
      exact ⟨⟨⟨k, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩, ⟨a, hk⟩, b,
        by rwa [show n - k = m by omega]⟩, rfl⟩
  have hfin : Finite {t // S t} := Finite.of_surjective f hf.2
  refine ⟨hfin, ?_⟩
  have := fun k => Fintype.ofFinite {a // P a k}
  have := fun k => Fintype.ofFinite {b // Q b k}
  rw [← finsum_comp_equiv (Equiv.ofBijective f hf), finsum_eq_sum_of_fintype, Fintype.sum_sigma,
    ← Finset.sum_coe_sort (Finset.Icc (0 : ℤ) n)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul_sum, Fintype.sum_prod_type]
  rfl

/-- A sum over a subtype of a sigma type, sorted by the first part. -/
theorem finsum_subtype_sigma {ι : Type*} [Fintype ι] {F : ι → Type*} (S : (Σ i, F i) → Prop)
    [∀ i, Finite {f : F i // S ⟨i, f⟩}] (w : (Σ i, F i) → R) :
    Finite {t // S t} ∧
      ∑ᶠ t : {t // S t}, w t.1 = ∑ i, ∑ᶠ f : {f : F i // S ⟨i, f⟩}, w ⟨i, f.1⟩ := by
  classical
  let e : (Σ i, {f : F i // S ⟨i, f⟩}) ≃ {t // S t} :=
    { toFun := fun t => ⟨⟨t.1, t.2.1⟩, t.2.2⟩
      invFun := fun t => ⟨t.1.1, t.1.2, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨Finite.of_equiv _ e, ?_⟩
  have := fun i => Fintype.ofFinite {f : F i // S ⟨i, f⟩}
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (finsum_eq_sum_of_fintype _).symm

/-- A sum over a subtype of a sum type, sorted by the side. -/
theorem finsum_subtype_sum {C D : Type*} (S : C ⊕ D → Prop) [Finite {c // S (.inl c)}]
    [Finite {c // S (.inr c)}] (w : C ⊕ D → R) :
    Finite {t // S t} ∧ ∑ᶠ t : {t // S t}, w t.1 =
      (∑ᶠ c : {c // S (.inl c)}, w (.inl c.1)) + ∑ᶠ c : {c // S (.inr c)}, w (.inr c.1) := by
  classical
  let e : {c // S (.inl c)} ⊕ {c // S (.inr c)} ≃ {t // S t} := Equiv.subtypeSum.symm
  refine ⟨Finite.of_equiv _ e, ?_⟩
  have := Fintype.ofFinite {c // S (.inl c)}
  have := Fintype.ofFinite {c // S (.inr c)}
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, Fintype.sum_sum_type,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  rfl

end FloerTheory.TriangleLevels
