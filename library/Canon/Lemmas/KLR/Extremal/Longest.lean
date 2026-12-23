import Canon.Lemmas.KLR.Extremal.Prefixes
import Canon.Lemmas.RootSystem.LongestRotation

/-!
# The divided powers of a longest word

For a longest word the cyclotomic quotient of the quiver Hecke algebra is a matrix ring: all
diagrams factor through the idempotent of the divided powers, between two copies of which there is a
line.

## Main definitions

* `KLR.Extremal.through`: the sums of elements that factor through a given one.

## Main results

* `KLR.Extremal.one_mem_through_sup`: all diagrams factor through the idempotent.
* `KLR.Extremal.isLine_of_isExtremalIdem`: the line.
-/

open scoped TensorProduct

namespace KLR.Extremal

open KLRAlgebra FurtherNotions.Webster QuantumGroup KLR.CupCap FloerLinks.Webster
open FurtherTheory.Webster (IsExtremalIdem exists_exchange_of_isExtremalIdem)
open KacMoody (wordIdem)

section Through

variable {R : Type*} [Ring R] (e : R)

/-- The sums of elements that factor through a given one. -/
def through : Ideal R := Ideal.span (Set.range fun b => e * b)

instance : (through e).IsTwoSided where
  mul_mem_of_left {x} c hx := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      exact Ideal.subset_span ⟨b * c, (mul_assoc _ _ _).symm⟩
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ a hx

instance (J : Ideal R) [J.IsTwoSided] : (through e ⊔ J).IsTwoSided where
  mul_mem_of_left {x} c hx := by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [add_mul]
    exact Submodule.add_mem_sup (Ideal.mul_mem_right c _ hy) (Ideal.mul_mem_right c _ hz)

/-- The element itself. -/
theorem mem_through : e ∈ through e := Ideal.subset_span ⟨1, mul_one e⟩

variable {e} in
/-- The elements that factor through `e` are finite sums. -/
theorem exists_sum_eq_of_mem_through {x : R} (hx : x ∈ through e) :
    ∃ (n : ℕ) (a b : Fin n → R), ∑ j, a j * e * b j = x := by
  obtain ⟨n, a, c, rfl⟩ := (Submodule.mem_span_set' (s := Set.range fun b => e * b)).1 hx
  choose b hb using fun j => (c j).2
  exact ⟨n, a, b, Finset.sum_congr rfl fun j _ => by rw [← hb, smul_eq_mul, mul_assoc]⟩

end Through

variable {I k : Type*} [Field k] {C : CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  [hQ : Fact (IsParameterPolynomials C Q)] {n : I → ℕ} {ν : Multiset I}

variable (C) in
include hQ in
/-- If all monomials of some letters are multiples of one of them, its word reaches all diagrams. -/
theorem one_mem_of_forall_eq_smul {J : Ideal (KLRAlgebra Q ν)} [J.IsTwoSided]
    (hJ : cycIdeal Q n ν ≤ J) {L₀ : List I} (h₀ : wordIdem Q ν L₀ ∈ J)
    (h : ∀ L : List I, (L : Multiset I) = ν →
      ∃ r : RatFunc ℚ, monomialVector C n L = r • monomialVector C n L₀) : 1 ∈ J := by
  obtain ⟨ℓ, hℓ⟩ := exists_functional_wordIdem C hJ
  rw [← sum_idem]
  refine Ideal.sum_mem _ fun s _ => ?_
  obtain ⟨r, hr⟩ := h _ s.coe_ofFn
  rw [← KacMoody.wordIdem_ofFn, ← hℓ, hr, map_smul, (hℓ L₀).2 h₀, smul_zero]

variable [Fintype I] [DecidableEq I] {w : List I} (hw : C.IsLongestWord w)
  (hν : (letters (extremalSequence C w fun j => (n j : ℤ)) : Multiset I) = ν)
  {e : KLRAlgebra Q ν} (he : IsExtremalIdem C n w e)
include hw hν he hQ

/-- **All diagrams factor through the idempotent** of a longest word, up to the cyclotomic ideal. -/
theorem one_mem_through_sup : 1 ∈ through e ⊔ cycIdeal Q n ν := by
  obtain ⟨s, hs, ι, _, _, a, b, δ, h1, -, h2, -⟩ := he.2.2
  refine one_mem_of_forall_eq_smul C le_sup_right
    (L₀ := letters (extremalSequence C w fun j => (n j : ℤ))) ?_ fun L hL => ?_
  · rw [← hs, KacMoody.wordIdem_ofFn, ← h2]
    refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (Ideal.mem_sup_left ?_)
    rw [← (h1 j).2.2.1]
    exact Ideal.mul_mem_left _ _ (mem_through e)
  · obtain ⟨r, hr⟩ := exists_monomialVector_eq_smul C n
      (CartanDatum.IsLongestWord.isFiniteType C hw) hw (L := L) (by
        rw [hL, ← hν, FoamCat.Webster.content_eq_divContent, coe_letters])
    refine ⟨r * (divFactorial C (extremalSequence C w fun j => (n j : ℤ)))⁻¹, ?_⟩
    rw [monomialVector_letters_extremalSequence, hr, smul_smul,
      inv_mul_cancel_right₀ (divFactorial_ne_zero C _)]

/-- **Between two copies of the idempotent** of a longest word there is a line, up to the cyclotomic
ideal. -/
theorem isLine_of_isExtremalIdem : IsLine (cycIdeal Q n ν) e := fun x => by
  obtain ⟨e₀, he₀, hline, -⟩ := exists_isExtremalIdem (Q := Q) (n := n)
    (CartanDatum.IsLongestWord.isFiniteType C hw) hw.1 hν
  have := finite_quotient_cycIdeal C (Q := Q) (ν := ν) n
  let φ : KLRAlgebra Q ν →ₙₐ[k] KLRAlgebra Q ν ⧸ cycIdeal Q n ν :=
    Ideal.Quotient.mkₐ k (cycIdeal Q n ν)
  have h0 : ∀ x, φ x = 0 ↔ x ∈ cycIdeal Q n ν := fun x => Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨r, -, r', -, h1, -, -, h2, -, h3⟩ := exists_exchange_of_isExtremalIdem hQ.out
    (φ := φ) ((finite_degree C Q n ν).subset fun d ⟨x, hx, h⟩ => ⟨x, hx, fun h1 => h ((h0 x).2 h1)⟩)
      (fun i L => (h0 _).2 (wordIdem_replicate_append_mem_cycIdeal i L)) hw hw he₀ he
  obtain ⟨c, hc⟩ := hline (r * x * r')
  refine ⟨c, (h0 _).1 ?_⟩
  have h4 := (h0 _).2 hc
  rw [map_sub, map_smul, map_mul, map_mul, map_mul, map_mul, ← mul_assoc, ← mul_assoc, h1,
    mul_assoc, h2, sub_eq_zero] at h4
  rw [map_sub, map_smul, map_mul, map_mul, ← h3, sub_eq_zero]
  calc φ r' * φ r * φ x * (φ r' * φ r) = φ r' * (φ r * φ x * φ r') * φ r := by simp only [mul_assoc]
    _ = c • (φ r' * φ r) := by rw [h4, mul_smul_comm, h2, smul_mul_assoc]

end KLR.Extremal
