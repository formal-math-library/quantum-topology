/-
The PBW basis of the positive part of one component.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.PositivePart.Basis
import Canon.Published3.Algebra.PBWBasis

/-!
# The PBW basis of the positive part of one component

For a braiding of finite Cartan type at a root of unity the free algebra modulo the Serre elements
has a basis of monomials in root vectors.  These are the official ordered monomials, and they are a
PBW basis without bounds on the exponents.  The proofs compare two monomials by their heights and
then by the exponent of the first root vector that differs, the official degree of De Concini and
Kac takes the last one instead.  So the order of the proofs is the official one for the root vectors
listed from the last to the first.

## Main results

* `Published3.Links.PositivePart.monomial_eq_orderedMonomial`
* `Published3.Links.PositivePart.isPBWBasis_rootVector`
* `Published3.Links.PositivePart.order_lt_order_iff`
-/

noncomputable section

open GarsideBaxter.FiniteGeneration.Pointed

namespace Published3.Links.PositivePart

/-- An ordered monomial in a finite list of elements is the product of the list of powers. -/
theorem orderedMonomial_eq_prod {A : Type*} [Monoid A] {n : ℕ} (x : Fin n → A) (a : Fin n → ℕ) :
    orderedMonomial x a = (List.ofFn fun i => x i ^ a i).prod := by
  have h : (Finset.univ : Finset (Fin n)).sort = List.finRange n :=
    List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) (List.pairwise_le_finRange n)
      (Multiset.coe_eq_coe.1 (Finset.sort_eq _ _))
  rw [orderedMonomial, h, List.ofFn_eq_map]

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι] (P : PositiveDatum k ι)

/-- **Monomials.**  The monomials of the proofs are the ordered monomials in the root vectors. -/
theorem monomial_eq_orderedMonomial (e : Fin P.w.length → ℕ) :
    P.monomial e = orderedMonomial P.rootVector e :=
  (orderedMonomial_eq_prod _ _).symm

/-- **The basis.**  The root vectors give a PBW basis with all powers, and the basis of the proofs
consists of its ordered monomials. -/
theorem isPBWBasis_rootVector :
    IsPBWBasis k (fun r => P.proj (P.rootVector r)) ⊤ ∧
      ∀ e, P.basis e = orderedMonomial (fun r => P.proj (P.rootVector r)) e := by
  have h (e) : P.basis e = orderedMonomial (fun r => P.proj (P.rootVector r)) e := by
    rw [P.basis_apply, orderedMonomial_eq_prod, PositiveDatum.monomial, map_list_prod,
      List.map_ofFn]
    simp [Function.comp_def]
  refine ⟨⟨P.basis.reindex (Equiv.subtypeUnivEquiv fun a i => ENat.natCast_lt_top _).symm,
    fun a => ?_⟩, h⟩
  rw [Module.Basis.reindex_apply]
  exact h a

/-- The height of an exponent is the sum of the heights of the roots. -/
theorem dckHeight_eq (e : Fin P.w.length → ℕ) :
    QuantumGroup.Uq.dckHeight P.C P.w (0, 0, e) =
      ((∑ r, e r * ∑ i, P.rootDegree r i : ℕ) : ℤ) := by
  have h (r) : QuantumGroup.Uq.height (P.C.wordRoot P.w r) = ∑ i, (P.rootDegree r i : ℤ) := by
    simp only [P.cast_rootDegree]
    exact Finsupp.sum_fintype _ _ fun _ => rfl
  change QuantumGroup.Uq.height (P.C.wordWeight P.w 0) +
    QuantumGroup.Uq.height (P.C.wordWeight P.w e) = _
  rw [map_zero, map_zero, zero_add, QuantumGroup.CartanDatum.wordWeight_apply, map_sum]
  push_cast
  exact Finset.sum_congr rfl fun r _ => by rw [map_nsmul, h, nsmul_eq_mul]

open OrderDual in
/-- **The order.**  The order of the proofs on the exponents is that of the official degrees when
the root vectors are listed from the last to the first. -/
theorem order_lt_order_iff (e e' : Fin P.w.length → ℕ) :
    P.order e < P.order e' ↔
      deConciniKacDegree (fun r : (Fin P.w.length)ᵒᵈ => ∑ i, P.rootDegree (ofDual r) i)
          (e ∘ ofDual) <
        deConciniKacDegree (fun r => ∑ i, P.rootDegree (ofDual r) i) (e' ∘ ofDual) := by
  refine Prod.Lex.toLex_lt_toLex.trans (Iff.trans ?_ Prod.Lex.toLex_lt_toLex.symm)
  rw [dckHeight_eq, dckHeight_eq, Nat.cast_lt, Nat.cast_inj]
  refine or_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun r => and_congr ?_ Nat.cast_lt))
  exact forall₂_congr fun _ _ => Nat.cast_inj

end Published3.Links.PositivePart

end
