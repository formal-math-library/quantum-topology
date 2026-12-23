import Canon.Lemmas.KLR.SymmetricBasis
import Canon.Lemmas.KLR.NilHeckeDual

/-!
# The products `x^e τ_w 1_i` of `R(ν)` with the dots on the left

The flip `ψ` of the ring `R(ν)` reverses the products of crossings along words and fixes the
monomials in the dots, so it takes a product `τ_w x^e 1_i` to `1_i x^e τ_{w⁻¹}`. Applied to the
basis theorem for a symmetric matrix `Q` with nonzero entries off the diagonal this shows that
the products `x^e τ_{W v} 1_i` with the dots on the left, for any choice of reduced words `W v`
of the permutations `v` of the strands, are linearly independent and span the ring.

## Main results

* `KLRAlgebra.psi_tauWord`, `KLRAlgebra.psi_dotMonomial`: the flip on words of crossings and on
  monomials in the dots.
* `KLRAlgebra.idem_mul_tauWord`: `1_j τ_w = τ_w 1_{j ∘ w}`.
* `KLRAlgebra.linearIndependent_dotMonomial_mul_tauWord_mul_idem`: for reduced words with
  different permutations the products `x^e τ_w 1_i` are linearly independent.
* `KLRAlgebra.span_dotMonomial_mul_tauWord_mul_idem`: over a field, with dots of positive degree,
  the products `x^e τ_{W v} 1_i` span the ring.
-/

universe u v

open Garside.Perm (invCount)

namespace KLRAlgebra

section Word

/-- The transposition of two neighbouring positions is an involution. -/
theorem adjSwap_mul_self (m a : ℕ) : adjSwap m a * adjSwap m a = 1 := by
  unfold adjSwap
  split_ifs with h
  · exact Equiv.swap_mul_self _ _
  · exact one_mul 1

/-- The permutation of the reversed word is the inverse permutation. -/
theorem wordPerm_reverse (m : ℕ) (l : List ℕ) : wordPerm m l.reverse = (wordPerm m l)⁻¹ := by
  induction l with
  | nil => rw [List.reverse_nil, wordPerm_nil, inv_one]
  | cons a l ih =>
    rw [List.reverse_cons, wordPerm_append, ih, wordPerm_cons, wordPerm_cons, wordPerm_nil,
      mul_one, mul_inv_rev]
    congr 1
    exact eq_inv_of_mul_eq_one_left (adjSwap_mul_self m a)

end Word

section Flip

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν : Multiset I}

/-- The flip `ψ` fixes the sums of crossings `τ_a`. -/
theorem psi_tau (a : ℕ) : psi Q ν (tau Q ν a) = tau Q ν a := by
  by_cases h : a < Multiset.card ν - 1
  · rw [tau_of_lt Q h, psi_crossSum]
  · rw [tau_of_not_lt Q h, map_zero]

/-- The flip `ψ` reverses the products of crossings along words. -/
theorem psi_tauWord (l : List ℕ) : psi Q ν (tauWord Q l) = tauWord Q l.reverse := by
  induction l with
  | nil => rw [tauWord_nil, psi_one, List.reverse_nil, tauWord_nil]
  | cons a l ih =>
    rw [tauWord_cons, psi_mul, ih, psi_tau, List.reverse_cons, tauWord_append, tauWord_cons,
      tauWord_nil, mul_one]

/-- The flip `ψ` fixes the monomials in the dots. -/
theorem psi_dotMonomial (e : Fin (Multiset.card ν) →₀ ℕ) :
    psi Q ν (dotMonomial Q e) = dotMonomial Q e := by
  refine psi_list_prod_of_commute Q _ (fun x hx => ?_) fun x hx y hy => ?_
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
    rw [psi_pow, psi_dotSum]
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨b', -, rfl⟩ := List.mem_map.1 hy
    exact Commute.pow_pow (dotSum_comm Q b b') _ _

/-- A crossing of the strands `a`, `a + 1` takes the colours `j` above it to the colours
`j ∘ s_a` below it: `1_j τ_a = τ_a 1_{j ∘ s_a}`. -/
theorem idem_mul_tau_comp (a : ℕ) (j : Seq ν) :
    idem Q j * tau Q ν a = tau Q ν a * idem Q (j.comp (adjSwap (Multiset.card ν) a)) := by
  by_cases h : a < Multiset.card ν - 1
  · rw [tau_of_lt Q h, adjSwap_of_lt (by omega)]
    have h1 := crossSum_mul_idem_comm Q ⟨a, h⟩ (j.swap ⟨a, h⟩)
    rw [Seq.swap_swap] at h1
    exact h1.symm
  · rw [tau_of_not_lt Q h, mul_zero, zero_mul]

/-- The crossings along a word `w` take the colours `j` above them to the colours `j ∘ w`
below them: `1_j τ_w = τ_w 1_{j ∘ w}`. -/
theorem idem_mul_tauWord (l : List ℕ) (j : Seq ν) :
    idem Q j * tauWord Q l = tauWord Q l * idem Q (j.comp (wordPerm (Multiset.card ν) l)) := by
  induction l generalizing j with
  | nil => rw [tauWord_nil, mul_one, one_mul, wordPerm_nil, Seq.comp_one]
  | cons a l ih =>
    rw [tauWord_cons, ← mul_assoc, idem_mul_tau_comp, mul_assoc, ih, Seq.comp_comp,
      ← wordPerm_cons, mul_assoc]

/-- The flip `ψ` takes the product `τ_w x^e 1_i` to the product `x^e τ_{w⁻¹} 1_{i ∘ w⁻¹}` with
the dots on the left, along the reversed word. -/
theorem psi_tauWord_mul_dotMonomial_mul_idem (l : List ℕ) (e : Fin (Multiset.card ν) →₀ ℕ)
    (i : Seq ν) :
    psi Q ν (tauWord Q l * dotMonomial Q e * idem Q i) =
      dotMonomial Q e * tauWord Q l.reverse *
        idem Q (i.comp (wordPerm (Multiset.card ν) l.reverse)) := by
  rw [psi_mul, psi_mul, psi_idem, psi_dotMonomial, psi_tauWord, ← mul_assoc,
    idem_mul_dotMonomial_comm, mul_assoc, idem_mul_tauWord, ← mul_assoc]

end Flip

section Domain

variable {I : Type u} {k : Type v} [CommRing k] [IsDomain k]
  (Q : I → I → MvPolynomial (Fin 2) k)
  (hQ : ∀ c d, c ≠ d → Q c d ≠ 0 ∧ Q d c = MvPolynomial.rename (Equiv.swap 0 1) (Q c d))
  {ν : Multiset I}
include hQ

/-- **Independence with the dots on the left.** In the ring `R(ν)` of a symmetric matrix `Q` with
nonzero entries off the diagonal over a domain, for every family of reduced words with pairwise
different permutations the products `x^e τ_w 1_i` are linearly independent. -/
theorem linearIndependent_dotMonomial_mul_tauWord_mul_idem {ι : Type*} (l : ι → List ℕ)
    (hl : ∀ s, ∀ a ∈ l s, a + 1 < Multiset.card ν)
    (hred : ∀ s, invCount (wordPerm (Multiset.card ν) (l s)) = (l s).length)
    (hinj : Function.Injective fun s => wordPerm (Multiset.card ν) (l s)) :
    LinearIndependent k fun p : ι × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν =>
      dotMonomial Q p.2.1 * tauWord Q (l p.1) *
        idem Q p.2.2 := by
  have h1 := linearIndependent_tauWord_of_symm (k := k) (ν := ν) hQ
    (fun s => (l s).reverse) (fun s a ha => hl s a (List.mem_reverse.1 ha))
    (fun s => by rw [wordPerm_reverse, Garside.Perm.invCount_inv, hred, List.length_reverse])
    (fun s t h => hinj (by
      simp only [wordPerm_reverse, inv_inj] at h
      exact h))
  have h2 := h1.comp (fun p : ι × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν =>
    (p.1, p.2.1, p.2.2.comp (wordPerm (Multiset.card ν) (l p.1))⁻¹)) (by
      rintro ⟨s, e, i⟩ ⟨s', e', i'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, h3⟩ := h
      have h4 := congrArg (fun j : Seq ν => j.comp (wordPerm (Multiset.card ν) (l s))) h3
      simp only [Seq.comp_comp, inv_mul_cancel, Seq.comp_one] at h4
      rw [h4])
  have hker : LinearMap.ker (psi Q ν) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Function.LeftInverse.injective (psi_psi Q))
  have h3 := h2.map' (psi Q ν) hker
  have hfun : (fun p : ι × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν =>
      dotMonomial Q p.2.1 * tauWord Q (l p.1) *
        idem Q p.2.2) =
      ⇑(psi Q ν) ∘ ((fun p : ι × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν =>
        tauWord Q (l p.1).reverse * dotMonomial Q p.2.1 *
          idem Q p.2.2) ∘ fun p : ι × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν =>
        (p.1, p.2.1, p.2.2.comp (wordPerm (Multiset.card ν) (l p.1))⁻¹)) := by
    funext p
    simp only [Function.comp_apply]
    rw [psi_tauWord_mul_dotMonomial_mul_idem, List.reverse_reverse, Seq.comp_comp,
      inv_mul_cancel, Seq.comp_one]
  rw [hfun]
  exact h3

end Domain

section Field

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)] (hpos : ∀ i, 0 < c i i)
  (hQ : ∀ c d, c ≠ d → Q c d ≠ 0 ∧ Q d c = MvPolynomial.rename (Equiv.swap 0 1) (Q c d))
  {ν : Multiset I} {W : Equiv.Perm (Fin (Multiset.card ν)) → List ℕ}
include c hpos hQ

/-- Over a field, for every choice of a reduced word `W v` of each permutation `v` of the
strands the products `x^e τ_{W v} 1_i`, with the dots on the left, span the ring `R(ν)` of a
symmetric matrix `Q` with nonzero entries off the diagonal, the dots having positive degree. -/
theorem span_dotMonomial_mul_tauWord_mul_idem
    (hW : ∀ v, wordPerm (Multiset.card ν) (W v) = v)
    (hWred : ∀ v, (W v).length = invCount v) :
    Submodule.span k (Set.range fun p :
        Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν =>
      dotMonomial Q p.2.1 * tauWord Q (W p.1) *
        idem Q p.2.2) = ⊤ := by
  have hW' : ∀ v, wordPerm (Multiset.card ν) (W v⁻¹).reverse = v := fun v => by
    rw [wordPerm_reverse, hW, inv_inv]
  have hWred' : ∀ v, (W v⁻¹).reverse.length = invCount v := fun v => by
    rw [List.length_reverse, hWred, Garside.Perm.invCount_inv]
  rw [eq_top_iff]
  intro x _
  have hx : psi Q ν x ∈
      Submodule.span k (Set.range (basisOfSymm c hpos hQ hW' hWred')) := by
    rw [Module.Basis.span_eq]
    exact Submodule.mem_top
  have h2 := Submodule.mem_map_of_mem (f := psi Q ν) hx
  rw [psi_psi, Submodule.map_span] at h2
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
  refine ⟨(p.1⁻¹, p.2.1, p.2.2.comp (wordPerm (Multiset.card ν) (W p.1⁻¹))), ?_⟩
  simp only
  rw [basisOfSymm_apply, psi_tauWord_mul_dotMonomial_mul_idem,
    List.reverse_reverse]

end Field

end KLRAlgebra
