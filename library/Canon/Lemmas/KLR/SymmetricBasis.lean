/-
The basis theorem for the algebras `R(ν)` of a symmetric matrix `Q`.
-/
import Canon.Lemmas.KLR.BasisGraded
import Canon.Lemmas.KLR.FlipVertical
import Canon.Lemmas.KLR.PermWord
import Canon.Lemmas.KLR.Positivity.FactorRep
import Mathlib.SetTheory.Cardinal.Order

/-!
# The basis theorem for a symmetric matrix `Q`

Let `Q` be a matrix of polynomials in two variables with `Q c d ≠ 0` and
`Q d c (u, v) = Q c d (v, u)` for `c ≠ d`. Putting the whole of `Q c d` on one of the two ways in
which strands of colours `c` and `d` cross, as chosen by a well-ordering of the colours, gives
nonzero factors of `Q`, and the polynomial representation of these factors has the shape
required by `KLRAlgebra.basisOfReducedWords`. So over a domain the products `τ_w x^e 1_i` along
reduced words with different permutations are linearly independent in `R(ν)`, and over a field
with dots of positive degree they span for every choice of reduced words (Khovanov–Lauda I,
Theorem 2.5; Rouquier).

## Main results

* `KLRAlgebra.isFactorisation_symmetricFactor`: the factors.
* `KLRAlgebra.exists_factorRep_cross_apply`: the shape of a crossing in the representation of
  nonzero factors.
* `KLRAlgebra.linearIndependent_tauWord_of_symm`: independence.
* `KLRAlgebra.basisOfSymm`: the basis for any reduced words.
-/

universe u v

open MvPolynomial

open Garside.Perm (invCount)

namespace KLRAlgebra

variable {I : Type u} {k : Type v}

section Factor

variable [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

open Classical in
/-- The factors of a symmetric matrix `Q`: `Q d c` on the pairs `(c, d)` with `d` before `c` in a
well-ordering of the colours, and `1` on the others. -/
noncomputable def symmetricFactor (c d : I) : MvPolynomial (Fin 2) k :=
  if WellOrderingRel d c then Q d c else 1

/-- The factors of a symmetric matrix factor it. -/
theorem isFactorisation_symmetricFactor
    (hQ : ∀ c d, c ≠ d → Q c d ≠ 0 ∧ Q d c = rename (Equiv.swap 0 1) (Q c d)) :
    IsFactorisation Q (symmetricFactor Q) := by
  intro c d h
  unfold symmetricFactor
  rcases trichotomous_of WellOrderingRel c d with hcd | hcd | hcd
  · rw [if_pos hcd, if_neg (asymm hcd), map_one, mul_one]
  · exact absurd hcd h
  · rw [if_neg (asymm hcd), if_pos hcd, one_mul, ← (hQ d c (Ne.symm h)).2]

/-- The factors of a symmetric matrix with nonzero entries off the diagonal are nonzero. -/
theorem symmetricFactor_ne_zero [Nontrivial k]
    (hQ : ∀ c d, c ≠ d → Q c d ≠ 0 ∧ Q d c = rename (Equiv.swap 0 1) (Q c d)) (c d : I)
    (h : c ≠ d) : symmetricFactor Q c d ≠ 0 := by
  unfold symmetricFactor
  split_ifs
  · exact (hQ d c (Ne.symm h)).1
  · exact one_ne_zero

variable {Q} {F : I → I → MvPolynomial (Fin 2) k}

/-- A nonzero factor stays nonzero at two different variables. -/
theorem crossFactor_ne_zero {σ : Type*} {c d : I} (h : F c d ≠ 0) {p q : σ} (hpq : p ≠ q) :
    crossFactor F c d (X p) (X q) ≠ (0 : MvPolynomial σ k) := by
  have hinj : Function.Injective ![p, q] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all
  have h' : crossFactor F c d (X p) (X q) = rename ![p, q] (F c d) := by
    have e : (aeval ![X p, X q] : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial σ k) =
        rename ![p, q] :=
      algHom_ext fun x => by fin_cases x <;> simp
    rw [crossFactor, e]
  rw [h']
  exact fun h0 => h (rename_injective _ hinj (h0.trans (map_zero _).symm))

variable [IsDomain k] {ν : Multiset I}

/-- In the representation of nonzero factors a crossing takes `f` to a multiple of the exchanged
`f` plus, for equal colours, a multiple of `f`, over the difference of the two variables. -/
theorem exists_factorRep_cross_apply (hF : IsFactorisation Q F)
    (hne : ∀ c d, c ≠ d → F c d ≠ 0) (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    ∃ α β : MvPolynomial (Fin (Multiset.card ν)) k, α ≠ 0 ∧ (i.swap a ≠ i → β = 0) ∧ ∀ f,
      (X (lo a) - X (hi a)) * factorRep hF (cross Q a i) f (i.swap a) =
        α * rename (Equiv.swap (lo a) (hi a)) (f i) + β * f i := by
  classical
  have hX : (X (lo a) - X (hi a) : MvPolynomial (Fin (Multiset.card ν)) k) ≠ 0 :=
    sub_ne_zero.2 fun h => lo_ne_hi a (X_injective h)
  by_cases hc : i (lo a) = i (hi a)
  · refine ⟨-1, 1, neg_ne_zero.2 one_ne_zero, fun h => absurd (Seq.swap_eq_self hc) h,
      fun f => ?_⟩
    rw [factorRep_cross_apply, Pi.single_eq_same, factorCrossOp, hc, factorOp_self,
      Soergel.demazure_spec]
    ring
  · refine ⟨(X (lo a) - X (hi a)) *
      crossFactor F (i (lo a)) (i (hi a)) (X (lo a)) (X (hi a)), 0,
      mul_ne_zero hX (crossFactor_ne_zero (hne _ _ hc) (lo_ne_hi a)), fun _ => rfl,
      fun f => ?_⟩
    rw [factorRep_cross_apply, Pi.single_eq_same, factorCrossOp, factorOp_of_ne _ hc]
    ring

omit [IsDomain k] in
/-- The dots of a strand multiply every summand by its variable. -/
theorem factorRep_dotSum_apply (hF : IsFactorisation Q F) (b : Fin (Multiset.card ν))
    (f : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) (j : Seq ν) :
    factorRep hF (dotSum Q b) f j = X b * f j := by
  classical
  rw [dotSum, map_sum, LinearMap.sum_apply, Finset.sum_apply,
    Finset.sum_eq_single j (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ j) h)]
  · rw [factorRep_dot_apply, Pi.single_eq_same]
  · rw [factorRep_dot_apply, Pi.single_eq_of_ne hi.symm]

end Factor

/-- The matrix of a graph is symmetric with nonzero entries off the diagonal. -/
theorem graphDatum_ne_zero_and_symm [CommRing k] [Nontrivial k] (G : SimpleGraph I) (c d : I)
    (h : c ≠ d) : graphDatum (k := k) G c d ≠ 0 ∧
      graphDatum (k := k) G d c = rename (Equiv.swap 0 1) (graphDatum G c d) := by
  refine ⟨?_, graphDatum_rename_swap G c d⟩
  classical
  by_cases hG : G.Adj c d
  · intro h0
    have h1 := congrArg (coeff (Finsupp.single 0 1)) h0
    simp [graphDatum, h, hG, coeff_X', Finsupp.single_left_inj] at h1
  · simp [graphDatum, h, hG]

section Basis

variable {ν : Multiset I}

/-- **Independence.** For a symmetric matrix `Q` with nonzero entries off the diagonal over a
domain the products `τ_w x^e 1_i` along reduced words with different permutations are linearly
independent. -/
theorem linearIndependent_tauWord_of_symm [CommRing k] [IsDomain k]
    {Q : I → I → MvPolynomial (Fin 2) k}
    (hQ : ∀ c d, c ≠ d → Q c d ≠ 0 ∧ Q d c = rename (Equiv.swap 0 1) (Q c d))
    {ι : Type*} (l : ι → List ℕ) (hl : ∀ s, ∀ a ∈ l s, a + 1 < Multiset.card ν)
    (hred : ∀ s, invCount (wordPerm (Multiset.card ν) (l s)) = (l s).length)
    (hinj : Function.Injective fun s => wordPerm (Multiset.card ν) (l s)) :
    LinearIndependent k fun p : ι × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν =>
      tauWord Q (l p.1) * dotMonomial Q p.2.1 * idem Q p.2.2 := by
  classical
  exact linearIndependent_tauWord_mul_dotMonomial_mul_idem Q
    (factorRep (isFactorisation_symmetricFactor Q hQ))
    (fun i f => by rw [factorRep_idem_apply, Pi.single_eq_same])
    (fun i f j h => by rw [factorRep_idem_apply, Pi.single_eq_of_ne h])
    (factorRep_dotSum_apply _)
    (exists_factorRep_cross_apply _ (symmetricFactor_ne_zero Q hQ)) l hl hred hinj

open Classical in
/-- **The basis theorem** for a symmetric matrix `Q` with nonzero entries off the diagonal over a
field, the dots having positive degree: for every choice of a reduced word `W v` of each
permutation the products `τ_{W v} x^e 1_i` are a basis of `R(ν)`. -/
noncomputable def basisOfSymm [Field k] {Q : I → I → MvPolynomial (Fin 2) k} (c : I → I → ℤ)
    [Fact (IsHomogeneous c Q)] (hpos : ∀ i, 0 < c i i)
    (hQ : ∀ c d, c ≠ d → Q c d ≠ 0 ∧ Q d c = rename (Equiv.swap 0 1) (Q c d))
    {W : Equiv.Perm (Fin (Multiset.card ν)) → List ℕ}
    (hW : ∀ v, wordPerm (Multiset.card ν) (W v) = v)
    (hWred : ∀ v, (W v).length = invCount v) :
    Module.Basis (Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν) k
      (KLRAlgebra Q ν) :=
  basisOfReducedWords Q c (factorRep (isFactorisation_symmetricFactor Q hQ)) (fun i _ => hpos i)
    (fun i f => by rw [factorRep_idem_apply, Pi.single_eq_same])
    (fun i f j h => by rw [factorRep_idem_apply, Pi.single_eq_of_ne h])
    (factorRep_dotSum_apply _)
    (exists_factorRep_cross_apply _ (symmetricFactor_ne_zero Q hQ)) hW hWred

/-- The basis takes `(v, e, i)` to `τ_{W v} x^e 1_i`. -/
@[simp]
theorem basisOfSymm_apply [Field k] {Q : I → I → MvPolynomial (Fin 2) k} (c : I → I → ℤ)
    [Fact (IsHomogeneous c Q)] (hpos : ∀ i, 0 < c i i)
    (hQ : ∀ c d, c ≠ d → Q c d ≠ 0 ∧ Q d c = rename (Equiv.swap 0 1) (Q c d))
    {W : Equiv.Perm (Fin (Multiset.card ν)) → List ℕ}
    (hW : ∀ v, wordPerm (Multiset.card ν) (W v) = v)
    (hWred : ∀ v, (W v).length = invCount v)
    (p : Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν) :
    basisOfSymm c hpos hQ hW hWred p = tauWord Q (W p.1) * dotMonomial Q p.2.1 * idem Q p.2.2 :=
  basisOfReducedWords_apply _ _ _ _ _ _ _ _ hW hWred p

end Basis

end KLRAlgebra
