import Canon.Lemmas.FloerLinks.Webster.CupCapClass

/-!
# What the values of cups and caps on projectives have to satisfy

The value of the reflected bimodule of a coevaluation at the projective module of a triple `s`
below, cut by a triple `t` above, is to be the pairing of the map of the cap at the vector of `s`
with `t`, and, up to the shift of the cup, the pairing of the map of the cup at the vector of `t`
with `s`.

## Main definitions

* `FloerLinks.Webster.IsGramFunctional`: the pairing with a triple.
* `FloerLinks.Webster.IsCupValue`: the values at a triple above have the class of the cup.
* `FloerLinks.Webster.IsCapValue`: they are the pairings of the map of the cap with it.
-/

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  (col : Colouring C hC hN S.q w)

/-- A functional on the completed module that takes the vectors of triples to their graded
dimensions with the triple `s`, those with other black strands to zero. -/
structure IsGramFunctional {n : ℕ} (r : Fin n → (I → ℕ) × Bool) {ν : Multiset I}
    (s : StendhalTriple (labels C w r) ν) (Φ : Completion col r →ₗ[QSeries] QSeries) : Prop where
  same : ∀ t : StendhalTriple (labels C w r) ν,
    Φ ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) =
      gram C Q D (labels C w r) s t
  other : ∀ μ, μ ≠ ν → ∀ t : StendhalTriple (labels C w r) μ,
    Φ ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) = 0

variable [NeZero D] {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
  (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) (ν : Multiset I)
  [Module.Finite k (RestrictScalars k
    (TensorProductAlgebra Q (labels C w r) (ν + capContent C w (labels C w r) j))
    (capBimodule C Q D w (labels C w r) j ν).carrier)]
  (t : StendhalTriple (labels C w (r ∘ gapSkip j)) ν)

/-- The value of the reflected bimodule at the projective module of `s`, cut by `t`. -/
noncomputable abbrev capValue
    (s : StendhalTriple (labels C w r) (ν + capContent C w (labels C w r) j)) : QSeries :=
  pieceSeries t ((tensorWith (capBimodule C Q D w (labels C w r) j ν)).obj (projObj C Q D s))

/-- The values at `t` have the class of the map of the cup at the vector of `t`, divided by the
factor of the shift. -/
def IsCupValue : Prop :=
  ∃ b : StendhalTriple (labels C w r) (ν + capContent C w (labels C w r) j) → QSeries,
    (∀ s, capValue Q D r j ν t s = ∑ u, b u * gram C Q D (labels C w r) u s) ∧
      ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] rtHom col (.cup r j h (.nil _))
          (projectiveVector col (r ∘ gapSkip j) t) : Completion col r) =
        ∑ u, ((algebraMap ℤ[T;T⁻¹] QSeries (cupFactor C D w (labels C w r j.castSucc)) * b u)
          ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r u : Completion col r)

/-- The values at `t` are the pairings of the map of the cap with `t`. -/
def IsCapValue : Prop :=
  ∀ Φ, IsGramFunctional Q D col (r ∘ gapSkip j) t Φ → ∀ s,
    capValue Q D r j ν t s =
      Φ ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] rtHom col (.cap r j h (.nil _))
        (projectiveVector col r s) : Completion col (r ∘ gapSkip j))

end FloerLinks.Webster
