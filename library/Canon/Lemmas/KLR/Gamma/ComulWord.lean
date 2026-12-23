import Canon.Lemmas.KLR.RestrictionWord
import Canon.Lemmas.KLR.RestrictionSequence

/-!
# The comultiplication `[Res]` on the class of a word, for a graph

For a graph `G` on `I` and a field `k`, a comultiplication `[Res]` of the Grothendieck ring
`K₀(R) = ⨁_ν K₀(R(ν))` of the algebras `R(ν)` of the graph has, on the class of a word
`i = i₁ ⋯ i_m` of vertices,

`[Res] [P_i] = ∑_s q ^ (-e_s) [P_{i|s}] ⊗ [P_{i|sᶜ}]`,

the sum over the markings `s` of the positions of the word, where `i|s` and `i|sᶜ` are the
subwords of the marked and of the unmarked letters and `e_s` is the sum of `i_a · i_b` over the
positions `a < b` with `a` unmarked and `b` marked: Propositions 2.18 and 2.19 of Khovanov and
Lauda for the module of a sequence, in the form of Lusztig's formula for `r` on a monomial
(`QuantumGroup.LusztigAlgebraB.comul_mk_word_ofFn`).
-/

universe u v

open scoped TensorProduct DirectSum

namespace KLRAlgebra

open QuantumGroup

variable {I : Type u} [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]

open Classical in
/-- The comultiplication `[Res]` on the class of a word `i` of vertices of a graph:
`[Res] [P_i] = ∑_s q ^ (-e_s) [P_{i|s}] ⊗ [P_{i|sᶜ}]` over the markings `s` of the positions. -/
theorem K0.IsComul.map_divClass_simpleWord
    {Δ : (⨁ ν, KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν))
      →ₗ[LaurentPolynomial ℤ]
      (⨁ ν, KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν))
        ⊗[LaurentPolynomial ℤ]
        (⨁ ν, KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν))}
    (hΔ : K0.IsComul (graphForm G) (graphDatum (k := k) G) Δ) {m : ℕ} (i : Fin m → I) :
    Δ (K0.divClass (graphForm G) (graphDatum (k := k) G) (simpleWord (List.ofFn i))) =
      ∑ s : Fin m → Bool,
        (LaurentPolynomial.T (-LusztigFree.splitPairing (graphCartanDatum G) i s) :
            LaurentPolynomial ℤ) •
          (K0.divClass (graphForm G) (graphDatum (k := k) G)
              (simpleWord (LusztigFree.subword i s true)) ⊗ₜ[LaurentPolynomial ℤ]
            K0.divClass (graphForm G) (graphDatum (k := k) G)
              (simpleWord (LusztigFree.subword i s false))) :=
  K0.IsComul.map_divClass_simpleWord_of (graphForm G) (graphDatum (k := k) G)
    (fun _ i s => -LusztigFree.splitPairing (graphCartanDatum G) i s)
    (fun _ _ u => exists_isRestrictionDecomposition_idem_graph G u) hΔ i

end KLRAlgebra
