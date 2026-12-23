/-
The Drinfeld–Jimbo presentation of the Borel algebra.
-/
import Canon.Lemmas.GarsideBaxter.Loop.Antipode
import Canon.Lemmas.GarsideBaxter.Loop.SerreKill

/-!
# The presentation of the Borel algebra by the affine Serre relations

If every combination of normal words that kills the finite-dimensional type 1 modules lies
componentwise in the radical, and the letters satisfy the affine Serre relations, then the
relations between normal words are exactly the radical and these modules separate the Borel
algebra.

## Main statements

* `GarsideBaxter.Borel.hasRadicalKernel_of_qSerre`, `GarsideBaxter.Borel.separates_of_qSerre`.
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter.Borel

open Transfer Presentation

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {hC : C.IsFiniteType} {hind : C.IsIndecomposable}
  {p : {p : List I × I // IsHighestRootPath C p.1 p.2}}
  (hdet : ∀ x : (I → ℤ) →₀ List (Option I) →₀ ℂ,
    (∀ V : TypeOneModule C q,
      V.loopEnd (normalEval (nodeLetter p) (torus C q) x : QuantumLoop C q) = 0) →
    ∀ μ, x μ ∈ Words.radical q (Loop.affineDatum hC hind))
  (hserre : ∀ a b, a ≠ b → qSerre ℂ (q ^ (Loop.affineDatum hC hind).d a)
    ((Loop.affineDatum hC hind).serreExp a b) (nodeLetter (q := q) p a) (nodeLetter p b) = 0)
  (hq : ¬ IsOfFinOrder q)

include hdet hserre hq

/-- The relations between normal words are componentwise the radical. -/
theorem hasRadicalKernel_of_qSerre : HasRadicalKernel (q := q) (Loop.affineDatum hC hind) p where
  mem_radical x hx := hdet x fun V => by simp [hx]
  eval_eq_zero _ hs := eval_eq_zero_of_qSerre
    (fun n hn h => hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩)) hserre hs

/-- The finite-dimensional type 1 modules separate the Borel algebra. -/
theorem separates_of_qSerre (hpath : PathsProportional C q) : TypeOneSeparates C q := by
  intro b hb
  obtain ⟨x, rfl⟩ := (isWeightPair_node p).normalEval_surjective (adjoin_node_eq_top hpath p) b
  exact normalEval_eq_zero (hasRadicalKernel_of_qSerre hdet hserre hq).eval_eq_zero (hdet x hb)

end GarsideBaxter.Borel
