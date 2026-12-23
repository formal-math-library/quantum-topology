import Canon.Lemmas.FloerAnalysis.GLUA.Spliced
import Canon.Published2.Pregluing

/-!
# The spliced section

In the proofs of the gluing theorem two zeros of class `W^{1,p}` are moved apart by the time `T`,
cut off and added, `FloerAnalysis.GLUA.splicedSection`.  The zeros are recorded by their values and
their two first derivatives.  The values of the result are the official pregluing
`Published2.Pregluing.preglue` of the values of the two zeros, with the times `-T` and `T`, and its
derivatives are those of the pregluing by the product rule.

## Main results

* `Published2.Links.FloerAnalysis.splicedSection_eq_preglue`: the values and the derivatives.
* `Published2.Links.FloerAnalysis.hasDerivAt_preglue`: the product rule for the official pregluing.
-/

open MeasureTheory
open scoped ENNReal

namespace Published2.Links.FloerAnalysis

open _root_.FloerAnalysis.GLUA

/-- The time derivative of a pregluing: the pregluing of the derivatives, and that of the sections
with the derivatives of the cutoff functions. -/
theorem hasDerivAt_preglue {S V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {β γ : ℝ → ℝ}
    {a b t : ℝ} {s : S} {ξ η ξ' η' : S × ℝ → V} (hβ : DifferentiableAt ℝ β t)
    (hγ : DifferentiableAt ℝ γ t) (hξ : HasDerivAt (fun u => ξ (s, u)) (ξ' (s, t - a)) (t - a))
    (hη : HasDerivAt (fun u => η (s, u)) (η' (s, t - b)) (t - b)) :
    HasDerivAt (fun u => Pregluing.preglue β γ a b ξ η (s, u))
      (Pregluing.preglue β γ a b ξ' η' (s, t) +
        Pregluing.preglue (deriv β) (deriv γ) a b ξ η (s, t)) t := by
  have h := (hβ.hasDerivAt.smul (hξ.comp_sub_const t a)).add
    (hγ.hasDerivAt.smul (hη.comp_sub_const t b))
  refine h.congr_deriv ?_
  simp only [Pregluing.preglue]
  abel

variable {S : Type*} [MeasurableSpace S] {μ : Measure (S × ℝ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {hμ : IsTimeInvariant μ}
  {W : Submodule ℝ (Lp (V × V × V) p μ)} {K : ℝ} {hW : IsJetSpace W hμ K}

/-- **The spliced section is the official pregluing** of the two zeros at the times `-T` and `T`.
This holds for its values and for its derivatives: along `S` the derivative is the pregluing of the
derivatives, and in the direction of time it is given by the product rule. -/
theorem splicedSection_eq_preglue (P₁ P₂ : Piece hW) (T : ℝ) :
    ∀ᵐ q ∂μ, (splicedSection P₁ P₂ T : Lp (V × V × V) p μ) q =
      (Pregluing.preglue leftCutoff rightCutoff (-T) T
          (fun q => ((P₁.sol : Lp (V × V × V) p μ) q).1)
          (fun q => ((P₂.sol : Lp (V × V × V) p μ) q).1) q,
        Pregluing.preglue leftCutoff rightCutoff (-T) T
          (fun q => ((P₁.sol : Lp (V × V × V) p μ) q).2.1)
          (fun q => ((P₂.sol : Lp (V × V × V) p μ) q).2.1) q,
        Pregluing.preglue leftCutoff rightCutoff (-T) T
            (fun q => ((P₁.sol : Lp (V × V × V) p μ) q).2.2)
            (fun q => ((P₂.sol : Lp (V × V × V) p μ) q).2.2) q +
          Pregluing.preglue (deriv leftCutoff) (deriv rightCutoff) (-T) T
            (fun q => ((P₁.sol : Lp (V × V × V) p μ) q).1)
            (fun q => ((P₂.sol : Lp (V × V × V) p μ) q).1) q) := by
  filter_upwards [coeFn_splicedSection P₁ P₂ T] with q hq
  rw [hq, cutField_apply, cutField_apply]
  simp only [Pregluing.preglue, timeShift, sub_neg_eq_add, ← sub_eq_add_neg, Prod.mk_add_mk]
  exact Prod.ext rfl (Prod.ext rfl (add_add_add_comm _ _ _ _))

end Published2.Links.FloerAnalysis
