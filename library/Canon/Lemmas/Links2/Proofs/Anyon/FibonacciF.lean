import Canon.Lemmas.Anyon.Fibonacci
import Canon.YangLee.StringNet

/-!
# The F-symbols of the Fibonacci anyons: the proofs' table and the official one

The official F-symbols `YangLee.StringNet.fSymbol s` of the two labels `1` and `τ` depend on a
parameter `s`; the Fibonacci theory is the case `s = √φ`, with `φ` the golden ratio. The table
`Anyon.fibF` of the proofs is this case, for all labels.

## Main results

* `Published2.Links.FibonacciF.fibF_eq`
-/

open goldenRatio

namespace Published2.Links.FibonacciF

/-- **The F-symbols of the Fibonacci anyons are the official ones at `s = √φ`**, for all labels. -/
theorem fibF_eq : Anyon.fibF = YangLee.StringNet.fSymbol (√φ : ℝ) := by
  have h : ((√φ : ℝ) : ℂ) ^ 2 = φ := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.goldenRatio_pos.le]
  funext a b c u e f
  unfold Anyon.fibF
  rw [← h]
  generalize ((√φ : ℝ) : ℂ) = s
  cases a <;> cases b <;> cases c <;> cases u <;> cases e <;> cases f <;>
    simp [Anyon.fibN, YangLee.StringNet.fSymbol, YangLee.StringNet.vertexAllowed, neg_div]

end Published2.Links.FibonacciF
