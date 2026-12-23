import Canon.Lemmas.FusionMat.FibonacciConjugate
import Canon.YangLee.StringNet

/-!
# The Yang-Lee parameters and the F-symbols of the string-net model

The F-symbols for the fusion rules `τ × τ = 1 + τ` are fixed by one block, the symbols with four
outer labels `τ`. The parameters `FSymbol.Fibonacci.conjugateDatum` are the first row of this block
for the Yang-Lee category, the Galois conjugate of the Fibonacci category. They are the entries of
the symbol `YangLee.StringNet.fSymbol s` at `s = -i/√φ`, and the two give the same F-symbols.

## Main results

* `Published.Links.FSymbol.conjugateDatum_eq`: the parameters are the entries of the block.
* `Published.Links.FSymbol.fSymbol_conjugateDatum`: all F-symbols agree.
-/

open Real

noncomputable section

namespace Published.Links.FSymbol

open _root_.FSymbol.Fibonacci

/-- The parameter `-i/√φ` of the string-net model, which gives the Yang-Lee category. -/
def yangLeeParameter : ℂ := -Complex.I / (√goldenRatio : ℝ)

/-- The parameters `FSymbol.Fibonacci.conjugateDatum` are the powers `s⁻²` and `s⁻¹` of the
parameter `s = -i/√φ` of the string-net model. -/
theorem conjugateDatum_eq_div :
    conjugateDatum.a = 1 / yangLeeParameter ^ 2 ∧ conjugateDatum.b = 1 / yangLeeParameter := by
  have h0 : ((√goldenRatio : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 goldenRatio_pos).ne'
  have h1 : conjugateDatum.b = 1 / yangLeeParameter := by
    change Complex.I * _ = 1 / (-Complex.I / _)
    field_simp
    simp
  refine ⟨?_, h1⟩
  rw [← conjugateDatum.b_mul_self, h1]
  ring

/-- **The Yang-Lee parameters.** The two parameters `FSymbol.Fibonacci.conjugateDatum` are the
entries `(1, 1)` and `(1, τ)` of the block with four outer labels `τ` of the F-symbol
`YangLee.StringNet.fSymbol s` of the string-net model at `s = -i/√φ`. -/
theorem conjugateDatum_eq :
    conjugateDatum.a = YangLee.StringNet.fSymbol yangLeeParameter true true true true false false ∧
      conjugateDatum.b =
        YangLee.StringNet.fSymbol yangLeeParameter true true true true false true := by
  simpa [YangLee.StringNet.fSymbol, YangLee.StringNet.vertexAllowed] using conjugateDatum_eq_div

/-- The F-symbols with the parameters `FSymbol.Fibonacci.conjugateDatum` are the F-symbols
`YangLee.StringNet.fSymbol s` at `s = -i/√φ`, for all labels. -/
theorem fSymbol_conjugateDatum (i j l m x y : Fin 2) :
    fSymbol conjugateDatum.a conjugateDatum.b i j l m x y =
      YangLee.StringNet.fSymbol yangLeeParameter (finTwoEquiv i) (finTwoEquiv j) (finTwoEquiv l)
        (finTwoEquiv m) (finTwoEquiv x) (finTwoEquiv y) := by
  rw [conjugateDatum_eq_div.1, conjugateDatum_eq_div.2]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;> fin_cases x <;> fin_cases y <;>
    simp [fSymbol, fusion, finTwoEquiv, YangLee.StringNet.fSymbol, YangLee.StringNet.vertexAllowed,
      neg_div]

end Published.Links.FSymbol
