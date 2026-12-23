/-
The points of the conic over the cusps: the notion of the proofs and the Veronese map.
-/
import Canon.Lemmas.Surface.CurveGraph.Modular
import Canon.Published2.RationalNormalCurve

/-!
# The conic over the cusps

## Main result

* `Published2.Links.ConicVec.conicVec_eq`: `Surface.conicVec` is the Veronese map of degree two.
-/

open FareySet.Modular Published2.RationalNormalCurve

namespace Published2.Links.ConicVec

/-- **The two vectors are equal**, for every cusp `p / q`, in lowest terms: the three coordinates of
`Surface.conicVec` are those of the image of `(q, p)` under the Veronese map of degree two. -/
theorem conicVec_eq (x : Cusp) :
    Surface.conicVec x =
      (veronese 2 ![((vec x).2 : ℝ), (vec x).1] 0, veronese 2 ![((vec x).2 : ℝ), (vec x).1] 1,
        veronese 2 ![((vec x).2 : ℝ), (vec x).1] 2) := by
  simp [Surface.conicVec, veronese, Fin.rev, mul_comm]

end Published2.Links.ConicVec
