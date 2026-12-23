/-
Chords between a knot and a copy of it with the same critical points: the vocabulary.
-/
import Canon.Lemmas.Kontsevich.Invariance.EdgePoint
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Chords between a knot and its push-off

A framed knot `K` whose framing is horizontal near the critical points of the height has push-offs
`K'` with the same critical parameters as `K` and the same heights there.  Both knots then have the
same edges, with the same directions and the same heights: if the picture `M` presents `K`, then
`K'` is presented by `M` with other positions `ζ`.  A chord between `K` and `K'` at a height joins
the point of an edge `e` of `K` to the point of an edge `f` of `K'`, where `e = f` is allowed.

## Main definitions

* `Kontsevich.Pushoff.mixedForm`: the coefficient of `dt` in `d log (z_e - ζ_f)`.
* `Kontsevich.Pushoff.totalForm`: the sum over the pairs of edges of the integrals of these forms.
* `Kontsevich.Pushoff.mixedIntegrand`: the product of the forms of a word of pairs of edges.
* `Kontsevich.Pushoff.mixedDiagram`: the chord diagram of a word of pairs of edges at given heights.
-/

open ChordDiagram

noncomputable section

namespace Kontsevich

namespace Pushoff

open Invariance

variable {m : ℕ}

/-- The coefficient of `dt` in `d log (z_e - ζ_f)` at the height `t`, for the pair `q = (e, f)` of
an edge `e` of a knot with the picture `M` and an edge `f` of its copy with the positions `ζ`. -/
def mixedForm (M : Picture) (ζ : Fin M.c → ℝ → ℂ) (q : Fin M.c × Fin M.c) (t : ℝ) : ℂ :=
  (deriv (M.pos q.1) t - deriv (ζ q.2) t) / (M.pos q.1 t - ζ q.2 t)

open Classical in
/-- The product of the forms of the pairs of edges of a word at the heights `τ`, an edge of the
knot and an edge of its copy in each pair; zero unless each height is a height of both edges of
its pair. -/
def mixedIntegrand (M : Picture) (ζ : Fin M.c → ℝ → ℂ) (w : Fin m → Fin M.c × Fin M.c)
    (τ : Fin m → ℝ) : ℂ :=
  ∏ j, if M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j) then mixedForm M ζ (w j) (τ j) else 0

/-- The sum over the pairs of an edge of a knot and an edge of its copy of the integrals of their
signed forms: the total variation of `log (z - ζ)` along the pairs of points of equal height. -/
def totalForm (M : Picture) (ζ : Fin M.c → ℝ → ℂ) : ℂ :=
  ∑ q : Fin M.c × Fin M.c,
    (((bif M.up q.1 then 1 else -1) * (bif M.up q.2 then 1 else -1) : ℤ) : ℂ) *
      ∫ t in {t | M.Alive q.1 t ∧ M.Alive q.2 t}, mixedForm M ζ q t

/-- The chord diagram of a word of pairs of edges at the heights `τ`: the `j`-th chord joins the
parameter of the point of height `τ j` on the edge `(w j).1` of the knot `K` to the parameter of
the point of height `τ j` on the edge `(w j).2` of its copy `K'`. -/
def mixedDiagram (K K' : Knot3) {c : ℕ} (s : Fin (c + 1) → ℝ) (w : Fin m → Fin c × Fin c)
    (τ : Fin m → ℝ) : OnCircles 1 :=
  ofEndpoints fun j b => ((0 : Fin 1),
    bif b then edgeParam K' s (w j).2 (τ j) else edgeParam K s (w j).1 (τ j))

end Pushoff

end Kontsevich

end
