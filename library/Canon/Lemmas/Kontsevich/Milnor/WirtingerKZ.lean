/-
The Wirtinger–Knizhnik–Zamolodchikov system along the strings of a string picture.
-/
import Canon.Lemmas.Kontsevich.Milnor.StringPicture

/-!
# The Wirtinger–KZ system of a string picture

A noncommutative power series in the variables `A_1, …, A_m` is given by its coefficients, a
function on the words `List (Fin m)`.  Along every edge `e` of a string picture with `m` strings
we consider a series `Θ e t` that depends on the height `t` of the edge.  The family `Θ` solves
the *Wirtinger–KZ system* if `Θ` has no constant term, equals the variable `A_i` at the top end
of the `i`-th string, is continuous along the strings, also across the critical points, and
satisfies

`d/dt Θ_e = (2πi)⁻¹ ∑_{f ≠ e} ε_f (d/dt log (z_e - z_f)) [Θ_e, Θ_f]`,

the sum being over the other edges `f` that live at the height `t`, with `ε_f` the sign of `f`
and `z_e`, `z_f` the positions.  Geometrically, `(2πi)⁻¹ ∑_f ε_f Θ_f dlog (z - z_f)` is then a
flat connection on the complement of the string link, and the system says how the residue of a
flat connection is carried along a string.

## Main definitions

* `Kontsevich.Milnor.wordMul`, `Kontsevich.Milnor.wordBracket`, `Kontsevich.Milnor.wordGen`: the
  product and the commutator of two series, and the variable `A_i`, in coefficients.
* `StringPicture.kzRate`: the right-hand side of the system.
* `StringPicture.IsWirtingerKZ`: the family `Θ` solves the system.
-/

open Set

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance

variable {m : ℕ}

/-- The coefficients of the product of two noncommutative power series given by their
coefficients: the coefficient of a word is the sum, over the ways of cutting the word in two, of
the products of the coefficients of the two parts. -/
def wordMul (x y : List (Fin m) → ℂ) (w : List (Fin m)) : ℂ :=
  ∑ i ∈ Finset.range (w.length + 1), x (w.take i) * y (w.drop i)

/-- The coefficients of the commutator `x y - y x` of two noncommutative power series. -/
def wordBracket (x y : List (Fin m) → ℂ) (w : List (Fin m)) : ℂ :=
  wordMul x y w - wordMul y x w

/-- The coefficients of the variable `A_i`. -/
def wordGen (i : Fin m) (w : List (Fin m)) : ℂ :=
  if w = [i] then 1 else 0

namespace StringPicture

variable (M : StringPicture m)

/-- The right-hand side of the Wirtinger–KZ system on the edge `e` at the height `t`, in
coefficients: `(2πi)⁻¹` times the sum, over the other edges `f` that live at the height `t`, of
the sign of `f` times the coefficient of `dt` in `d log (z_e - z_f)` times the commutator
`[Θ_e, Θ_f]`. -/
def kzRate (Θ : Fin M.c → ℝ → List (Fin m) → ℂ) (e : Fin M.c) (t : ℝ) (w : List (Fin m)) : ℂ :=
  open Classical in
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∑ f : Fin M.c, if f ≠ e ∧ M.Alive f t then
      M.dir f * M.form (e, f) t * wordBracket (Θ e t) (Θ f t) w else 0

/-- The family `Θ` of series along the edges of the string picture `M`, given by coefficients,
solves the Wirtinger–KZ system: on the closed interval of heights of each edge the series has no
constant term and its coefficients are continuous; at the top end of a string it is the variable
of the string; at a critical point the values on the two edges agree; and at every height
inside the interval of an edge that is not an end of the interval of any edge, the coefficients
have the derivative `kzRate`. -/
structure IsWirtingerKZ (Θ : Fin M.c → ℝ → List (Fin m) → ℂ) : Prop where
  /-- No constant term. -/
  nil : ∀ e, ∀ t ∈ Icc (M.lo e) (M.hi e), Θ e t [] = 0
  /-- The coefficients are continuous on the closed interval of heights. -/
  continuousOn : ∀ e w, ContinuousOn (fun t => Θ e t w) (Icc (M.lo e) (M.hi e))
  /-- At the top end of a string the series is the variable of the string. -/
  first : ∀ e, M.IsFirst e → Θ e (M.hi e) = wordGen (M.strand e)
  /-- The series is continuous across a critical point. -/
  tip : ∀ e, M.IsTip e → Θ (M.next e) (M.tipLevel e) = Θ e (M.tipLevel e)
  /-- The differential equation. -/
  hasDerivAt : ∀ e, ∀ t ∈ Ioo (M.lo e) (M.hi e), (∀ f, t ≠ M.lo f ∧ t ≠ M.hi f) → ∀ w,
    HasDerivAt (fun t => Θ e t w) (M.kzRate Θ e t w) t

end StringPicture

end Milnor

end Kontsevich

end
