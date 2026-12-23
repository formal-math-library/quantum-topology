import Canon.Lemmas.Jacobi.VogelLadderLambda
import Canon.Lemmas.Jacobi.VogelRing
import Canon.Jacobi.VogelRing

/-!
# An element of Vogel's algebra killed by the basic simple Lie superalgebras

The triangle `t` and the ladders `x_k` are elements of Vogel's algebra `Λ`. On a simple metrized
Lie superalgebra with Vogel parameters `a`, `b`, `c` and `t = a + b + c`, the character of `Λ`
sends `t` to `t`, the combination `W` of `t ^ 3` and `x_3` to `ω = (t + a) (t + b) (t + c)`, and
the combination `S` of `x_5`, `t ^ 5` and `t ^ 2 W` to `σ ω` with
`σ = a b + b c + c a + 2 t ^ 2`. The element `vogelU` is a product of five polynomials in `t`,
`W` and `S`, chosen so that its character vanishes on every basic simple Lie superalgebra except
the superalgebras `D(2,1;α)`.

## Main definitions

* `Jacobi.Lambda.T`, `Jacobi.Lambda.X`: the triangle and the ladders as elements of `Λ`.
* `Jacobi.Lambda.W`, `Jacobi.Lambda.S`: the two combinations above.
* `Jacobi.Lambda.vogelU`: the product of the five polynomials.
-/

noncomputable section

namespace Jacobi

namespace Lambda

/-- The element `t` of Vogel's algebra `Λ`: the class of the triangle. -/
def T : Lambda := ⟨Diagram.triangle.cls ℚ, Diagram.triangle_cls_mem_lambda⟩

/-- The element `x_k` of Vogel's algebra `Λ`: the class of the ladder with `k` rungs. -/
def X (k : ℕ) : Lambda := ⟨(vogelX k : Space ℚ (Fin 3)), vogelX_mem_lambda k⟩

/-- The element `t` of `Λ` is the class of the triangle. -/
theorem val_T : Lambda.val T = Diagram.triangle.cls ℚ := rfl

/-- The element `x_k` of `Λ` is the class of the ladder with `k` rungs. -/
theorem val_X (k : ℕ) : Lambda.val (X k) = (vogelX k : Space ℚ (Fin 3)) := rfl

/-- The element `(2 / 3) (4 t ^ 3 - x_3)` of `Λ`. Its character on a simple Lie superalgebra with
Vogel parameters `a`, `b`, `c` is `ω = (t + a) (t + b) (t + c)`, where `t = a + b + c`. -/
def W : Lambda := (2 / 3 : ℚ) • (4 * T ^ 3 - X 3)

/-- The element `(2 / 3) (x_5 - 12 t ^ 5 + (17 / 2) t ^ 2 W)` of `Λ`. Its character on a simple
Lie superalgebra with Vogel parameters `a`, `b`, `c` is `σ ω`, where
`σ = a b + b c + c a + 2 t ^ 2`. -/
def S : Lambda := (2 / 3 : ℚ) • (X 5 - 12 * T ^ 5 + (17 / 2 : ℚ) • (T ^ 2 * W))

/-- An element of `Λ` whose character vanishes on the basic simple Lie superalgebras other than
`D(2,1;α)`: the product of `W` (zero on `G(3)`), of `10 t ^ 3 - 9 W` (zero on `F(4)`), and of
three polynomials in `t`, `W`, `S` whose characters are `ω (a + b) (b + c) (c + a)` (zero on
`sl(m|n)` and `psl(n|n)`), `ω ^ 3` times the product of the six `a + 2 b` (zero on `osp(m|2n)`)
and `ω (3 a - 2 t) (3 b - 2 t) (3 c - 2 t)` (zero on the exceptional Lie algebras). -/
def vogelU : Lambda :=
  W * (10 * T ^ 3 - 9 * W) * (2 * T * S - 2 * T ^ 3 * W - W ^ 2) *
    (27 * W ^ 5 + 4 * S ^ 3 - 72 * T * S * W ^ 3 + 29 * T ^ 2 * S ^ 2 * W + 40 * T ^ 3 * W ^ 4 -
      24 * T ^ 4 * S * W ^ 2) *
    (27 * W ^ 2 - 45 * T * S + 40 * T ^ 3 * W)

end Lambda

end Jacobi
