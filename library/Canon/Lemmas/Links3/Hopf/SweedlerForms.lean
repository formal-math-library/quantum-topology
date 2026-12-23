/-
Two bilinear forms on Sweedler's Hopf algebra.
-/
import Canon.Lemmas.Hopf.Sweedler

/-!
# Bilinear forms on Sweedler's Hopf algebra

Two bilinear forms over the rationals that tell apart the rules of a pairing of bialgebras.

## Main definitions

* `Published3.sweedlerForm`: a universal `r`-form.
* `Published3.sweedlerHalfForm`: a form that is multiplicative in its first argument alone.
-/

namespace Published3

open TensorProduct Hopf

/-- The comultiplication of Sweedler's algebra in coordinates. -/
theorem comul_sweedler (a : Sweedler ℚ) :
    Coalgebra.comul (R := ℚ) a = a.coeffOne • ((1 : Sweedler ℚ) ⊗ₜ[ℚ] (1 : Sweedler ℚ))
      + a.coeffG • ((Sweedler.g : Sweedler ℚ) ⊗ₜ[ℚ] Sweedler.g)
      + a.coeffX • ((Sweedler.x : Sweedler ℚ) ⊗ₜ[ℚ] Sweedler.g + 1 ⊗ₜ[ℚ] Sweedler.x)
      + a.coeffGX • ((Sweedler.gx : Sweedler ℚ) ⊗ₜ[ℚ] 1 + Sweedler.g ⊗ₜ[ℚ] Sweedler.gx) :=
  rfl

/-- The bilinear form on Sweedler's algebra with the value `1` at `(1, 1)`, `(1, g)`, `(g, 1)`, `(x,
x)`, `(g x, x)` and `(g x, g x)`, with `-1` at `(g, g)` and `(x, g x)`, and with `0` at the other
pairs of basis vectors. -/
def sweedlerForm : Sweedler ℚ →ₗ[ℚ] Sweedler ℚ →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun a b => (a.coeffOne + a.coeffG) * (b.coeffOne + b.coeffG)
      - 2 * (a.coeffG * b.coeffG) + (a.coeffX * b.coeffX - a.coeffX * b.coeffGX
        + a.coeffGX * b.coeffX + a.coeffGX * b.coeffGX))
    (fun a a' b => by simp; ring) (fun c a b => by simp; ring) (fun a b b' => by simp; ring)
    (fun c a b => by simp; ring)

/-- The bilinear form on Sweedler's algebra that sends `1` to the counit, `g` to the linear form
with the values `1`, `-1`, `1` and `0` at `1`, `g`, `x` and `g x`, and `x` and `g x` to zero. -/
def sweedlerHalfForm : Sweedler ℚ →ₗ[ℚ] Sweedler ℚ →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun a b => a.coeffOne * (b.coeffOne + b.coeffG)
      + a.coeffG * (b.coeffOne - b.coeffG + b.coeffX))
    (fun a a' b => by simp; ring) (fun c a b => by simp; ring) (fun a b b' => by simp; ring)
    (fun c a b => by simp; ring)

/-- The first form in coordinates. -/
theorem sweedlerForm_apply (a b : Sweedler ℚ) :
    sweedlerForm a b = (a.coeffOne + a.coeffG) * (b.coeffOne + b.coeffG)
      - 2 * (a.coeffG * b.coeffG) + (a.coeffX * b.coeffX - a.coeffX * b.coeffGX
        + a.coeffGX * b.coeffX + a.coeffGX * b.coeffGX) :=
  rfl

/-- The second form in coordinates. -/
theorem sweedlerHalfForm_apply (a b : Sweedler ℚ) :
    sweedlerHalfForm a b = a.coeffOne * (b.coeffOne + b.coeffG)
      + a.coeffG * (b.coeffOne - b.coeffG + b.coeffX) :=
  rfl

end Published3
