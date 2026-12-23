/-
The integrand of the hierarchy of the Kontsevich integral with marks.
-/
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.Config

/-!
# The kernel of the move of a mark

When the mark `a` of a configuration on a string picture moves down along its edge `e` from the
height `t` to the height `t'`, it passes the feet on `e` of the chords at the heights between
`t'` and `t`.  Each such chord `q` at the height `s` contributes, for the remaining word `w'` of
chords at the heights `τ'`, the number `StringPicture.moveKernel`: the form of `q` at `s` times
the integrand of `w'` at `τ'` times the difference of the values of the functional on the two
configurations in which the chord has become a second mark at the height `s` on its other edge,
just after and just before the mark `a`, with the signs of the chords and of the direction of
`e`.
-/

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance Jacobi Jacobi.Forest

namespace StringPicture

variable {m d n : ℕ} (N : StringPicture m)

open Classical in
/-- The contribution of the chord `q` at the height `s`, with the rest `w'` of the word at the
heights `τ'`, to the move of the mark `a` down the edge `e` from the height `t` to the height
`t'`: zero unless `q` and the chords of `w'` are pairs `e₁ < e₂`; otherwise the signs of the
chords times the form of `q` at `s` and the integrand of `w'` at `τ'` times, for each foot of
`q` on `e` when `t' < s < t`, minus the sign of `e` times the difference of the values of `ℓ` on
the configurations of `w'` with the mark `a` at the height `s` and a new mark at the height `s`
on the other edge of `q`, just after and just before the mark `a`. -/
def moveKernel (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ) (μ : Fin n → Fin N.c × ℝ) (a : Fin n)
    (e : Fin N.c) (t' t : ℝ) (q : Fin N.c × Fin N.c) (s : ℝ) (w' : Fin d → Fin N.c × Fin N.c)
    (τ' : Fin d → ℝ) : ℂ :=
  if q.1 < q.2 ∧ ∀ j, (w' j).1 < (w' j).2 then
    N.dir q.1 * N.dir q.2 * ((wordSign N.up w' : ℤ) : ℂ) *
      ((if N.Alive q.1 s ∧ N.Alive q.2 s then N.form q s else 0) * N.wordIntegrand w' τ') *
      ∑ β : Bool, if (bif β then q.2 else q.1) = e ∧ t' < s ∧ s < t then
        -N.dir e * (ℓ (N.cfgClass w' τ' (Fin.insertNth a.succ (bif β then q.1 else q.2, s)
            (Function.update μ a (e, s)))) -
          ℓ (N.cfgClass w' τ' (Fin.insertNth a.castSucc (bif β then q.1 else q.2, s)
            (Function.update μ a (e, s)))))
      else 0
  else 0

end StringPicture

end Milnor

end Kontsevich

end
