/-
The contraction of the middle line used in the proofs is the official one.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.StackModuleHom
import Canon.Published3.Khovanov.Contraction

/-!
# The contraction of the middle line

`KhovanovArc.composeTensorHom` is the map of bimodules by which the proofs contract the middle line
of two stacked resolutions.  It is the official contraction.

## Main results

* `Published3.Links.KhovanovContraction.composeTensorHom_eq`
-/

open TangleB KhovanovArc

namespace Published3.Links.KhovanovContraction

variable {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)} {s₂ : D₂.State}
  {s₁ : D₁.State} {s : (D₂.stack D₁).State} {i j l : ℤ}

/-- **The contraction of the middle line.**  The map of the proofs is Khovanov's map of bimodules
`F(b) ⊗ F(a) → F(b a)`. -/
theorem composeTensorHom_eq (hs : s = Fin.append s₂ s₁) (h : l = i + j) :
    composeTensorHom hs i j l h = Khovanov.contraction hs h.symm :=
  rfl

end Published3.Links.KhovanovContraction
