/-
The number of colourings of the closed web of a word.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin

/-!
# Counting colourings of closed positive webs

A colouring of the closed web of a word on `k` strands gives a colour among `N` to every strand at
every level; at a letter the two colours differ and go straight or cross.

* `GlFoam.Vinyl.letterMatrix`: the matrix of one letter.
* `GlFoam.Vinyl.vinylCount`: the number of colourings, a trace.
-/

namespace GlFoam

namespace Vinyl

/-- The number of ways from a colouring above the letter `a` to one below it: two different
colours go straight or cross, equal ones give nothing.  A letter beyond the strands changes
nothing. -/
def letterMatrix (N k a : ℕ) : Matrix (Fin k → Fin N) (Fin k → Fin N) ℕ :=
  fun c d => if h : a + 1 < k then
    if c ⟨a, by omega⟩ = c ⟨a + 1, h⟩ then 0
    else (if d = c then 1 else 0) +
      if d = c ∘ Equiv.swap ⟨a, by omega⟩ ⟨a + 1, h⟩ then 1 else 0
  else if d = c then 1 else 0

/-- The number of colourings of the closed web of a word on `k` strands by `N` colours. -/
def vinylCount (N k : ℕ) (w : List ℕ) : ℕ :=
  ((w.map (letterMatrix N k)).prod).trace

end Vinyl

end GlFoam
