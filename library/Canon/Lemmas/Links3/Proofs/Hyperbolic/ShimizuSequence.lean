import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Published3.Hyperbolic.ShimizuSequence

/-!
# The sequence of Shimizu and Leutbecher in the two parts of the library

`Hyperbolic.shimizuSeq M w` is the official sequence of `M` and of the matrix of the translation by
`w`.

## Main result

* `Published3.Links.ShimizuSequence.shimizuSeq_eq_shimizuSequence`
-/

namespace Published3.Links.ShimizuSequence

open _root_.Hyperbolic

/-- **The sequences agree**, for every matrix `M` of `SL(2, ℂ)` and every translation. -/
theorem shimizuSeq_eq_shimizuSequence (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (w : ℂ) :
    shimizuSeq M w = Published3.Hyperbolic.shimizuSequence (translationMatrix w) M := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [shimizuSeq, ih, Published3.Hyperbolic.shimizuSequence]

end Published3.Links.ShimizuSequence
