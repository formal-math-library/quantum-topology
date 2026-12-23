/-
Funar's pair of matrices: the matrices of the proofs and the official ones.
-/
import Canon.Lemmas.TorusBundle.Series
import Canon.Published2.TorusBundle.FunarPair

/-!
# Funar's pair of matrices

The matrices `TorusBundle.seriesA` and `TorusBundle.seriesB` of the proofs are Funar's official pair
`Published2.TorusBundle.funarA` and `Published2.TorusBundle.funarB`.
-/

namespace Published2.Links.TorusBundle

/-- The first matrix of the proofs is the first member `A` of Funar's pair. -/
theorem seriesA_eq : _root_.TorusBundle.seriesA = Published2.TorusBundle.funarA :=
  rfl

/-- The second matrix of the proofs is the second member `B` of Funar's pair. -/
theorem seriesB_eq : _root_.TorusBundle.seriesB = Published2.TorusBundle.funarB :=
  rfl

end Published2.Links.TorusBundle
