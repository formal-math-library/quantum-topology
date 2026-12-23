/-
The simple roots of type `D` of the proofs and the official ones.
-/
import Canon.Lemmas.LieSuper.Kac.OrthosymplecticRootsD
import Canon.Published2.SuperRootSystem.Distinguished

/-!
# Simple roots of type `D`

The proofs write the distinguished simple roots of `osp(2m | 2n)` for the first vectors of a
sequence.  They are the official simple roots of type `D` of the frame that these vectors form.

## Main statement

* `Published2.Links.LieSuper.ospEvenRoot_eq`
-/

namespace Published2.Links.LieSuper

/-- The simple roots which the proofs form from the vectors `w 0, …, w (N - 1)` of a sequence are
the official simple roots of type `D` of the frame of these vectors, for all sequences and all
`N`. -/
theorem ospEvenRoot_eq {V : Type*} [AddCommGroup V] (w : ℕ → V) (N : ℕ) :
    LieSuperalgebraB.ospEvenRoot w N = SuperRootSystem.simpleRootD fun j : Fin N => w j := by
  funext i
  rw [LieSuperalgebraB.ospEvenRoot, SuperRootSystem.simpleRootD]
  split_ifs with h
  · rfl
  · rw [show N - 2 = i.1 - 1 by omega, show N - 1 = i.1 by omega]

end Published2.Links.LieSuper
