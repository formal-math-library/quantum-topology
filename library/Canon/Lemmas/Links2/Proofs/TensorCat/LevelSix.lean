import Canon.Lemmas.TensorCat.WittGroup.IsingSquareRoot
import Canon.Published2.VerlindeLevel

/-!
# The Verlinde category at level six

The proof that every Ising class of the Witt group is a square uses a non-degenerate braided fusion
category made of quantum `sl₂` at the root of unity `q = exp(π i / 8)`. It is the official Verlinde
category `C_k(q)` of level `k = 6`.

## Main results

* `Published2.Links.TensorCat.levelSix_category_eq`: the two categories agree.
-/

namespace Published2.Links.TensorCat

open _root_.TensorCat

/-- The root of unity `q = exp(π i / 8)` has order `16`. -/
theorem isPrimitiveRoot_levelSix_root_sq :
    IsPrimitiveRoot ((LevelSix.root : ℂ) ^ 2) (2 * (6 + 2)) :=
  LevelSix.isPrimitiveRoot_root_thirtyTwo.pow (by norm_num) rfl

/-- The category of quantum `sl₂` that the proof on Ising classes uses is the Verlinde category of
level six at `q = exp(π i / 8)`. -/
theorem levelSix_category_eq : LevelSix.category =
    VerlindeLevel.category 6 LevelSix.root isPrimitiveRoot_levelSix_root_sq :=
  rfl

end Published2.Links.TensorCat
