/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.ReducedStrands
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.ThreeBlocks
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.SideProduct

/-!
# Products with straight strands on both sides

## Main definitions

* `FurtherTheory.strandProduct`: the product `C_∥ ⊠ M ⊠ C_∥`.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

variable {a r n : ℕ} (h : a + r ≤ n)

/-- The product `C ⊠ M ⊠ C` of a factorization `M` for the middle block with those of a family for
the first and the last block, on the points with `g` in the subgroup of the three blocks. -/
def blockProduct (C : ∀ m, LargeHomotopyCategory (split := false) (reducedSpace m)
      fun z => -reducedPotential m z) :
    LargeHomotopyCategory (split := false) (reducedSpace r) (fun z => -reducedPotential r z) ⥤
      LargeHomotopyCategory (split := false) (threeSpace a r n) fun z => -reducedPotential n z.1 :=
  inflateHomotopy h ⋙ sideProduct (middleProjection h)
    ((leftProjection h).pullbackObj (inflateObj (left_le h) (C a).as))
    ((rightProjection h).pullbackObj (inflateObj (right_le h) (C (n - (a + r))).as))
    (neg_reducedPotential_three h)

/-- The straight strands of the first block. -/
abbrev leftStrands : MixedFactorization (threeSpace a r n)
    fun z => -reducedPotential a ((leftProjection h).toFun z) :=
  (leftProjection h).pullbackObj (inflateObj (left_le h) (reducedStrands a))

/-- The straight strands of the last block. -/
abbrev rightStrands : MixedFactorization (threeSpace a r n)
    fun z => -reducedPotential (n - (a + r)) ((rightProjection h).toFun z) :=
  (rightProjection h).pullbackObj (inflateObj (right_le h) (reducedStrands (n - (a + r))))

/-- The product `C_∥ ⊠ M ⊠ C_∥` of a factorization `M` for the middle block with the straight
strands of the first and the last block, on the points with `g` in the subgroup of the three
blocks. -/
abbrev strandProduct :
    LargeHomotopyCategory (split := false) (reducedSpace r) (fun z => -reducedPotential r z) ⥤
      LargeHomotopyCategory (split := false) (threeSpace a r n) fun z => -reducedPotential n z.1 :=
  blockProduct h fun m => (Quotient.functor _).obj (reducedStrands m)

end FurtherTheory
