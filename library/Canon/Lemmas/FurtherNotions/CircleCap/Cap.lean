/-
Capping an outgoing circle by an annulus with an interval on the other side.
-/
import Canon.ChainFactorization.OpenClosedCategory
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.BlockCell
import Canon.Lemmas.ChainFactorization.Cellular.StableRepresentatives
import Canon.Lemmas.FurtherNotions.CircleCap.ListPairing
import Canon.Lemmas.FurtherNotions.CircleCap.Pairing

/-!
# Capping a circle

An annulus with an incoming circle on one side and an outgoing interval on the other one makes an
outgoing circle an interval that is alone on its boundary circle.  The surfaces with such an
interval are sorted by the pairing at its boundary circle.

## Main definitions

* `FurtherNotions.CircleCap.capCell`: the annulus.
* `FurtherNotions.CircleCap.cap`: gluing it to the last circle.
* `FurtherNotions.CircleCap.HasRim`: stable surfaces with an interval alone on its boundary circle.
* `FurtherNotions.CircleCap.rimChains`: the chains of the surfaces of a kind with such an interval.
* `FurtherNotions.CircleCap.pivotChains`, `FurtherNotions.CircleCap.criticalChains`: the chains of those
  where the edge of the pairing is missing, and of those without partner.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem
open ChainFactorization.CellList (glueChain)

variable {L : Type u} {β : OpenClosedBoundary L}

/-- One interval with both ends on the brane `b`. -/
abbrev capInterval (b : L) : OpenClosedBoundary L := ⟨0, 1, fun _ => b, fun _ => b⟩

/-- The annulus from a circle to an interval on the other boundary circle. -/
def capCell (b : L) : CellList (circleBoundary L) (capInterval b) :=
  [disc [(0, some b), (1, none), (2, some b)], disc [(3, none), (4, some b), (5, none)],
    edge 1 4, edge 2 5, closedIn 0 3, openOut 0 0]

/-- The outgoing interval of the annulus beside the intervals `X`. -/
abbrev capSlot (X : OpenClosedBoundary L) (b : L) : Fin (X.union (capInterval b)).numOpen :=
  Fin.natAdd X.numOpen 0

variable (K : Type w) [Field K] [CharZero K] (d : ℤ) (α : OpenClosedBoundary L)

/-- Gluing the annulus to the last circle. -/
def cap (X : OpenClosedBoundary L) (b : L) :
    SurfaceChains K d α (X.union (circleBoundary L)) →ₗ[K]
      SurfaceChains K d α (X.union (capInterval b)) :=
  (glueChain K d _ _ _).flip (CellList.unionChains K d X X (circleBoundary L) (capInterval b)
    (surfaceId K d X) (chainClass K d (capCell b)))

variable {α}

/-- A stable surface with the outgoing interval `o`, at the slot `s`, alone on its boundary circle,
and with a further boundary circle there. -/
structure HasRim (l : CellList α β) (o : Fin β.numOpen) (s : ℕ) : Prop where
  isNodal : l.IsNodal
  isStable : l.IsStable
  openOut_mem : openOut o s ∈ l
  isAlone : IsAlone l.next l.opposite s

/-- The chains of the surfaces of a kind with an interval alone on its boundary circle. -/
abbrev rimChains (o : Fin β.numOpen) (T : CellList α β → Prop) :
    Submodule K (SurfaceChains K d α β) :=
  chainsOf K d fun l s => HasRim l o s ∧ T l

/-- The chains of those in which the edge of the pairing is missing. -/
abbrev pivotChains (o : Fin β.numOpen) (T : CellList α β → Prop) :
    Submodule K (SurfaceChains K d α β) :=
  chainsOf K d fun l s => (HasRim l o s ∧ T l) ∧ ∃ b c, IsPivot l.next l.opposite s b c

/-- The chains of those without partner. -/
abbrev criticalChains (o : Fin β.numOpen) (T : CellList α β → Prop) :
    Submodule K (SurfaceChains K d α β) :=
  chainsOf K d fun l s => (HasRim l o s ∧ T l) ∧ IsCritical l.next l.opposite s

end FurtherNotions.CircleCap

end
