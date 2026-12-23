/-
Spin-c structures on bordisms which are exactly given ones on the ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Structures
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cobordism

/-!
# Product ends

A spin-c structure on a bordism is isomorphic to that of the data on each end.  Monopoles are
counted for spin-c structures which are equal to those of the data on the ends from the time one on.

## Main definition

* `FurtherProofs.MonopoleKnot.Bordism.Model X N N'`: such structures.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}

/-- A spin-c structure on the bordism `X` which is that of the data on the ends from the time one
on. -/
structure Model (X : Bordism Y Y') (N : ∀ i, (Y i).FloerData) (N' : ∀ i, (Y' i).FloerData)
    extends SpincStructure X.frame where
  /-- The ends. -/
  ends : bundle.Cobordism (fun i => (N i).toSliceDatum) fun i => (N' i).toSliceDatum
  map_incoming (i : Fin m) (p : ℝ × (Y i).Slice) : p.1 < 0 →
    ends.map (.inl i) p = (X.incoming i).map (p.1 - 1, p.2)
  map_outgoing (i : Fin n) (p : ℝ × (Y' i).Slice) : 0 < p.1 →
    ends.map (.inr i) p = (X.outgoing i).map (p.1 + 1, p.2)

end FurtherProofs.MonopoleKnot.Bordism
