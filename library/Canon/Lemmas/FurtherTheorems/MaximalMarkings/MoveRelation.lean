/-
Equivalence relations between maximal markings which contain the elementary moves.
-/
import Canon.Lemmas.FurtherTheory.GraphMarking.Image
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Basic
import Canon.FurtherTheorems.MaximalMarkings

/-!
# Relations which contain the elementary moves

The elementary moves between maximal markings are the change of a distinguished edge, the removal
of a cut, the braiding, the fusion and the S-move.  The connectedness of their graph is a statement
about every equivalence relation which contains them and isotopies.  This file sets up these
relations.

## Main definitions

* `FurtherTheorems.MaximalMarkings.IsMoveRelation`: the relations.
* `FurtherTheorems.MaximalMarkings.IsJoined`: the least of them.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  [FiniteDimensional ℝ E] [T2Space S]

/-- An equivalence relation on the maximal markings which contains the isotopies, the changes of
distinguished edges, and the removals of cuts, braidings, fusions and S-moves between them. -/
structure IsMoveRelation (r : Marking X → Marking X → Prop) : Prop where
  symm : ∀ {M N}, r M N → r N M
  trans : ∀ {M N N'}, r M N → r N N' → r M N'
  isotopy : ∀ {M N : Marking X}, IsMaximal M → M ≈ N → r M N
  distinguished : ∀ {M N : Marking X}, IsMaximal M → IsMaximal N → M.curves = N.curves →
    M.points = N.points → M.edges = N.edges → r M N
  removal : ∀ {M N : Marking X}, IsMaximal M → IsMaximal N → IsFMove M N → r M N
  braiding : ∀ {M N : Marking X}, IsMaximal M → IsMaximal N → M.IsBraidingMove N → r M N
  fusion : ∀ {M N : Marking X}, IsMaximal M → IsMaximal N → IsAMove M N → r M N
  sMove : ∀ {M N : Marking X}, IsMaximal M → IsMaximal N → M.IsSMove N → r M N

/-- Maximal markings are joined when every equivalence relation which contains the elementary
moves relates them. -/
def IsJoined (M N : Marking X) : Prop :=
  ∀ r : Marking X → Marking X → Prop, IsMoveRelation r → r M N

/-- Being joined is the least such relation. -/
theorem isMoveRelation_isJoined : IsMoveRelation (IsJoined (X := X)) where
  symm h r hr := hr.symm (h r hr)
  trans h h' r hr := hr.trans (h r hr) (h' r hr)
  isotopy hM h _ hr := hr.isotopy hM h
  distinguished hM hN hc hp he _ hr := hr.distinguished hM hN hc hp he
  removal hM hN h _ hr := hr.removal hM hN h
  braiding hM hN h _ hr := hr.braiding hM hN h
  fusion hM hN h _ hr := hr.fusion hM hN h
  sMove hM hN h _ hr := hr.sMove hM hN h

end FurtherTheorems.MaximalMarkings
