import Canon.FloerAnalysis.BasedCobordism
import Canon.Manifold.Morse

/-!
# Pieces of based cobordisms and maps of handle classes

A piece is a based cobordism with a height.  The indices of the critical points fall into the
three classes `{0, 1}`, `{2}` and `{3, 4}`; an ordered height has them below `1/3`, between and
above `2/3`, so it cuts a cobordism into a piece of each class.  `PieceMaps` collects what is asked
of maps of pieces of one class so that the composite of the three maps depends on the based
cobordism alone: they see heights only up to homotopy within the class, turn cuts within a class
into composites, agree on pieces without critical points, cancel births and can be exchanged.

## Main definitions

* `FurtherProofs.DInvariant.FloerAnalysis.Piece`, `Piece.HasIndices`, `Piece.IsOrdered`;
-/

open scoped Manifold ContDiff

open Set Function Manifold

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

/-- A based cobordism with a real function. -/
structure Piece (X X' : BasedThreeManifold) where
  /-- The based cobordism. -/
  cob : BasedCobordism X X'
  /-- The function. -/
  fn : cob.bordism.carrier → ℝ

namespace Piece

variable {X X' X'' Y Y' : BasedThreeManifold}

/-- The function is a height: smooth, with values in the unit interval, zero exactly at the
incoming and one exactly at the outgoing end, and with all critical points interior and
non-degenerate. -/
structure IsHeight (P : Piece X X') : Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ P.fn
  /-- The values lie in the unit interval. -/
  mem_Icc : ∀ x, P.fn x ∈ Icc (0 : ℝ) 1
  /-- Zero is taken at the incoming end. -/
  eq_zero_iff : ∀ x, P.fn x = 0 ↔ x ∈ range P.cob.bordism.inEnd
  /-- One is taken at the outgoing end. -/
  eq_one_iff : ∀ x, P.fn x = 1 ↔ x ∈ range P.cob.bordism.outEnd
  /-- The critical points are interior. -/
  isInteriorPoint : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x → (𝓡∂ 4).IsInteriorPoint x
  /-- The critical points are non-degenerate. -/
  nondegenerate : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x →
    IsNondegenerateCriticalPointB (𝓡∂ 4) P.fn x

/-- The function is a height whose critical points all have their index in `s`. -/
def HasIndices (P : Piece X X') (s : Set ℕ) : Prop :=
  P.IsHeight ∧ ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x → morseIndexB (𝓡∂ 4) P.fn x ∈ s

end Piece

end FurtherProofs.DInvariant.FloerAnalysis
