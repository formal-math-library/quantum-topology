import Canon.Jacobi.BoundaryConnectedProjection
import Canon.Jacobi.SupportConnSum
import Canon.Lemmas.Jacobi.SupportConnSumLaws
import Canon.Lemmas.Jacobi.Wheeling.GlueStack

/-!
# Vacuum components of a connected sum of chord diagrams

The dashed graph of a connected sum of two chord diagrams consists of the two dashed graphs side
by side, so a component of it without univalent vertices is such a component of one of the two
diagrams. Hence the connected sum has a vacuum component exactly when one of the two diagrams
has one, and the map that kills the diagrams with a vacuum component is multiplicative for the
connected sum.
-/

noncomputable section

namespace Jacobi

namespace ListedDiagram

variable {X X' : Type} [DecidableEq X'] (D : ListedDiagram X) (c : X) (D' : ListedDiagram X')
  (c' : X')

/-- A connected sum of two chord diagrams has no vacuum component exactly when neither of the
two diagrams has one. -/
theorem isBoundaryConnected_connSumAlong_iff :
    (D.connSumAlong c D' c').IsBoundaryConnected ↔
      D.IsBoundaryConnected ∧ D'.IsBoundaryConnected :=
  Diagram.forall_exists_linked_sum_iff D.graph D'.graph

end ListedDiagram

namespace SupportSpace

open ListedDiagram

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {X X' : Type} [DecidableEq X']
  (closed' : X' → Bool) (c : X) (c' : X')

/-- The map that kills the diagrams with a vacuum component is multiplicative for the connected
sum of chord diagrams. -/
theorem dropVacuum_connSumAlong (a : SupportSpace k (fun _ : X => true))
    (b : SupportSpace k closed') :
    dropVacuum k _ (connSumAlong k closed' c c' a b) =
      connSumAlong k closed' c c' (dropVacuum k _ a) (dropVacuum k closed' b) := by
  classical
  induction a using induction_on with
  | h0 => simp only [map_zero, LinearMap.zero_apply]
  | hof D =>
    induction b using induction_on with
    | h0 => simp only [map_zero]
    | hof D' =>
      have hiff := isBoundaryConnected_connSumAlong_iff D c D' c'
      rw [connSumAlong_of_of, dropVacuum_of, dropVacuum_of, dropVacuum_of]
      by_cases hD : D.IsBoundaryConnected
      · by_cases hD' : D'.IsBoundaryConnected
        · rw [if_pos hD, if_pos hD', if_pos (hiff.mpr ⟨hD, hD'⟩), connSumAlong_of_of]
        · rw [if_neg hD', if_neg fun h => hD' (hiff.mp h).2, map_zero]
      · rw [if_neg hD, if_neg fun h => hD (hiff.mp h).1, map_zero, LinearMap.zero_apply]
    | hadd b b' hb hb' => simp only [map_add, hb, hb']
    | hsmul r b hb => simp only [map_smul, hb]
  | hadd a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

end SupportSpace

end Jacobi

end
