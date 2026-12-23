/-
The weight system of the cross product and connected sums of chord diagrams.
-/
import Canon.Lemmas.Jacobi.SO3Colours.Basic
import Canon.Lemmas.Jacobi.TensorColours.ConnectedSum

/-!
# The weight system with a representation for every circle and connected sums

The weight system of the cross product is the case of the alternating tensor of the weight system
of a structure tensor, so if only scalars commute with the matrices of a circle it turns a
connected sum along that circle into a product.

## Main results

* `Jacobi.colouredChordWeight_connectedSum`: the weight of a connected sum.
-/

noncomputable section

namespace Jacobi

open ChordDiagram

variable {K : Type*} [CommRing K] {k : ℕ} {d : Fin k → ℕ}
  {X : ∀ s, Fin 3 → Matrix (Fin (d s)) (Fin (d s)) K}

/-- The matrices of one circle form a family. -/
theorem IsSpinFamily.single (hX : IsSpinFamily X) (i : Fin k) :
    IsSpinFamily (S := Fin 1) (d := fun _ => d i) fun _ => X i :=
  fun _ => hX i

/-- If only scalars commute with the matrices of the `i`-th circle, the weight system turns a
connected sum along it into a product, up to the dimension of that representation. -/
theorem colouredChordWeight_connectedSum (hX : IsSpinFamily X) (i : Fin k)
    (hsc : ∀ Q, (∀ b, Commute Q (X i b)) → ∃ r : K, Q = r • 1)
    (a : ChordDiagram.Space K 1) (x : ChordDiagram.Space K k) :
    (d i : K) * colouredChordWeight hX (ChordDiagram.Space.connectedSum i a x) =
      colouredChordWeight (hX.single i) a * colouredChordWeight hX x := by
  have h := tensorChordWeight_connectedSum (J := fun s => Fin (d s)) (X := X)
    (isStructureTensor_epsilon K) hX i hsc a x
  rwa [Fintype.card_fin] at h

end Jacobi

end
