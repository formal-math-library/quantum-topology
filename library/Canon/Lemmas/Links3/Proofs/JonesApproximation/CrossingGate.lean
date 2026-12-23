import Canon.Lemmas.JonesApproximation.Circuit.PathGate
import Canon.Published3.JonesApproximation.CrossingGate

/-!
# The gates of a crossing in the path model

`JonesApproximation.pathGate` writes a triple of vertices on three blocks of wires. On the walks it
is the gate `Published3.PathModel.crossingGate` of a crossing for this code, and the inverse of this
gate for the opposite crossing.

## Main results

* `Published3.Links.CrossingGate.tlBits_eq`: the generators agree.
* `Published3.Links.CrossingGate.pathGate_eq`: the gates agree on the walks.
-/

open JonesApproximation

namespace Published3.Links.CrossingGate

/-- The code of a triple of vertices on three blocks of wires. -/
def blockCode (r : ℕ) : (Fin 3 → Fin r) ↪ (Fin (3 * r) → Bool) :=
  ⟨vertexBits r 3, vertexBits_injective r 3⟩

/-- **The Temperley–Lieb generators agree** for the code on blocks of wires. -/
theorem tlBits_eq (r : ℕ) : tlBits r = PathModel.encodedGenerator (blockCode r) := by
  have h : codeMatrix (vertexBits r 3) = (1 : Matrix _ _ ℂ).submatrix id (blockCode r) := rfl
  rw [tlBits, h, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  rfl

open scoped Classical in
/-- **The gates of a crossing agree** on the bit strings that stand for a walk: there
`pathGate r false` is the gate of a crossing and `pathGate r true` that of the opposite crossing. On
all other bit strings they are scalars, where the gates of the crossings are the identity. -/
theorem pathGate_eq (r : ℕ) (b : Bool) : pathGate r b =
    (if b then (PathModel.crossingGate (blockCode r))⁻¹ else PathModel.crossingGate (blockCode r) :
      Matrix.unitaryGroup _ ℂ) * Matrix.diagonal fun x =>
        if x ∈ PathModel.walkWords (blockCode r) then 1
        else if b then JonesRep.kauffmanA r else (JonesRep.kauffmanA r)⁻¹ := by
  ext x y
  rw [Matrix.mul_diagonal, pathGate_apply, tlBits_eq]
  have h : starRingEnd ℂ (PathModel.encodedGenerator (blockCode r) y x) =
      PathModel.encodedGenerator (blockCode r) x y :=
    congrFun (congrFun (PathModel.star_encodedGenerator (blockCode r)) x) y
  have hA : starRingEnd ℂ (JonesRep.kauffmanA r) = (JonesRep.kauffmanA r)⁻¹ :=
    JonesRep.star_kauffmanA r
  by_cases hy : y ∈ PathModel.walkWords (blockCode r) <;> rcases eq_or_ne y x with rfl | hxy <;>
    cases b <;> simp [PathModel.crossingGate, PathModel.encodedGenerator_of_notMem,
      Matrix.star_apply, Ne.symm, *]

end Published3.Links.CrossingGate
