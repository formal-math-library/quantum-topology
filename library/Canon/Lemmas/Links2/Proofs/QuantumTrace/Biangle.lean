import Canon.Lemmas.Links2.Proofs.TemperleyLieb.CapCup
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.TensorSpace
import Canon.Lemmas.Links2.Proofs.VirtualTangle.Bracket
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.BiangleValue
import Canon.Published2.TemperleyLieb.Crossing

/-!
# The matrices of tangles in a biangle

The quantum trace of a biangle gives a number to a tangle with signs at its ends.  The proofs put
these numbers into a matrix, a sum over the smoothings of the crossings of a code with the skein
parameter `A = ω⁻²`.  Officially the same matrix is made in two steps: the diagram has a bracket, a
combination of Temperley–Lieb diagrams, and every such combination acts on tensor powers by the form
of the biangle.  The official matrices act on columns, those of the proofs on rows.

## Main results

* `Published2.Links.QuantumTrace.crossMatrix_eq`: the matrix of a crossing.
* `Published2.Links.QuantumTrace.biangleMatrix_toUnoriented`, `biangleMatrix_eq`: the matrix of a
  plane tangle diagram.
-/

noncomputable section

open Canon Canon.QuantumTrace Canon.UnorientedVirtualTangleDiagram Published3.TemperleyLieb

namespace Published2.Links.QuantumTrace

variable {R : Type*} [CommRing R] (ω : Rˣ) {n m : ℕ}

/-- The form of a biangle on the signs: an arc at the bottom edge has the value `ω` for `-` at its
lower and `+` at its higher end, `-ω⁵` for `+` and `-`, and `0` for equal signs. -/
def biangleForm : GL ℤˣ R :=
  TemperleyLieb.formUnit (isSnakePair_biangle ω)

/-- **The matrices of crossings agree**: for every number of strands, every place and both kinds of
crossing, the matrix of a crossing in a biangle is that of the official crossing of the
Temperley–Lieb algebra, at `A = ω⁻²` or at `A = ω²`, transposed. -/
theorem crossMatrix_eq (o : Bool) (i : Fin (m + 1)) :
    crossMatrix ω o i = (LinearMap.toMatrix' (tensorMap (m := m + 2) (n := m + 2) (biangleForm ω)
      (Published2.TemperleyLieb.crossing (smoothingWeight ω o) (n := m + 2) i
        (by omega)))).transpose := by
  have hi := Nat.le_of_lt_succ i.isLt
  have h1 : PlanarMatching.weightMatrix (cupWeight ω) (capWeight ω) (PlanarMatching.capAt i) *
      PlanarMatching.weightMatrix (cupWeight ω) (capWeight ω) (PlanarMatching.cupAt i) =
        (tensorMatrix (biangleForm ω)
          (TemperleyLiebB.Diagram.cupCap (n := m + 2) i (by omega))).transpose := by
    rw [TemperleyLieb.weightMatrix_eq_tensorMatrix (isSnakePair_biangle ω),
      TemperleyLieb.weightMatrix_eq_tensorMatrix (isSnakePair_biangle ω),
      TemperleyLieb.matchingEquiv_capAt, TemperleyLieb.matchingEquiv_cupAt,
      ← (TemperleyLiebB.Diagram.capAt_comp_cupAt i hi).1, tensorMatrix_comp_cupAt,
      Matrix.transpose_mul]
    rfl
  have h2 : tensorMap (m := m + 2) (n := m + 2) (biangleForm ω)
      (Published2.TemperleyLieb.crossing (smoothingWeight ω o) (n := m + 2) i (by omega)) =
        tensorMap (biangleForm ω)
          ((smoothingWeight ω o : R) • Finsupp.single (TemperleyLiebB.Diagram.id (m + 2)) 1 +
            (((smoothingWeight ω o)⁻¹ : Rˣ) : R) • Finsupp.single
              (TemperleyLiebB.Diagram.cupCap (n := m + 2) i (by omega)) 1) := rfl
  rw [h2, map_add, map_smul, map_smul, crossMatrix, h1, tensorMap_id, tensorMap_single, one_smul,
    map_add, map_smul, map_smul, LinearMap.toMatrix'_id, LinearMap.toMatrix'_toLin',
    Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one]
  rfl

/-- **The matrices of tangles agree**: for every plane tangle diagram, the matrix in a biangle is
that of the official bracket at `q = -A²`, transposed, times a factor `A` for each crossing, where
`A = ω⁻²`. -/
theorem biangleMatrix_toUnoriented (T : TangleB.PD n m) :
    biangleMatrix ω T.toUnoriented = (smoothingWeight ω true : R) ^ T.numCrossings •
      (LinearMap.toMatrix' (tensorMap (biangleForm ω) (Finsupp.mapRange
        (LaurentPolynomial.eval₂ (Int.castRingHom R) (-smoothingWeight ω true ^ 2)) (map_zero _)
          T.bracket))).transpose := by
  rw [biangleMatrix_eq_weightMap,
    TemperleyLieb.weightMap_eq_officialMatrix (isSnakePair_biangle ω), TemperleyLieb.officialMatrix]
  change (LinearMap.toMatrix' (tensorMap (m := n) (n := m) _ (TemperleyLieb.homEquiv _ n m
    _))).transpose = _
  rw [VirtualTangle.homEquiv_matchingSum T (-smoothingWeight ω true ^ 2)]
  · exact congrArg Matrix.transpose
      ((LinearMap.toMatrix'.toLinearMap ∘ₗ tensorMap (biangleForm ω)).map_smul _ _)
  · rw [← Units.val_neg, ← Units.val_mul]
    exact congrArg Units.val (by simp [smoothingWeight, sq, mul_assoc])
  · rw [loopValue_biangle]
    simp [smoothingWeight]
    ring

/-- The matrix of a planar code in a biangle is that of the official bracket of the diagram with
this code.  The other codes are not those of tangles in a biangle. -/
theorem biangleMatrix_eq (D : UnorientedVirtualTangleDiagram (n + m)) (h : D.IsPlanar) :
    biangleMatrix ω D = (smoothingWeight ω true : R) ^ D.numCrossings •
      (LinearMap.toMatrix' (tensorMap (biangleForm ω) (Finsupp.mapRange
        (LaurentPolynomial.eval₂ (Int.castRingHom R) (-smoothingWeight ω true ^ 2)) (map_zero _)
          (VirtualTangle.ofUnoriented D h).bracket))).transpose :=
  (congrArg (biangleMatrix ω) (VirtualTangle.toUnoriented_ofUnoriented D h)).symm.trans
    (biangleMatrix_toUnoriented ω _)

end Published2.Links.QuantumTrace
