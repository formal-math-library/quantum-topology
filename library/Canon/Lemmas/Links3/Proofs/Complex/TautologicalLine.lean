import Canon.Lemmas.Links3.Proofs.Complex.FubiniStudyForm
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Tower.LineClass

/-!
# The class of the tautological line

A projective bundle over a complex manifold carries the tautological line, which the charts of the
proof span by holomorphic vectors.  The form of the proof for this line is in each chart the
Fubini–Study form of the spanning vector, without the official factor `1 / 4 π`.

## Main result

* `Published3.Links.TautologicalLine.alternating_lineClass`
-/

open HodgeRiemann

namespace Published3.Links.TautologicalLine

open CoordinateForms

variable {ι m : Type} [Fintype ι] [Fintype m] {d r : ℕ} {X : ChartAtlas ι d}

/-- **The class of the tautological line.**  In the chart `p` of a projective bundle it is `4 π`
times the Fubini–Study form of the vector that spans the line. -/
theorem alternating_lineClass (F : X.ProjectiveFrame m r) (p : ι × Fin (r + 1))
    (z : Fin (d + r) → ℂ) : alternating 2 (F.lineClass p z) = (4 * Real.pi) •
      fubiniStudyForm (Fin (d + r) → ℂ) (fun y => WithLp.toLp 2 (F.line p y)) z := by
  have h (y : Fin (d + r) → ℂ) :
      ‖WithLp.toLp 2 (F.lineVec p y)‖ = ‖WithLp.toLp 2 (F.line p y)‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact congrArg _ ((Fintype.equivFin m).symm.sum_comp fun i => ‖F.line p y i‖ ^ 2)
  rw [ChartAtlas.ProjectiveFrame.lineClass, FubiniStudyForm.alternating_fsForm, fubiniStudyForm,
    fubiniStudyForm, funext fun y => congrArg (fun x => Real.log (x ^ 2)) (h y)]

end Published3.Links.TautologicalLine
