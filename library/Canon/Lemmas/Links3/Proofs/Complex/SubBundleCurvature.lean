/-
The class of a sub bundle with echelon frames and the Fubini–Study form of its minors.
-/
import Canon.Lemmas.Links3.Proofs.Complex.FubiniStudyForm
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.SubBundle

/-!
# The class of a sub bundle

The proof of the Hodge-Riemann relations represents the class of a sub bundle by the two-form
`dd^c log ‖v‖²`, in which the coordinates of `v` are the minors of a holomorphic frame.  It is `4 π`
times the official Fubini–Study form of `v`.

## Main result

* `Published3.Links.SubBundleCurvature.alternating_curvature`: the agreement, in every chart.
-/

open HodgeRiemann.Configuration

namespace Published3.Links.SubBundleCurvature

open CoordinateForms

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V]
  {c : HodgeRiemann.Configuration X V} {h : c.IsValid} {hn : c.IsNested}

/-- **The class of a sub bundle** is, up to the factor `4 π`, the official Fubini–Study form of the
vector of the minors of its frame, in every chart. -/
theorem alternating_curvature (B : EchelonBundle h hn) (σ : c.PickIndex) (z : Fin c.nodeDim → ℂ) :
    alternating 2 (B.curvature σ z) = (4 * Real.pi) •
      fubiniStudyForm (Fin c.nodeDim → ℂ) (fun y => WithLp.toLp 2 (B.minors σ y)) z :=
  FubiniStudyForm.alternating_fsForm (B.minors σ) z

end Published3.Links.SubBundleCurvature
