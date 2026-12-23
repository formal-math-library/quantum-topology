import Canon.Lemmas.FurtherTheory.PointDefects.PuncturedStrata
import Canon.Lemmas.FurtherTheory.TrivialRT.PointAlgebra.Connected

/-!
# The triangles of the surface in a ball without two smaller balls are joined

## Main results

* `FurtherTheory.EulerRT.surfaceJoined_of_isTwicePunctured`: the surface in the middle of a ball
  without two smaller balls is connected.
-/

universe u

open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Ribbonisation

namespace FurtherTheory.EulerRT

variable {k : Type u} [Field k]

/-- **The surface in the middle of a ball** stays connected when two smaller balls are removed. -/
theorem surfaceJoined_of_isTwicePunctured {τ : SurfaceLabel k} {S : DefectObj (eulerRTData k)}
    {B : DefectBordism (DefectObj.empty _) S} (hB : IsStratumBall B ⟨2, τ⟩)
    {W : DefectBordism (S.tensor S) S} (hW : IsTwicePunctured B.toHom W.toHom)
    (t t' : SurfaceCell W.complex) : SurfaceJoined W.complex ∅ t t' := by
  have hl (t : SurfaceCell W.complex) : W.complex.label t.cell = some ⟨2, τ⟩ := by
    rcases eq_or_lt_of_isTwicePunctured hB hW t.label_eq with h | h
    · exact t.label_eq.trans (congrArg some h)
    · exact absurd h (lt_irrefl _)
  exact surfaceJoined_of_reflTransGen (hl t)
    (isConnectedStratum_of_isTwicePunctured le_rfl hB hW t.cell t'.cell (hl t) (hl t'))
    subset_rfl subset_rfl

end FurtherTheory.EulerRT
