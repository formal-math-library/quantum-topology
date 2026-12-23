/-
The laws of instanton homology hold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.OfficialSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Reversed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Proofs.TriangleLaw
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.Assembly
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.HasValues
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame

/-!
# All laws of instanton homology

Official signs at the trajectories extend to all bordisms.  So the numbers of solutions on bordisms
obey their laws.  With the surgery triangle and the values for surfaces of genus one and two they
give all laws of the instanton homology of closed three-manifolds.

## Main results

* `FurtherProofs.InstantonKnot.allLaws`: the laws.
* `FurtherProofs.InstantonKnot.triangleLaw`: the surgery triangle.
* `FurtherProofs.InstantonKnot.dualityLaw`: duality.
-/

namespace FurtherProofs.InstantonKnot

/-- **The laws of the operators** on instanton homology hold. -/
theorem allOperatorLaws : OperatorLaws := by
  obtain ⟨o₀, ho₀, -, hS⟩ := exists_isOfficial
  exact operatorLaws fun N => (hS N).imp fun _ ⟨d, τ, h, h'⟩ => ⟨d, τ, o₀ N, h, h', ho₀ N⟩

/-- **Floer's surgery triangle.** -/
theorem triangleLaw : TriangleLaw := by
  obtain ⟨o₀, ho₀, hσ, hS⟩ := exists_isOfficial
  exact triangleLaw_of_signs ho₀ hσ hS allOperatorLaws

/-- **The laws of instanton homology** hold. -/
theorem allLaws : Laws := by
  obtain ⟨o₀, ho₀, hσ, hS⟩ := exists_isOfficial
  exact (numbers ho₀ hσ hS).laws allOperatorLaws triangleLaw fun _ => exists_hasValues ho₀ hσ hS

/-- **Duality** for the two orientations of a three-manifold. -/
theorem dualityLaw : DualityLaw := by
  obtain ⟨o₀, ho₀, hσ, hS⟩ := exists_isOfficial
  obtain ⟨V⟩ := (numbers ho₀ hσ hS).nonempty_values
  exact V.dualityLaw fun A => SurgeryFrame.nonempty_orientedFrame A.orientation

end FurtherProofs.InstantonKnot
