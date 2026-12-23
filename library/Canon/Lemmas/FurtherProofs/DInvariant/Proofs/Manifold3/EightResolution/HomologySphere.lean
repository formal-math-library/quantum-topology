import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.EightResolution.Framing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.EightResolution.Rank

/-!
# The homology sphere bounded by the plumbing of `E₈`

At the last stage the link is an integral homology sphere and the sublevel `ρ ≤ 1` is a spin
4-manifold with this boundary and signature `8` or `-8`.

* `FurtherProofs.DInvariant.Manifold3.EightResolution.exists_resolution`
-/

open AlgebraicTopology Set Topology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3

open FurtherProofs.DInvariant

namespace EightResolution

open _root_.Manifold3.EightResolution

/-- A last stage with a framing and with second homology of rank at most eight exists. -/
theorem exists_resolution :
    ∃ T : Resolution, T.stage.IsFramed ∧ T.stage.IsRankBounded := by
  obtain ⟨S, hm, hF, hR⟩ :=
    Stage.induction (P := fun S => S.IsFramed ∧ S.IsRankBounded)
      ⟨Stage.isFramed_baseStage, isRankBounded_baseStage⟩
      fun S i hi h => ⟨Stage.isFramed_step hi h.1, Stage.isRankBounded_step S hi h.2⟩
  exact ⟨⟨S, hm⟩, hF, hR⟩

end EightResolution

end FurtherProofs.DInvariant.Manifold3
