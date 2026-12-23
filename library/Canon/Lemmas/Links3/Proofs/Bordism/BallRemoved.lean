import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Published3.Bordism.BallRemoved

/-!
# Cutting a ball out of a bordism

A puncture of a bordism with empty source (`BordismB.IsPuncture`) is what remains when an embedded
ball is cut out, in the sense of the official `Published3.IsBallCutOut`. The official notion also
names the inclusion of what remains.

## Main result

* `Published3.Links.isPuncture_iff`: the two notions agree.
-/

namespace Published3.Links

open BordismB

variable {m : ℕ} {N : ClosedOrientedManifold m} {W : BordismB (ClosedOrientedManifold.empty m) N}
  {V : BordismB (ClosedOrientedManifold.sphere m) N}
  {b : EuclideanSpace ℝ (Fin (m + 1)) → W.carrier}

/-- **A puncture is what remains when an embedded ball is cut out.** -/
theorem isPuncture_iff : IsPuncture W b V ↔ ∃ ι, IsBallCutOut W b V ι :=
  ⟨fun ⟨⟨h1, h2, h3⟩, ι, h4, h5, h6, h7⟩ => ⟨ι, ⟨h2, h1, h3⟩, ⟨h4, h5⟩, h6, h7⟩,
    fun ⟨ι, ⟨h2, h1, h3⟩, ⟨h4, h5⟩, h6, h7⟩ => ⟨⟨h1, h2, h3⟩, ι, h4, h5, h6, h7⟩⟩

end Published3.Links
