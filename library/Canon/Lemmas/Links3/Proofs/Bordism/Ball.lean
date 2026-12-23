/-
Balls of a bordism and embedded balls of its manifold.
-/
import Canon.Lemmas.Bordism.StableInvariance.Ball
import Canon.Published3.Manifold.EmbeddedBall

/-!
# Balls of a bordism

The balls of a bordism that are used in the proof that a field theory sees only the stable type of
a manifold, `BordismB.IsBall`, are the embedded balls of the oriented manifold of the bordism,
`Published3.IsEmbeddedBall`.
-/

namespace Published3.Links.Ball

/-- **The balls of a bordism are the embedded balls of its oriented manifold.** -/
theorem isBall_iff_isEmbeddedBall {m : ℕ} {M N : BordismB.ClosedOrientedManifold m}
    (W : BordismB M N) (i : EuclideanSpace ℝ (Fin (m + 1)) → W.carrier) :
    W.IsBall i ↔ IsEmbeddedBall W.orientation i :=
  and_left_comm

end Published3.Links.Ball
