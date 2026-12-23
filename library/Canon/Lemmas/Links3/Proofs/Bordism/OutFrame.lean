import Canon.Lemmas.Bordism.BoundaryFrame
import Canon.Published3.Bordism.OutwardFrame

/-!
# The frame map of the outgoing end of a bordism

The proofs on spin boundaries put the outward vector of the collar before the frames of the outgoing
end of a bordism. This is the official map of oriented frame bundles.
-/

open BordismB Module

namespace Published3.Links.OutFrame

/-- The frame map of the outgoing end is the official one. -/
theorem outFrame_eq {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)
    (h : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 =
      finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))) :
    W.outFrame h = outwardFrame W :=
  rfl

end Published3.Links.OutFrame
