import Canon.Lemmas.Braid.Homological.Transfer
import Canon.Published3.Braid.MarkedDiscPairMap

/-!
# Homeomorphisms between discs with marked points

`Braid.IsPunctureMap` and `Published3.IsMarkedDiscMap` are the same condition, and the two maps that
such a homeomorphism induces on unordered pairs of points are equal.

## Main results

* `isPunctureMap_iff`, `configMap_eq`.
-/

open Braid Metric

namespace Published3.Links.MarkedDiscMap

variable {P Q : Finset (ball (0 : ℂ) 1)} {φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}

/-- The two notions of a homeomorphism that carries one disc with marked points to another are the
same. -/
theorem isPunctureMap_iff : IsPunctureMap P Q φ ↔ IsMarkedDiscMap P Q φ :=
  Iff.rfl

/-- The induced maps of unordered pairs of points are equal. -/
theorem configMap_eq (hφ : IsPunctureMap P Q φ) :
    hφ.configMap = (isPunctureMap_iff.1 hφ).pairMap := by
  ext c
  induction c using Quotient.inductionOn with
  | _ w => rfl

end Published3.Links.MarkedDiscMap
