/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.Tubes
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.Actions

/-!
# The actions on the tubes of a surface

The search for the actions on the tubes around the units of the circles is long, as is that for the
continuity of all these actions.  Here they are found once; a file that speaks of the tubes makes
them local instances.

## Main definitions

* `FurtherProofs.PushForward.tubeAction`, `FurtherProofs.PushForward.incomingTubeAction`
-/

noncomputable section

open KTheory KTheory.ConjugationTwisting
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.PushForward

attribute [local instance 10000] baseGroup baseMonoid conjugationAction powerMonoid circlesAction
  connectionAction sourceAction targetAction

variable {n : Type} [Fintype n] [DecidableEq n] (G : Subgroup (Matrix.unitaryGroup n ℂ))
  (g p m d k : ℕ)

/-- The connections of a surface form a Hausdorff space. -/
theorem t2Space_connection : T2Space (SurfaceConnection G g p m) :=
  inferInstanceAs (T2Space ((SurfaceSlot g p m → G) × (Fin m → G)))

/-- The group acts continuously on the Lie algebra times `ℝ^d`. -/
theorem continuousSMul_thom : ContinuousSMul G (ThomSpace G d) :=
  inferInstance

/-- The action on the tubes around the units of circles. -/
abbrev tubeAction : MulAction (Fin k → G) (Fin k → ThomSpace G d) :=
  inferInstance

/-- The action on the tubes around the units of the incoming circles. -/
abbrev incomingTubeAction : MulAction (Fin (m + 1) → G) (IncomingTube G p m d) :=
  Along.instMulAction

/-- The products of the action on the tubes. -/
abbrev tubeSMul : SMul (Fin k → G) (Fin k → ThomSpace G d) :=
  (tubeAction G d k).toSMul

/-- The products of the action on the maps of the circles. -/
abbrev circlesSMul : SMul (Fin k → G) (CirclePower G d k) :=
  (circlesAction G d k).toSMul

/-- The products of the action on the suspended connections. -/
abbrev connectionSMul : SMul (Fin (m + 1) → G) (SuspendedConnection G g p m d) :=
  (connectionAction G g p m d).toSMul

/-- The products of the action on the normal spaces at the source. -/
abbrev sourceSMul : SMul (Fin (m + 1) → G) (SourceNormal G g p m d) :=
  (sourceAction G g p m d).toSMul

/-- The products of the action on the normal spaces at the target. -/
abbrev targetSMul : SMul (Fin (m + 1) → G) (TargetNormal G g p m d) :=
  (targetAction G g p m d).toSMul

/-- The products of the action on the incoming tubes. -/
abbrev incomingTubeSMul : SMul (Fin (m + 1) → G) (IncomingTube G p m d) :=
  (incomingTubeAction G p m d).toSMul

attribute [local instance 10000] tubeAction incomingTubeAction tubeSMul circlesSMul connectionSMul
  sourceSMul targetSMul incomingTubeSMul

-- actions of the whole unitary group are searched for in vain
attribute [local instance 0] Subgroup.continuousSMul

/-- The action on the tubes around the units of circles is continuous. -/
theorem continuousSMul_tube : ContinuousSMul (Fin k → G) (Fin k → ThomSpace G d) :=
  inferInstance

attribute [local instance 10000] continuousSMul_tube

/-- The action on the tubes around the units of the incoming circles is continuous. -/
theorem continuousSMul_incomingTube :
    ContinuousSMul (Fin (m + 1) → G) (IncomingTube G p m d) :=
  inferInstance

/-- The action on the connections of circles is continuous. -/
theorem continuousSMul_circles : ContinuousSMul (Fin k → G) (CirclePower G d k) :=
  inferInstance

/-- The action on the connections of a surface is continuous. -/
theorem continuousSMul_connection :
    ContinuousSMul (Fin (m + 1) → G) (SuspendedConnection G g p m d) :=
  inferInstance

/-- The action on the normal space of the connections is continuous. -/
theorem continuousSMul_source : ContinuousSMul (Fin (m + 1) → G) (SourceNormal G g p m d) :=
  inferInstance

/-- The action on the thickening of the outgoing circles is continuous. -/
theorem continuousSMul_target : ContinuousSMul (Fin (m + 1) → G) (TargetNormal G g p m d) :=
  inferInstance

end FurtherProofs.PushForward
