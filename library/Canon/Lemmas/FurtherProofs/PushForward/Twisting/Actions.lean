/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.SurfaceTube

/-!
# The actions on the spaces of a surface

For a group of unitary matrices the search for the actions of its powers on the connections of a
surface and on their normal spaces is long.  Here they are found once; a file that speaks of these
spaces makes them local instances.

## Main definitions

* `FurtherProofs.PushForward.connectionAction`, `FurtherProofs.PushForward.circlesAction`,
  `FurtherProofs.PushForward.sourceAction`, `FurtherProofs.PushForward.targetAction`
-/

noncomputable section

open KTheory KTheory.ConjugationTwisting

namespace FurtherProofs.PushForward

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (Matrix.unitaryGroup n ℂ))
  (g p m d k : ℕ)

/-- The group of matrices. -/
abbrev baseGroup : Group G :=
  inferInstance

/-- The monoid of matrices. -/
abbrev baseMonoid : Monoid G :=
  (baseGroup G).toMonoid

/-- Its action on itself by conjugation. -/
abbrev conjugationAction : MulAction G (Conjugation G) :=
  Conjugation.instMulAction

attribute [local instance 10000] baseGroup baseMonoid conjugationAction

/-- The powers of the group. -/
abbrev powerMonoid : Monoid (Fin k → G) :=
  inferInstance

attribute [local instance 10000] powerMonoid

/-- The action on the connections of circles. -/
abbrev circlesAction : MulAction (Fin k → G) (CirclePower G d k) :=
  inferInstance

/-- The action on the connections of a surface. -/
abbrev connectionAction : MulAction (Fin (m + 1) → G) (SuspendedConnection G g p m d) :=
  inferInstance

/-- The action on the normal space of the connections. -/
abbrev sourceAction : MulAction (Fin (m + 1) → G) (SourceNormal G g p m d) :=
  inferInstance

/-- The action on the thickening of the outgoing circles. -/
abbrev targetAction : MulAction (Fin (m + 1) → G) (TargetNormal G g p m d) :=
  inferInstance

end FurtherProofs.PushForward
