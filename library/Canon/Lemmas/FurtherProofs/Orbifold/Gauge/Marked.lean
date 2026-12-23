/-
Marked bundles of quaternion algebras over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedPoint
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.UnitLift
import Canon.Lemmas.FurtherProofs.Orbifold.Nonseparating
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FlatCurve
import Canon.Lemmas.FurtherProofs.Orbifold.Singular

/-!
# Marked bundles

The bundles of singular instanton homology belong to a link and an arc, or to a surface and a sheet.
The isotropy of the orbifold acts on the fibres over the link, and off the link and the arc the
bundle has a lift to the unit quaternions, which does not extend over the arc.

## Main definitions

* `FurtherProofs.Orbifold.IsMarking I w`: arcs and sheets.
* `FurtherProofs.Orbifold.QuaternionBundle.IsMarked F w O p`: marked bundles.
-/

open scoped Quaternion
open Set
open FurtherProofs.Orbifold.Official (IsFlatAt)

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {X : Type*} [TopologicalSpace X]

/-- **Arcs and sheets** in an orbifold: the singular set and the set `w` are of codimension two.  The
set `w` may end on the singular set. -/
structure IsMarking (I : ModelWithCorners ℝ E H) [OrbifoldSpace I X] (w : Set X) : Prop where
  isFlatAt_singularSet {x : X} : x ∈ singularSet I X → IsFlatAt (singularSet I X) x
  isFlatAt {x : X} : x ∈ w → x ∉ singularSet I X → IsFlatAt w x
  isNonseparating : IsNonseparating (proj ⁻¹' (singularSet I X ∪ w) : Set (Cover I X))

variable {I : ModelWithCorners ℝ E H} [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- **Marked bundles**: the isotropy acts on the fibres over the singular set.  Off this set and `w`
the bundle has the lift `p` to the unit quaternions, which does not extend over the points of
`w`. -/
structure QuaternionBundle.IsMarked (F : QuaternionBundle T) (w : Set X) {κ : Type*}
    (O : κ → Set X) (p : κ → X → ℍ[ℝ]) : Prop where
  isUnitLift : F.IsUnitLift (singularSet I X ∪ w)ᶜ O p
  isTwistedAt {x : X} : x ∈ singularSet I X → F.IsTwistedAt x
  isOddAt {x : X} : x ∈ w → x ∉ singularSet I X → F.IsOddAt O p x

end FurtherProofs.Orbifold
