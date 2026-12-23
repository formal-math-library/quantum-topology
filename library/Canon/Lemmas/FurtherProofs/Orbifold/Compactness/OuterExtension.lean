/-
Extension of gauge transformations from a small hole in an orbifold to its whole complement.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.Orbifold.Strata

/-!
# Extending gauge transformations from a hole to infinity over orbifolds

A gauge transformation that is defined near a small hole in an orbifold may have non-zero degrees on
the boundary of the hole and on its strata.  If the stratum of the hole goes to infinity, then it
still extends to the whole complement of the hole, after it is changed by a gauge transformation
which is defined in the hole too: the degrees are carried to infinity along the stratum.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.ExtendsFrom`: gauge transformations extend from small
  holes at a point.
* `FurtherProofs.Orbifold.QuaternionBundle.HasOuterExtension`: moreover the point is not isolated
  in its stratum.
-/

open scoped Quaternion Topology

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- Gauge transformations `v` which are defined near `s`, except on a small set `K` around `s`,
extend to gauge transformations outside of `K`, up to gauge transformations `g` which are defined on
`K` too. -/
def ExtendsFrom (F : QuaternionBundle T) (s : X) : Prop :=
  ∀ N ∈ 𝓝 s, ∃ B ∈ 𝓝 s, B ⊆ N ∧ ∀ K ⊆ B, ∀ v : X → ℍ[ℝ],
    (∀ x ∈ N \ K, F.IsSmoothAt v x ∧ ‖v x‖ = 1) →
      ∃ V g : X → ℍ[ℝ], (∀ x ∉ K, F.IsSmoothAt V x ∧ ‖V x‖ = 1) ∧
        (∀ x ∈ B, F.IsSmoothAt g x ∧ ‖g x‖ = 1) ∧ ∀ x ∈ B \ K, V x = v x * g x

/-- The stratum of `s` has other points near `s`, and gauge transformations extend from small holes
at `s`. -/
structure HasOuterExtension (F : QuaternionBundle T) (s : X) : Prop where
  not_isClopenOnStrata : ¬IsClopenOnStrata I {s}
  exists_extension : F.ExtendsFrom s

end FurtherProofs.Orbifold.QuaternionBundle
