/-
Automorphisms of bundles over orbifolds which are gauge transformations near each point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Inner
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerOver

/-!
# Automorphisms which are inner near each point

An automorphism of a bundle of quaternion algebras which is a gauge transformation near each point
of a simply connected open set is a gauge transformation over the set.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.mem_innerOver_of_forall`
-/

open scoped Manifold Quaternion Topology

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n}
  {F : QuaternionBundle T} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- An automorphism which is inner near each point of a simply connected open set is inner over the
set. -/
theorem QuaternionBundle.mem_innerOver_of_forall {R : Set M} (hR : IsOpen R)
    [SimplyConnectedSpace R] (hU : U ∈ F.automorphisms)
    (h : ∀ x ∈ R, ∃ O ∈ 𝓝 x, U ∈ F.innerOver O) : U ∈ F.innerOver R := by
  obtain ⟨s, hs, hsR, hsU⟩ := F.exists_isSmoothAt_conj_of_eventually hR (U := U) fun x hx => by
    obtain ⟨O, hO, -, s, hs⟩ := h x hx
    exact ⟨s, Filter.mem_of_superset hO hs⟩
  exact ⟨hU, s, fun x hx => ⟨hsR x hx, hs x, hsU x hx⟩⟩

end FurtherProofs.Orbifold
