/-
Automorphisms of a bundle over an orbifold on a neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerLines

/-!
# Automorphisms on necks

On a neck an automorphism of a bundle is a path of automorphisms of the bundle over the slice.  Near
the middle it does not depend on the time, up to a gauge transformation.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_static_neck`
-/

open scoped Manifold Quaternion Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : SliceDatum J}

/-- **Automorphisms are static near the middle of a neck**, up to a gauge transformation. -/
theorem exists_static_neck {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ F.automorphisms)
    {c : OpenPartialHomeomorph (ℝ × N.Slice) M}
    (hc : N.bundle.cylinder.AgreesAlong F.toMetricBundle c) (h0 : ∀ y, (0, y) ∈ c.source) :
    ∃ v : ℝ × N.Slice → ℍ[ℝ], ∃ u ∈ N.bundle.automorphisms, ∃ δ > 0, ∀ t, |t| < δ → ∀ y,
      (t, y) ∈ c.source ∧ N.bundle.cylinder.IsSmoothAt v (t, y) ∧ ‖v (t, y)‖ = 1 ∧
        ∀ q, U (c (t, y)) q = v (t, y) * u y q * (v (t, y))⁻¹ := by
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∀ t ∈ Ioo (-δ) δ, ∀ y, (t, y) ∈ c.source := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ (univ : Set N.Slice), (t, y) ∈ c.source :=
      isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
        c.open_source.mem_nhds (h0 y)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨δ, hδ, fun t ht y => h2 (by simpa [abs_lt] using ht) y (mem_univ y)⟩
  obtain ⟨v, hv⟩ := exists_eq_conj_slice hc.isCovered (fun _ _ _ => rfl) hU isOpen_Ioo
    ordConnected_Ioo isOpen_univ (fun p hp => h1 p.1 hp.1 p.2) (t := 0) ⟨neg_lt_zero.2 hδ, hδ⟩
  exact ⟨v, fun y => U (c (0, y)), slice_mem_automorphisms hc.isCovered h0 hU, δ, hδ, fun t ht y =>
    ⟨h1 t (abs_lt.1 ht) y, hv (t, y) ⟨abs_lt.1 ht, trivial⟩⟩⟩

end FurtherProofs.Orbifold.QuaternionBundle
