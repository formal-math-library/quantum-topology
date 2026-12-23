/-
Isomorphisms of spin-c structures are local.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderIdentification
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Prescribed

/-!
# Isomorphisms on patches

A function is an isomorphism of spin-c structures if it agrees with one near each point.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.isIso_of_nhds`
* `FurtherProofs.MonopoleKnot.SpincBundle.IsIso.of_eqOnSource`
* `FurtherProofs.MonopoleKnot.SpincBundle.IsIso.mono`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {T' : MetricFrame I' N 4}
  {i j : OpenPartialHomeomorph N M} {g : N → ℂ} {S' : SpincBundle T'} {S : SpincBundle T}

namespace SpincBundle

/-- **Isomorphisms are local.** -/
theorem isIso_of_nhds (h : T'.IsIdentification T j) (hg : ∀ x ∈ j.source, ∃ i f, x ∈ i.source ∧
    S'.IsIso S i f ∧ ∀ᶠ y in 𝓝 x, i y = j y ∧ g y = f y) : S'.IsIso S j g where
  toIsIdentification := h
  norm_eq_one x hx := by
    obtain ⟨i, f, hi, hf, he⟩ := hg x hx
    rw [he.self_of_nhds.2, hf.norm_eq_one x hi]
  isSmoothAt_iff φ x hx := by
    obtain ⟨i, f, hi, hf, he⟩ := hg x hx
    have h1 : (fun y => phase (g y) (φ (j y))) =ᶠ[𝓝 x] fun y => phase (f y) (φ (i y)) := by
      filter_upwards [he] with y hy
      rw [hy.1, hy.2]
    rw [← he.self_of_nhds.1, ← hf.isSmoothAt_iff φ x hi]
    exact ⟨fun h => h.congr_of_eventuallyEq h1.symm, fun h => h.congr_of_eventuallyEq h1⟩

/-- An isomorphism is one along a map which agrees with the given one. -/
theorem IsIso.of_eqOnSource (h : S'.IsIso S j g) (hi : i ≈ j) : S'.IsIso S i g :=
  isIso_of_nhds ((h.toIsIdentification.trivial (V := ℝ)).of_eqOnSource hi).toIsIdentification
    fun x hx => ⟨j, g, hi.source_eq ▸ hx, h, by
      filter_upwards [i.open_source.mem_nhds hx] with y hy using ⟨(hi.eqOn hy).symm, rfl⟩⟩

/-- An isomorphism, restricted to a smaller set. -/
theorem IsIso.mono (h : S'.IsIso S j g) (hs : i.source ⊆ j.source) (hi : EqOn i j i.source) :
    S'.IsIso S i g := by
  have h1 {x : N} (hx : x ∈ i.source) := hi.eventuallyEq_of_mem (i.open_source.mem_nhds hx)
  exact isIso_of_nhds (MetricBundle.IsIdentification.of_forall_exists fun x hx =>
    ⟨j, h.toIsIdentification.trivial (V := ℝ), hs hx, h1 hx⟩).toIsIdentification fun x hx =>
      ⟨j, g, hs hx, h, (h1 hx).mono fun _ hy => ⟨hy.symm, rfl⟩⟩

end SpincBundle

end FurtherProofs.MonopoleKnot
