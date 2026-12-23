/-
Parametrisations of orbits by compact sets.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.GaugeAction
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Separation
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.OrbitSpace

/-!
# Parametrisations of orbits by compact sets

If a continuous family over a compact set meets each orbit at most once and the orbits near one of
its points, then it meets them near this point.  Here the space of orbits has to be separated.  This
is so for the classes of solutions.

## Main results

* `FurtherProofs.InstantonKnot.eventually_exists_smul_eq`: the orbits near a point.
* `FurtherProofs.InstantonKnot.Problem.SolutionSpace.t2Space_orbitSpace`: the classes of solutions
  are separated.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Families over compact sets** meet the orbits near a point near this point, if they meet these
orbits. -/
theorem eventually_exists_smul_eq {G S Θ : Type*} [Group G] [MulAction G S] [PseudoEMetricSpace S]
    [IsIsometricSMul G S] [T2Space (OrbitSpace G S)] [TopologicalSpace Θ] {K : Set Θ} {γ : Θ → S}
    (hK : IsCompact K) (hγ : ContinuousOn γ K)
    (hinj : ∀ s ∈ K, ∀ t ∈ K, (∃ g : G, g • γ s = γ t) → s = t) {s : Θ} (hs : s ∈ K)
    (hnear : ∀ᶠ y in 𝓝 (γ s), ∃ u ∈ K, ∃ g : G, g • γ u = y) {N : Set Θ} (hN : N ∈ 𝓝 s) :
    ∀ᶠ y in 𝓝 (γ s), ∃ t ∈ N, ∃ g : G, g • γ t = y := by
  have := isCompact_iff_compactSpace.1 hK
  let f (u : K) : OrbitSpace G S := .mk (γ u)
  have hf : Topology.IsClosedEmbedding f :=
    (OrbitSpace.continuous_mk.comp (continuousOn_iff_continuous_domRestrict.1 hγ)).isClosedEmbedding
      fun s t h => Subtype.ext (hinj s s.2 t t.2 (OrbitSpace.mk_eq_iff.1 h))
  have h1 : Subtype.val ⁻¹' N ∈ 𝓝 (⟨s, hs⟩ : K) := continuous_subtype_val.continuousAt hN
  rw [hf.nhds_eq_comap] at h1
  obtain ⟨O, hO, hON⟩ := h1
  filter_upwards [hnear, OrbitSpace.continuous_mk.continuousAt hO] with y ⟨u, hu, g, hg⟩ hy
  refine ⟨u, hON (show f ⟨u, hu⟩ ∈ O from ?_), g, hg⟩
  rwa [show f ⟨u, hu⟩ = .mk y from OrbitSpace.mk_eq_iff.2 ⟨g, hg⟩]

namespace Problem.SolutionSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ] [Zero Φ]
  {P : Problem F.theory Λ Φ} {K : Set (Λ × (M → FormSpace))} [P.IsInvariant K]

/-- **The classes of solutions are separated.** -/
instance t2Space_orbitSpace : T2Space (OrbitSpace F.boundedGaugeGroup (P.SolutionSpace K)) := by
  have : T0Space (OrbitSpace F.boundedGaugeGroup (P.SolutionSpace K)) := ⟨fun ζ ζ' h => by
    obtain ⟨x, rfl⟩ := ζ.exists_mk_eq
    obtain ⟨y, rfl⟩ := ζ'.exists_mk_eq
    have h0 (n : ℕ) : ∃ g : F.boundedGaugeGroup, edist (g • x) y < (n + 1 : ℝ≥0∞)⁻¹ :=
      OrbitSpace.edist_mk_lt_iff.1 (h.edist_eq_zero.trans_lt (by simp))
    choose g hg using h0
    have hlim : Tendsto (fun n => edist (g n • x) y) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by exact_mod_cast (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero)
        (fun _ => zero_le) fun n => (hg n).le
    refine OrbitSpace.mk_eq_iff.2 (exists_smul_eq_iff.2 ⟨?_, ?_⟩)
    · exact edist_le_zero.1 (ge_of_tendsto' hlim fun n => le_max_left _ _)
    · refine QuaternionBundle.isGaugeEquivalent_of_tendsto x.isSolution.isField.1.1
        y.isSolution.isField.1.1 (u := fun n => ((g n)⁻¹).1.1) (fun K _ => .of_forall fun n p _ =>
          ⟨((g n)⁻¹).1.2.1.isSmoothAt p, ((g n)⁻¹).1.2.2 p⟩) fun K _ => ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
        fun n => (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      rw [edist_eq]
      exact (le_max_left _ _).trans (le_max_right _ _)⟩
  infer_instance

end Problem.SolutionSpace

end FurtherProofs.InstantonKnot
