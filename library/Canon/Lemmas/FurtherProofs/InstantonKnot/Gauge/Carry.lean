/-
Connections carried along partial diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature

/-!
# Connections on a part of a manifold

Let a part of a manifold be identified with a part of another one, with their bundles.  A connection
on the first manifold is carried to the second one, up to a change far from a given closed set.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isConnection_comp`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  [SigmaCompactSpace N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **A connection is carried along a partial diffeomorphism**, near a closed set. -/
theorem exists_isConnection_comp (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j)
    (hA : F.IsConnection A) {C : Set N} (hC : IsClosed C) (hCj : C ⊆ j.source) :
    ∃ B, F'.IsConnection B ∧ ∀ x ∈ C, B =ᶠ[𝓝 x] A ∘ j := by
  have : LocallyCompactSpace H' := I'.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H' N
  obtain ⟨U, hU, hCU, hUj⟩ := normal_exists_closure_subset hC j.open_source hCj
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) I' hC
    (hCU.trans (interior_maximal subset_closure hU))
  refine ⟨fun x => f x • A (j x), ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x i => ?_⟩,
    fun x hx => ?_⟩
  · by_cases hx : x ∈ j.source
    · exact MetricBundle.IsSmoothAt.smul f.contMDiff.contMDiffAt
        ((hj.forms.isSmoothAt_comp_iff hx).2 (hA.1.isSmoothAt _))
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hx (hUj h)] with y hy
      rw [hf0 _ hy, zero_smul, Pi.zero_apply]
  · rw [PiLp.smul_apply, Quaternion.re_smul, hA.2, smul_zero]
  · filter_upwards [eventually_nhdsSet_iff_forall.1 hf1 x hx] with y hy
    rw [hy, one_smul, Function.comp_apply]

end FurtherProofs.InstantonKnot.QuaternionBundle
