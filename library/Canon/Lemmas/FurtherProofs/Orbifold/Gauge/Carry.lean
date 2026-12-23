/-
Connections over orbifolds carried along identifications.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationForms

/-!
# Connections on a part of an orbifold

Let a part of an orbifold be identified with a part of another one, with their bundles.  A
connection on the first orbifold is carried to the second one, up to a change far from a given
closed set.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isConnection_comp`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] [T2Space X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **A connection is carried along an identification**, near a closed set. -/
theorem exists_isConnection_comp (hj : F'.IsIdentification F.toMetricBundle j)
    (hA : F.IsConnection A) {C : Set X'} (hC : IsClosed C) (hCj : C ⊆ j.source) :
    ∃ B, F'.IsConnection B ∧ ∀ x ∈ C, B =ᶠ[𝓝 x] A ∘ j := by
  have := locallyCompactSpace_quotient I' X'
  have := sigmaCompactSpace_quotient I' X'
  obtain ⟨U, hU, hCU, hUj⟩ := normal_exists_closure_subset hC j.open_source hCj
  obtain ⟨f, hf, hf1, hf0, -⟩ := exists_isSmoothFunction_one_nhds I' hC
    (hCU.trans (interior_maximal subset_closure hU))
  refine ⟨fun x => f x • A (j x), ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x i => ?_⟩,
    fun x hx => ?_⟩
  · by_cases hx : x ∈ j.source
    · exact MetricBundle.IsSmoothAt.smul (ContMDiff.contMDiffAt hf)
        ((hj.forms.isSmoothAt_comp_iff hx).2 (hA.1.isSmoothAt _))
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hx (hUj h)] with y hy
      rw [hf0 _ hy, zero_smul, Pi.zero_apply]
  · rw [PiLp.smul_apply, Quaternion.re_smul, hA.2, smul_zero]
  · filter_upwards [eventually_nhdsSet_iff_forall.1 hf1 x hx] with y hy
    rw [hy, one_smul, Function.comp_apply]

end FurtherProofs.Orbifold.QuaternionBundle
