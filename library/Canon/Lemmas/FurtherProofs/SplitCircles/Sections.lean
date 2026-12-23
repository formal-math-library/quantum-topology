/-
Smooth sections in split coordinates.
-/
import Canon.Lemmas.FurtherProofs.SplitCircles.Descent

/-!
# Sections along flat sheets

A smooth section of a bundle is a smooth function along a flat sheet.  In split coordinates of an
orbifold this function is twisted, and the derivative for a connection is the derivative for the
connection in the coordinates.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFlatSheet.contDiffOn_comp`: smooth sections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFlatSheet.pullForm_covForm`: derivatives for a
  connection.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.isTwisted`: twisted functions from sections.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Filter

noncomputable section

namespace FurtherProofs

namespace InstantonKnot.QuaternionBundle.IsFlatSheet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set V} {q : V → N} {U : V → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (h : F.IsFlatSheet s q U) {u : N → ℍ[ℝ]}
include h

/-- **Smooth sections are smooth functions along a flat sheet.** -/
theorem contDiffOn_comp (hu : F.IsSmooth u) : ContDiffOn ℝ ∞ (fun p => U p (u (q p))) s := by
  intro p hp
  have hs := h.isOpen.mem_nhds hp
  have h1 (c : ℍ[ℝ]) : ContDiffAt ℝ ∞ (fun p => ⟪c, U p (u (q p))⟫) p := by
    obtain ⟨σ, h1, h2⟩ := h.isParallelAlong c ⟨p, hp⟩
    have h3 : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ⟪σ y, u y⟫) (q p) :=
      MetricBundle.isSmoothAt_trivial.1 (F.isParallelPairing_inner.isSmoothAt h1.self_of_nhds.1
        (hu.isSmoothAt _))
    refine (h3.comp p (h.contMDiffOn.contMDiffAt hs)).contDiffAt.congr_of_eventuallyEq ?_
    have h4 : ∀ᶠ z in 𝓝 p, (U z).symm c = σ (q z) := by
      rw [← map_nhds_subtype_coe_eq_nhds hp hs]
      exact h2
    filter_upwards [h4] with z hz
    rw [Function.comp_apply, ← hz, ← (U z).inner_map_map ((U z).symm c),
      LinearIsometryEquiv.apply_symm_apply]
  refine ContDiffAt.contDiffWithinAt ?_
  have h2 : ContDiffAt ℝ ∞ (fun p => ∑ i, ⟪stdOrthonormalBasis ℝ ℍ[ℝ] i, U p (u (q p))⟫ •
    stdOrthonormalBasis ℝ ℍ[ℝ] i) p := .sum fun i _ => (h1 _).smul contDiffAt_const
  simpa only [OrthonormalBasis.sum_repr'] using h2

/-- **The derivative of a section for a connection**, along a flat sheet. -/
theorem pullForm_covForm [FiniteDimensional ℝ V] {p : V} (hp : p ∈ s)
    (A : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (v : V) :
    T.pullForm q U (F.covForm A u) p v = T.pullForm q U (F.gradient u) p v +
      ⁅T.pullForm q U A p v, U p (u (q p))⁆ := by
  have h1 (a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : T.pullForm q U a p v =
      U p (∑ i, T.coeff i (q p) (mfderiv 𝓘(ℝ, V) I q p v) • a (q p) i) :=
    congrArg (U p) (T.value_apply _ _ _)
  rw [h1, h1, h1, Ring.lie_def, ← h.map_mul _ _ hp, ← h.map_mul _ _ hp, ← map_sub, ← map_add,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine congrArg (U p) (Finset.sum_congr rfl fun i _ => ?_)
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, ← smul_add]
  rfl

end InstantonKnot.QuaternionBundle.IsFlatSheet

open Orbifold OrbifoldSpace SplitCircles in
/-- **A smooth section is a twisted function** in split coordinates. -/
theorem Orbifold.QuaternionBundle.IsSplit.isTwisted {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
    {T : MetricFrame I X 3} {F : QuaternionBundle T} {D : Set (ℝ × ℝ)}
    {q : ℝ × ℝ × ℝ → RegularPart I X} {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsSplit D q U)
    (hD : IsOpen D) (hD' : ∀ y z, (y + 2 * Real.pi, z) ∈ D ↔ (y, z) ∈ D)
    {u : RegularPart I X → ℍ[ℝ]} (hu : F.onRegular.IsSmooth u) :
    IsTwisted D fun p => U p (u (q p)) := by
  have h1 {t : ℝ} {x : ℝ × ℝ} (hx : x ∉ frontier D) : q (t + 2 * Real.pi, x) = q (t, x) :=
    ((h.eq_iff (p := (t, x)) (.inr hx) (.inr hx)).2 ⟨1, 0, by simp⟩).symm
  refine ⟨h.contDiffOn_comp hu, fun hx => ?_, fun hx => ?_, fun {t y z} hp => ?_⟩
  · rw [h1 fun h => h.2 (by rwa [hD.interior_eq]), h.apply_add_of_mem _ hx]
  · rw [h1 fun h => hx h.1, h.apply_add_of_notMem _ hx]
  · rw [← (h.eq_iff hp ((add_mem_wide_iff hD' t y z).2 hp)).2 ⟨0, 1, by simp⟩, h.apply_turn _ hp]

end FurtherProofs
