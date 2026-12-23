/-
Trajectories over the parts of a slice.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.SliceParts
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Basic

/-!
# Trajectories over the parts of a slice

A closed three-orbifold is a disjoint union of parts, and a perturbation does not mix them.  Then
the trajectories over the orbifold are the families of trajectories over the parts.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.AreLocalParts.isTrajectory_iff`: **trajectories** and their
  restrictions.
* `FurtherProofs.Orbifold.SliceDatum.AreLocalParts.exists_isTrajectory`: trajectories which are
  given on the parts.
-/

open scoped Quaternion Topology
open Filter Set

namespace FurtherProofs.Orbifold.SliceDatum.AreLocalParts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {π : Type*} {P : π → SliceDatum J}
  {j : ∀ k, OpenPartialHomeomorph (P k).Slice N.Slice}
  (h : AreLocalParts P (fun _ : Fin 1 => N) (fun _ => 0) j)
  {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
include h

/-- Trajectories restrict to the parts. -/
theorem isTrajectory_comp (ha : N.term.IsTrajectory X Y a) (k : π) :
    (P k).term.IsTrajectory (X ∘ j k) (Y ∘ j k) fun t => a t ∘ j k where
  isFlowLine := ⟨(h.isClopenPart k).isConnectionPath_comp ha.isFlowLine.isConnectionPath,
    fun t ht y => by
      rw [h.areRestrictions.gradient_comp (ha.isFlowLine.isConnectionPath.isConnection t)]
      exact ha.isFlowLine.hasDerivAt t ht _⟩
  exists_velocity_le := ha.exists_velocity_le.imp fun _ => .imp_right (.imp fun _ hC t _ => hC t _)
  tendsto_atBot _ := ha.tendsto_atBot _
  tendsto_atTop _ := ha.tendsto_atTop _

/-- **A path is a trajectory** if it is one over each part. -/
theorem isTrajectory_iff [Finite π] : N.term.IsTrajectory X Y a ↔
    ∀ k, (P k).term.IsTrajectory (X ∘ j k) (Y ∘ j k) fun t => a t ∘ j k := by
  refine ⟨fun ha => h.isTrajectory_comp ha, fun ha => ?_⟩
  have hj (x : N.Slice) : ∃ k y, j k y = x := by
    obtain ⟨⟨k, y⟩, hy⟩ := h.bijective.2 ⟨0, x⟩
    exact ⟨k, y, eq_of_heq (Sigma.mk.inj_iff.1 hy).2⟩
  have h1 : N.bundle.IsConnectionPath a := by
    refine ⟨(MetricBundle.IsClopenPart.isSmooth_iff_forall
      (fun k => (h.isClopenPart k).forms.cylinder) fun p => ?_).2 fun k =>
        (ha k).isFlowLine.isConnectionPath.isSmooth, fun t x => ?_⟩
    · obtain ⟨k, y, hy⟩ := hj p.2
      exact ⟨k, (p.1, y), Prod.ext rfl hy⟩
    · obtain ⟨k, y, rfl⟩ := hj x
      exact (ha k).isFlowLine.isConnectionPath.re_eq_zero t y
  refine ⟨⟨h1, fun t ht x => ?_⟩, ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨k, y, rfl⟩ := hj x
    have h2 := (ha k).isFlowLine.hasDerivAt t ht y
    rwa [h.areRestrictions.gradient_comp (h1.isConnection t)] at h2
  · choose δ hδ C hC using fun k => (ha k).exists_velocity_le
    obtain ⟨δ₀, hδ₀, h0⟩ := ((eventually_all.2 fun k => (eventually_le_nhds (hδ k)).filter_mono
      nhdsWithin_le_nhds : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k, r ≤ δ k).and self_mem_nhdsWithin).exists
    obtain ⟨C₀, hC₀⟩ := (finite_range C).bddAbove
    refine ⟨δ₀, h0, max C₀ 0, fun t x => ?_⟩
    obtain ⟨k, y, rfl⟩ := hj x
    refine (hC k t y).trans (mul_le_mul ((hC₀ ⟨k, rfl⟩).trans (le_max_left _ _))
      (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (le_max_right _ _))
    exact mul_le_mul_of_nonneg_right (neg_le_neg (hδ₀ k)) (abs_nonneg t)
  · obtain ⟨k, y, rfl⟩ := hj x
    exact (ha k).tendsto_atBot y
  · obtain ⟨k, y, rfl⟩ := hj x
    exact (ha k).tendsto_atTop y

/-- **Trajectories may be given on the parts.** -/
theorem exists_isTrajectory [Finite π] {B : ∀ k, {B // (P k).term.IsCritical B}}
    {b : ∀ k, ℝ → (P k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {A : {A // N.term.IsCritical A}}
    (hb : ∀ k, (P k).term.IsTrajectory (h.restrict k A).1 (B k).1 (b k)) :
    ∃ (C : {C // N.term.IsCritical C}) (a : _), N.term.IsTrajectory A.1 C.1 a ∧
      (∀ k, h.restrict k C = B k) ∧ ∀ k t, a t ∘ j k = b k t := by
  obtain ⟨C, hC⟩ := h.exists_restrict_eq B
  let i := (Equiv.ofBijective _ h.bijective).symm
  have hi (k : π) (t : ℝ) : (fun x : N.Slice => b (i ⟨0, x⟩).1 t (i ⟨0, x⟩).2) ∘ j k = b k t :=
    funext fun y => congrArg (fun p : Σ k, (P k).Slice => b p.1 t p.2)
      ((Equiv.ofBijective _ h.bijective).symm_apply_apply ⟨k, y⟩)
  refine ⟨C, fun t x => b (i ⟨0, x⟩).1 t (i ⟨0, x⟩).2, h.isTrajectory_iff.2 fun k => ?_, hC, hi⟩
  have h1 := hb k
  rwa [← hC k, ← funext (hi k)] at h1

end FurtherProofs.Orbifold.SliceDatum.AreLocalParts
