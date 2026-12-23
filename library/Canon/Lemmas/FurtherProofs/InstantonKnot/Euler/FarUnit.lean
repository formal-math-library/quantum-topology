/-
Parallel sections of imaginary units on manifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.ParallelUnit

/-!
# Parallel units on cylindrical ends

A section of imaginary units on a manifold with cylindrical ends may be changed so that it does not
depend on the time far out.  Then it is parallel for a connection which is constant far out.

## Main results

* `FurtherProofs.InstantonKnot.exists_isUnitSection_map_eq`: the section.
* `FurtherProofs.InstantonKnot.exists_isParallelUnit_map_eq`: the connection.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold
open FurtherProofs.PropertyP (FormSpace stepCutoff stepCutoff_eq_one stepCutoff_eq_zero
  stepCutoff_nonneg contDiff_stepCutoff)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {τ : M → ℝ} {Φ : κ → F.End J} {s : M → ℍ[ℝ]}

/-- **Sections of imaginary units** may be changed so that they do not depend on the time far
out. -/
theorem exists_isUnitSection_map_eq (h : IsEndSystem τ fun k => (Φ k).toEnd)
    (hs : F.IsUnitSection s) : ∃ u, F.IsUnitSection u ∧
      ∃ σ : ∀ k, (Φ k).toEnd.Slice → ℍ[ℝ], (∀ k, (Φ k).bundle.IsUnitSection (σ k)) ∧
        ∀ k p, 2 < (Φ k).toEnd.sign * p.1 → u ((Φ k).toEnd.map p) = σ k p.2 := by
  -- the time on the ends is held
  set ρ : ℝ → ℝ := fun t => 1 + stepCutoff 1 t * (t - 1)
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.add
    ((contDiff_stepCutoff 1).mul (contDiff_id.sub contDiff_const))
  have hρ1 {t : ℝ} (ht : t ≤ 1) : ρ t = t := by
    simp only [ρ, stepCutoff_eq_one ht]
    ring
  have hρ2 {t : ℝ} (ht : 2 ≤ t) : ρ t = 1 := by
    simp only [ρ, stepCutoff_eq_zero (show (1 : ℝ) + 1 ≤ t by linarith), zero_mul, add_zero]
  have hρ0 {t : ℝ} (ht : 0 < t) : 0 < ρ t := by
    rcases le_total t 1 with h1 | h1
    · rwa [hρ1 h1]
    · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (stepCutoff_nonneg 1 t) (sub_nonneg.2 h1))
  have hsq (k : κ) (t : ℝ) : (Φ k).toEnd.sign * ((Φ k).toEnd.sign * t) = t := by
    rw [← mul_assoc, (Φ k).toEnd.sign_mul_self, one_mul]
  have hmem {k : κ} {t : ℝ} (ht : 0 < t) (y : (Φ k).toEnd.Slice) :
      ((Φ k).toEnd.sign * t, y) ∈ (Φ k).toEnd.map.source :=
    ((Φ k).toEnd.mem_source_map _).2 (by rwa [hsq])
  have hsm {k : κ} {t : ℝ} (ht : 0 < t) (y : (Φ k).toEnd.Slice) :
      (Φ k).bundle.toMetricBundle.cylinder.IsSmoothAt (s ∘ (Φ k).toEnd.map)
        ((Φ k).toEnd.sign * t, y) :=
    ((Φ k).isIdentification.isSmoothAt_comp_iff (hmem ht y)).2 (hs.isSmooth.isSmoothAt _)
  let r (k : κ) (p : ℝ × (Φ k).toEnd.Slice) : M :=
    (Φ k).toEnd.map ((Φ k).toEnd.sign * ρ ((Φ k).toEnd.sign * p.1), p.2)
  obtain ⟨u₀, hu₀⟩ := h.exists_map_eq_apply fun k p => s (r k p)
  set u : M → ℍ[ℝ] := fun x => if τ x < 1 then s x else u₀ x
  have hu (k : κ) (p) (hp : p ∈ (Φ k).toEnd.map.source) : u ((Φ k).toEnd.map p) = s (r k p) := by
    show (if τ _ < 1 then s _ else u₀ _) = _
    split_ifs with h1
    · rw [h.apply_map k p hp] at h1
      show _ = s ((Φ k).toEnd.map ((Φ k).toEnd.sign * ρ ((Φ k).toEnd.sign * p.1), p.2))
      rw [hρ1 h1.le, hsq]
    · exact hu₀ k p hp
  have hu' (x : M) : F.IsSmoothAt u x ∧ ∃ y, u x = s y := by
    rcases lt_or_ge (τ x) 1 with hx | hx
    · refine ⟨(hs.isSmooth.isSmoothAt x).congr_of_eventuallyEq ?_, x, if_pos hx⟩
      filter_upwards [(isOpen_lt h.contMDiff.continuous continuous_const).mem_nhds hx] with y hy
      exact if_pos hy
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (one_pos.trans_le hx)
      have h1 := MetricBundle.IsSmoothAt.comp_time (F := (Φ k).bundle.toMetricBundle)
        (ρ := fun t => (Φ k).toEnd.sign * ρ ((Φ k).toEnd.sign * t))
          (hsm (hρ0 (((Φ k).toEnd.mem_source_map p).1 hp)) p.2)
            (contDiff_const.mul (hρ.comp (contDiff_const.mul contDiff_id)))
      refine ⟨((Φ k).isIdentification.isSmoothAt_comp_iff hp).1 (h1.congr_of_eventuallyEq ?_),
        _, hu k p hp⟩
      filter_upwards [(Φ k).toEnd.map.open_source.mem_nhds hp] with q hq using hu k q hq
  refine ⟨u, ⟨MetricBundle.isSmooth_iff.2 fun x => (hu' x).1, fun x => ?_, fun x => ?_⟩,
    fun k y => s ((Φ k).toEnd.map ((Φ k).toEnd.sign * 1, y)), fun k =>
      ⟨MetricBundle.isSmooth_slice_of_isSmoothAt fun y => hsm one_pos y,
        fun y => hs.norm_eq_one _, fun y => hs.re_eq_zero _⟩, fun k p hp => ?_⟩
  · obtain ⟨y, hy⟩ := (hu' x).2
    rw [hy, hs.norm_eq_one]
  · obtain ⟨y, hy⟩ := (hu' x).2
    rw [hy, hs.re_eq_zero]
  · rw [hu k p (((Φ k).toEnd.mem_source_map p).2 (two_pos.trans hp))]
    show s ((Φ k).toEnd.map _) = _
    rw [hρ2 hp.le]

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [J.Boundaryless]

/-- **The connection for which such a section is parallel** does not depend on the time far out
either. -/
theorem exists_isParallelUnit_map_eq (h : IsEndSystem τ fun k => (Φ k).toEnd)
    (hs : F.IsUnitSection s) : ∃ A u, F.IsConnection A ∧ F.IsParallelUnit A u ∧
      ∃ (a : ∀ k, (Φ k).toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
        (σ : ∀ k, (Φ k).toEnd.Slice → ℍ[ℝ]), ∀ k, (Φ k).bundle.IsConnection (a k) ∧
          (Φ k).bundle.IsParallelUnit (a k) (σ k) ∧
            ∀ t y, 2 < (Φ k).toEnd.sign * t → A ((Φ k).toEnd.map (t, y)) = liftForm (a k y) := by
  obtain ⟨u, hu, σ, hσ, huσ⟩ := exists_isUnitSection_map_eq h hs
  refine ⟨_, u, hu.isParallelUnit.1, hu.isParallelUnit.2, _, σ, fun k =>
    ⟨(hσ k).isParallelUnit.1, (hσ k).isParallelUnit.2, fun t y ht => ?_⟩⟩
  have hc : Continuous fun q : ℝ × (Φ k).toEnd.Slice => (Φ k).toEnd.sign * q.1 := by fun_prop
  have h1 := (Φ k).gaugeTransform_map_eq (A := 0) (a := 0) (v := u)
    (((Φ k).toEnd.mem_source_map (t, y)).2 (two_pos.trans ht)) (hσ k).isSmooth ?_ ?_
  · refine (congrArg ((2⁻¹ : ℝ) • ·) h1).trans (PiLp.ext (Fin.cases ?_ fun i => ?_))
    · exact smul_zero (2⁻¹ : ℝ)
    · rfl
  · filter_upwards [(isOpen_Ioi.preimage hc).mem_nhds ht] with q hq using huσ k q hq
  · exact (norm_eq_zero.1 ((norm_liftForm _).trans norm_zero)).symm

end FurtherProofs.InstantonKnot
