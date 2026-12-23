/-
Families of gauges in which connections are bounded in a high Lebesgue space near a point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Defect
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Morrey

/-!
# Tame families of gauges

A family of gauges on a four-manifold is tame at a point if the connections are bounded in `L⁵` near
the point in these gauges.  The transition functions between two such families are equicontinuous,
so they converge along ultrafilters.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTame F l A u x`: tame families of gauges.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.norm_gradient_transition_le`: the derivative of a
  transition function.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_forall_norm_transition_sub_le`: transition
  functions converge.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The derivative of a transition function** is bounded by the connection in the two gauges. -/
theorem norm_gradient_transition_le {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u v : M → ℍ[ℝ]} {x : M} (hu : F.IsSmoothAt u x)
    (hu1 : ‖u x‖ = 1) (hv : F.IsSmoothAt v x) (hv1 : ‖v x‖ = 1) :
    ‖F.gradient (fun y => (u y)⁻¹ * v y) x‖ ≤
      ‖F.gaugeTransform u A x‖ + ‖F.gaugeTransform v A x‖ := by
  have hu0 : u x ≠ 0 := norm_ne_zero_iff.1 (by simp [hu1])
  have hv0 : v x ≠ 0 := norm_ne_zero_iff.1 (by simp [hv1])
  set g : ℍ[ℝ] := (u x)⁻¹ * v x with hg
  have hg1 : ‖g‖ = 1 := by simp [hg, hu1, hv1]
  have h1 (i : Fin n) : F.deriv i (fun y => (u y)⁻¹ * v y) x =
      g * F.gaugeTransform v A x i - F.gaugeTransform u A x i * g := by
    have h2 := defect_mul_apply (A := F.gaugeTransform u A) (B := A) (C := F.gaugeTransform v A)
      (isSmoothAt_inv hu hu0).isDiffAt hv.isDiffAt i
    rw [defect_gaugeTransform_inv hu hu0, defect_gaugeTransform hv0, PiLp.zero_apply, zero_mul,
      mul_zero, add_zero, defect_apply] at h2
    rw [sub_eq_zero] at h2
    exact eq_sub_of_add_eq h2
  have h2 : F.gradient (fun y => (u y)⁻¹ * v y) x =
      (WithLp.toLp 2 fun i => g * F.gaugeTransform v A x i : PiLp 2 fun _ : Fin n => ℍ[ℝ]) -
        WithLp.toLp 2 fun i => F.gaugeTransform u A x i * g := by
    ext i : 1
    exact h1 i
  rw [h2, add_comm]
  refine (norm_sub_le _ _).trans_eq ?_
  simp [PiLp.norm_eq_of_L2, hg1]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {l : Filter κ}
  {A : κ → M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {u v : κ → M → ℍ[ℝ]} {x : M}

variable (F l A u x) in
/-- In the gauges `u n` the connections `A n` are bounded in `L⁵` near the point `x`, for all `n`
along the filter `l`. -/
def IsTame : Prop :=
  ∃ U ∈ 𝓝 x, ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n in l, (∀ y ∈ U, F.IsSmoothAt (u n) y ∧ ‖u n y‖ = 1) ∧
    eLpNorm (F.gaugeTransform (u n) (A n)) 5 (T.volume.restrict U) ≤ K

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **The transition functions between tame families of gauges converge** uniformly on compact sets
along ultrafilters. -/
theorem exists_forall_norm_transition_sub_le {l : Ultrafilter κ} {L : Set M} (hL : IsCompact L)
    (hu : ∀ x ∈ L, F.IsTame l A u x) (hv : ∀ x ∈ L, F.IsTame l A v x)
    (hA : ∀ n, F.IsConnection (A n)) {ε : ℝ} (hε : 0 < ε) : ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, ∀ x ∈ L,
      ‖(u m x)⁻¹ * v m x - (u n x)⁻¹ * v n x‖ ≤ ε := by
  have h0 {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : q ≠ 0 := norm_ne_zero_iff.1 (by simp [hq])
  have key (x : M) (hx : x ∈ L) : ∃ U ∈ 𝓝 x, ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n in (l : Filter κ),
      (∀ y ∈ U, F.IsSmoothAt (fun y => (u n y)⁻¹ * v n y) y ∧ ‖(u n y)⁻¹ * v n y‖ₑ ≤ K) ∧
        eLpNorm (F.gradient fun y => (u n y)⁻¹ * v n y) 5 (T.volume.restrict U) ≤ K := by
    obtain ⟨U, hU, K, hK, hKu⟩ := hu x hx
    obtain ⟨U', hU', K', hK', hKv⟩ := hv x hx
    set W := interior (U ∩ U')
    have hWm : MeasurableSet W := isOpen_interior.measurableSet
    refine ⟨W, interior_mem_nhds.2 (inter_mem hU hU'), K + K' + 1, by simp [hK, hK'], ?_⟩
    filter_upwards [hKu, hKv] with n hn hn'
    have h1 (y : M) (hy : y ∈ W) : (F.IsSmoothAt (u n) y ∧ ‖u n y‖ = 1) ∧
        F.IsSmoothAt (v n) y ∧ ‖v n y‖ = 1 :=
      ⟨hn.1 y (interior_subset hy).1, hn'.1 y (interior_subset hy).2⟩
    refine ⟨fun y hy => ?_, ?_⟩
    · obtain ⟨⟨h2, h3⟩, h4, h5⟩ := h1 y hy
      refine ⟨isSmoothAt_mul (isSmoothAt_inv h2 (h0 h3)) h4, le_trans (le_of_eq ?_) le_add_self⟩
      rw [← ofReal_norm, norm_mul, norm_inv, h3, h5]
      simp
    · have hm (w : M → ℍ[ℝ]) (hw : ∀ y ∈ W, F.IsSmoothAt w y ∧ ‖w y‖ = 1) :
          AEStronglyMeasurable (fun y => ‖F.gaugeTransform w (A n) y‖) (T.volume.restrict W) :=
        ContinuousOn.aestronglyMeasurable (fun y hy => ((hA n).isSmoothAt_gaugeTransform
          (eventually_of_mem (isOpen_interior.mem_nhds hy) hw)).1.continuousAt_norm
            |>.continuousWithinAt) hWm
      calc eLpNorm (F.gradient fun y => (u n y)⁻¹ * v n y) 5 (T.volume.restrict W)
          ≤ eLpNorm (fun y => ‖F.gaugeTransform (u n) (A n) y‖ + ‖F.gaugeTransform (v n) (A n) y‖) 5
              (T.volume.restrict W) := by
            refine eLpNorm_mono_ae ?_
            filter_upwards [ae_restrict_mem hWm] with y hy
            obtain ⟨⟨h2, h3⟩, h4, h5⟩ := h1 y hy
            exact (norm_gradient_transition_le h2 h3 h4 h5).trans (le_abs_self _)
        _ ≤ K + K' := by
            refine (eLpNorm_add_le (hm _ fun y hy => (h1 y hy).1) (hm _ fun y hy => (h1 y hy).2)
              (by norm_num)).trans (add_le_add ?_ ?_)
            · rw [eLpNorm_norm]
              exact (eLpNorm_mono_measure _ (Measure.restrict_mono
                (fun y hy => (interior_subset hy).1) le_rfl)).trans hn.2
            · rw [eLpNorm_norm]
              exact (eLpNorm_mono_measure _ (Measure.restrict_mono
                (fun y hy => (interior_subset hy).2) le_rfl)).trans hn'.2
        _ ≤ _ := le_self_add
  obtain ⟨s, hs, h⟩ := F.exists_forall_enorm_sub_le (p := 5) (by norm_num) (by norm_num)
    (by norm_num) hL key (ENNReal.ofReal_pos.2 hε)
  refine ⟨s, hs, fun m hm n hn x hx => ?_⟩
  have h1 := h m hm n hn x hx
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hε.le] at h1

end FurtherProofs.InstantonKnot.QuaternionBundle
