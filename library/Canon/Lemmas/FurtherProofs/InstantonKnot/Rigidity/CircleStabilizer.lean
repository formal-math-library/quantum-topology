/-
Gauge transformations which fix a connection along a circle of a flat tube.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stabilizer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CirclePath

/-!
# Stabilisers and the holonomy around a circle

A section which carries a connection to another one near a circle of a flat tube intertwines the
holonomies.  Let a connection have a parallel unit section of imaginary quaternions, and let its
holonomy around a circle not be real.  Then the gauge transformations which fix it over a connected
neighbourhood of this circle extend to the whole manifold.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.read_mul_holonomy`: the holonomies are intertwined.
* `FurtherProofs.InstantonKnot.FlatTube.exists_gaugeTransform_eq_self`: the extension.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- A section over an open set agrees near a closed part of it with a smooth section. -/
theorem MetricBundle.exists_isSmooth_eventuallyEq {n : ℕ} {T : MetricFrame I M n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {C O : Set M} (hC : IsClosed C) (hO : IsOpen O) (hCO : C ⊆ O) {w : M → V}
    (hw : ∀ x ∈ O, F.IsSmoothAt w x) : ∃ f, F.IsSmooth f ∧ ∀ x ∈ C, f =ᶠ[𝓝 x] w := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨U, hU, hCU, hUO⟩ := normal_exists_closure_subset hC hO hCO
  obtain ⟨θ, hθ1, hθ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) I hC
    (hCU.trans (interior_maximal subset_closure hU))
  refine ⟨fun x => θ x • w x, isSmooth_iff.2 fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ O
    · exact (hw x hx).smul θ.contMDiff.contMDiffAt
    · refine (isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hx (hUO h)] with y hy
      rw [hθ0 _ hy, zero_smul, Pi.zero_apply]
  · filter_upwards [eventually_nhdsSet_iff_forall.1 hθ1 x hx] with y hy
    rw [hy, one_smul]

namespace FlatTube

variable {T : MetricFrame I M 4} {ℓ c σ ρ : ℝ} (U : FlatTube T ℓ c σ ρ) {F : QuaternionBundle T}
  {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {ξ w : M → ℍ[ℝ]} {v : ℝ × EuclideanSpace ℝ (Fin 3)}
  {O : Set M}

/-- **The holonomies are intertwined** by a section which carries `A` to `B` near the circle. -/
theorem read_mul_holonomy (hc : 0 ≤ c) (hℓ : 0 ≤ ℓ) (hv : v ∈ tubeDomain σ ρ)
    (hA : F.IsConnection A) (hB : F.IsConnection B) (hO : IsOpen O)
    (hvO : ∀ s, U.map (v.1 + s, v.2) ∈ O) (hw : ∀ x ∈ O, F.IsSmoothAt w x)
    (hd : ∀ x ∈ O, F.defect A B w x = 0) :
    F.read U.gauge w (U.map v) * U.holonomy F B (U.map v) =
      U.holonomy F A (U.map v) * F.read U.gauge w (U.map v) := by
  have hK : IsCompact ((fun s => U.map (v.1 + s, v.2)) '' Icc 0 ℓ) :=
    isCompact_Icc.image (U.contMDiff_circle hv).continuous
  obtain ⟨f, hf, hfw⟩ := MetricBundle.exists_isSmooth_eventuallyEq hK.isClosed hO
    (image_subset_iff.2 fun s _ => hvO s) hw
  have h0 : f (U.map v) = w (U.map v) := by
    simpa using (hfw _ (mem_image_of_mem _ (left_mem_Icc.2 hℓ))).eq_of_nhds
  have h1 := U.norm_read_mul_holonomy_sub_le hc hℓ hv hA hB hf
  rw [intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => ?_,
    intervalIntegral.integral_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h1
  · simpa only [MetricBundle.read, h0] using h1
  · rw [uIcc_of_le hℓ] at hs
    have h2 := hfw _ (mem_image_of_mem _ hs)
    have h3 : F.defect A B f (U.map (v.1 + s, v.2)) = F.defect A B w (U.map (v.1 + s, v.2)) := by
      ext i : 1
      rw [QuaternionBundle.defect_apply, QuaternionBundle.defect_apply,
        MetricBundle.deriv_congr_of_eventuallyEq h2, h2.eq_of_nhds]
    show ‖F.defect A B f (U.map (v.1 + s, v.2))‖ = 0
    rw [h3, hd _ (hvO s), norm_zero]

/-- **Gauge transformations which fix a connection near a circle** extend to the whole manifold, if
the connection has a parallel unit section `ξ` of imaginary quaternions and its holonomy around the
circle is not real. -/
theorem exists_gaugeTransform_eq_self (hc : 0 ≤ c) (hℓ : 0 ≤ ℓ) (hv : v ∈ tubeDomain σ ρ)
    (hB : F.IsConnection B) (hξ : F.IsSmooth ξ) (hξ1 : ∀ x, ‖ξ x‖ = 1) (hξ0 : ∀ x, (ξ x).re = 0)
    (hBξ : F.defect B B ξ = 0) (h0 : (U.holonomy F B (U.map v)).im ≠ 0) (hO : IsOpen O)
    (hOc : IsPreconnected O) (hvO : ∀ s, U.map (v.1 + s, v.2) ∈ O)
    (hw : ∀ x ∈ O, F.IsSmoothAt w x) (hw1 : ∀ x ∈ O, ‖w x‖ = 1)
    (hBw : ∀ x ∈ O, F.gaugeTransform w B x = B x) :
    ∃ g ∈ F.gaugeGroup, EqOn g w O ∧ F.gaugeTransform g B = B := by
  have h1 := U.read_mul_holonomy hc hℓ hv hB hB isOpen_univ (fun _ => mem_univ _)
    (fun x _ => hξ.isSmoothAt x) fun x _ => congrFun hBξ x
  have h2 := U.read_mul_holonomy hc hℓ hv hB hB hO hvO hw fun x hx => by
    rw [← norm_eq_zero, ← QuaternionBundle.norm_gaugeTransform_sub (hw1 x hx), hBw x hx, sub_self,
      norm_zero]
  refine QuaternionBundle.exists_gaugeTransform_eq_self (x := U.map v) hB hξ hξ1 hξ0 hBξ hO hOc hw
    hw1 hBw (by simpa using hvO 0) ((F.turn U.gauge (U.map v)).injective ?_)
  obtain ⟨a, b, h3⟩ := exists_eq_smul_add_smul h0 h1
  rw [F.turn_mul, F.turn_mul]
  simp only [MetricBundle.read] at h2 h3
  rw [h3, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, h2,
    mul_one, one_mul]

end FlatTube

end FurtherProofs.InstantonKnot
