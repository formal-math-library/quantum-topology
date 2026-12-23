/-
The levels of twisted connections with little curvature.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.FlatNear
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TwistedNear
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.Proofs.TwistedSlice

/-!
# Levels of connections with little curvature

If the harmonic forms at all flat connections of a twisted bundle commute, then the value of the
Chern-Simons function at a connection with little curvature, and with bounded derivatives in some
gauge, differs from its value at a flat connection by at most the square mean of the curvature.

## Main definitions

* `FurtherProofs.PropertyP.HasCommutingHarmonicForms`: the condition on the flat connections.

## Main results

* `FurtherProofs.PropertyP.HasCommutingHarmonicForms.exists_flat_level`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory Module FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily l2Inner vectorField covAdjoint
  starCovCurl starCurvature chernSimons chernSimons_gaugeTransform loopFreeFamily)

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- The harmonic forms at the flat connections of the twisted bundle commute at every point. -/
def HasCommutingHarmonicForms (e : OrientedFrame o) (q : G → ℍ[ℝ]) : Prop :=
  ∀ γ b, IsConnection (𝓡 3) q γ → starCurvature e γ = 0 → IsConnection (𝓡 3) q b →
    covAdjoint e γ b = 0 → starCovCurl e γ b = 0 → ∀ i j x, ⁅b i x, b j x⁆ = 0

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- The vector field without perturbation is the curvature. -/
theorem vectorField_loopFreeFamily (π : (loopFreeFamily e).Element) (A : Form M) :
    vectorField (loopFreeFamily e) π A = starCurvature e A := by
  rw [vectorField, gradient_loopFreeFamily, add_zero]

variable [T2Space M] [ConnectedSpace M]

omit [T2Space M] [ConnectedSpace M] in
/-- The square mean of the curvature is invariant. -/
theorem l2Inner_starCurvature_gaugeTransform {A : Form M}
    (hA : InstantonFloer.Closed.IsConnection A) {g : M → ℍ[ℝ]}
    (hg : g ∈ InstantonFloer.Closed.gaugeGroup M) :
    l2Inner e (starCurvature e (gaugeTransform e.toFun g A))
      (starCurvature e (gaugeTransform e.toFun g A)) =
        l2Inner e (starCurvature e A) (starCurvature e A) := by
  simp only [l2Inner, real_inner_self_eq_norm_sq]
  refine integral_congr_ae (.of_forall fun y => Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_)
  have h := norm_vectorField_gaugeTransform (loopFreeFamily e) 0 hA hg i y
  rwa [vectorField_loopFreeFamily, vectorField_loopFreeFamily] at h

/-- **The levels of connections with little curvature.** -/
theorem HasCommutingHarmonicForms.exists_flat_level [Finite G]
    (h : HasCommutingHarmonicForms e q) (ht : IsTwist e.toFun q) (B : List (Fin 3) → ℝ) :
    ∃ η > 0, ∃ C > 0, ∀ X, IsConnection (𝓡 3) q X → (∃ g ∈ InstantonFloer.Closed.gaugeGroup M,
      ∀ w i y, ‖e.iteratedDeriv w (gaugeTransform e.toFun g X i) y‖ ≤ B w) →
      (∀ i y, ‖starCurvature e X i y‖ ≤ η) → ∃ b, IsConnection (𝓡 3) q b ∧ starCurvature e b = 0 ∧
        |chernSimons e X - chernSimons e b| ≤
          C * l2Inner e (starCurvature e X) (starCurvature e X) := by
  by_contra! hne
  choose X hX hB hv hfar using fun n : ℕ => hne _ (Nat.one_div_pos_of_nat (n := n)) (n + 1 : ℕ)
    (by positivity)
  obtain ⟨φ, u, β, hφ, hu, hβ, hβ0, hlim⟩ := exists_subseq_tendsto_critical
    (P := loopFreeFamily e) (π := 0) ht hX hB fun ε hε =>
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (eventually_le_nhds hε)).mono fun n hn i x => by
          rw [vectorField_loopFreeFamily]
          exact (hv n i x).trans hn
  have hβF := (vectorField_loopFreeFamily 0 β).symm.trans hβ0
  obtain ⟨r, hr, C, hC, hnear⟩ := exists_abs_chernSimons_sub_le ht hβ.closed hβF (h β · hβ hβF)
  obtain ⟨K, hK, hKb⟩ := exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame finrank_euclideanSpace_fin
  obtain ⟨ρ, hρ, hslice⟩ := exists_twisted_coulombGauge ht hβ hβ0 (ε := r / (K + 1)) (by positivity)
  obtain ⟨n, hn, hnC⟩ := ((eventually_all.2 fun i => (hlim i 3).eventually (ge_mem_nhds hρ)).and
    (eventually_ge_atTop ⌈C⌉₊)).exists
  obtain ⟨w, hw, hco, hwr⟩ := hslice _ ((hX _).gaugeTransform ht e.isFrame (hu n)) hn
  have hg : u n * w ∈ gaugeGroup (𝓡 3) q := mul_mem (hu n) hw
  rw [← gaugeTransform_mul ((hu n).1.mdifferentiable (by simp)) (hw.1.mdifferentiable (by simp))
    (ne_zero_of_mem_gaugeGroup (hu n))] at hco hwr
  set g := u n * w
  have hgX := (hX (φ n)).gaugeTransform ht e.isFrame hg
  have h1 := hnear (gaugeTransform e.toFun g (X (φ n)) - β) (fun i =>
    ⟨(hgX i).1.sub (hβ i).1, fun y => by simp [(hgX i).2.1 y, (hβ i).2.1 y],
      (hgX i).2.2.sub (hβ i).2.2⟩) hco fun i y =>
        (hKb _ ((hgX i).1.sub (hβ i).1) y).trans <| (mul_le_mul_of_nonneg_left
          ((jetNorm_mono (by norm_num) _).trans (hwr i)) hK).trans <| by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
  rw [add_sub_cancel, l2Inner_starCurvature_gaugeTransform (hX _).closed (mem_closed_gaugeGroup hg)]
    at h1
  -- the flat connection
  have hg' := inv_mem_gaugeGroup hg
  have hb := hβ.gaugeTransform ht e.isFrame hg'
  have hgb : gaugeTransform e.toFun g (gaugeTransform e.toFun (fun y => (g y)⁻¹) β) = β := by
    rw [← gaugeTransform_mul (hg'.1.mdifferentiable (by simp)) (hg.1.mdifferentiable (by simp))
      (ne_zero_of_mem_gaugeGroup hg')]
    have h2 : (fun y => (g y)⁻¹) * g = 1 :=
      funext fun y => inv_mul_cancel₀ (ne_zero_of_mem_gaugeGroup hg y)
    rw [h2, gaugeTransform_one]
  refine (hfar (φ n) _ hb ?_).not_ge ?_
  · funext i y
    have h2 := norm_vectorField_gaugeTransform (loopFreeFamily e) 0 hβ.closed
      (mem_closed_gaugeGroup hg') i y
    rw [hβ0, Pi.zero_apply, Pi.zero_apply, norm_zero, norm_eq_zero,
      vectorField_loopFreeFamily] at h2
    exact h2
  · have h2 := chernSimons_gaugeTransform e (hX (φ n)).closed (mem_closed_gaugeGroup hg)
    have h3 := chernSimons_gaugeTransform e hb.closed (mem_closed_gaugeGroup hg)
    have h4 : InstantonFloer.Closed.gaugeTransform e g
      (gaugeTransform e.toFun (fun y => (g y)⁻¹) β) = β := hgb
    have h5 : InstantonFloer.Closed.gaugeTransform e g (X (φ n)) =
      gaugeTransform e.toFun g (X (φ n)) := rfl
    rw [h4] at h3
    rw [h5] at h2
    rw [h2, h3, add_sub_add_right_eq_sub] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (l2Inner_self_nonneg _))
    have h6 := hφ.id_le n
    calc C ≤ ⌈C⌉₊ := Nat.le_ceil C
      _ ≤ ((φ n + 1 : ℕ) : ℝ) := by exact_mod_cast hnC.trans (h6.trans (Nat.le_succ _))

end FurtherProofs.PropertyP
