/-
Series of functions whose derivatives along a frame are summably bounded.
-/
import Canon.InstantonFloer.Closed.Perturbation
import Canon.Lemmas.InstantonFloer.Closed.HolonomyFrameBounds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Series in a frame

* `InstantonFloer.Closed.OrientedFrame.contMDiff_tsum`: if for every order `m` the derivatives of
  order at most `m` along the frame of the terms have summable uniform bounds, the sum is smooth.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric Filter

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A series of smooth functions with summable bounds on the derivatives along the frame of every
order has a smooth sum. -/
theorem OrientedFrame.contMDiff_tsum (e : OrientedFrame o) {f : ℕ → M → ℍ[ℝ]}
    (hf : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f i))
    (hb : ∀ m : ℕ, ∃ v : ℕ → ℝ, Summable v ∧
      ∀ i (w : List (Fin 3)), w.length ≤ m → ∀ x, ‖e.iteratedDeriv w (f i) x‖ ≤ v i) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ∑' i, f i x := by
  intro x₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := 𝓡 3) x₀) _
    (mem_extChartAt_target x₀)
  set c := extChartAt (𝓡 3) x₀ x₀ with hc
  set U := OpenPartialHomeomorph.univBall c r with hU
  have hUmem : ∀ z, U z ∈ ball c r := fun z => by
    rw [← OpenPartialHomeomorph.univBall_target c hr]
    exact U.map_source (by simp [hU, OpenPartialHomeomorph.univBall_source])
  set Φ := fun z => (extChartAt (𝓡 3) x₀).symm (U z) with hΦdef
  have hΦ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ Φ :=
    (contMDiffOn_extChartAt_symm (n := ∞) x₀).comp_contMDiff
      (contMDiff_iff_contDiff.2 OpenPartialHomeomorph.contDiff_univBall) fun z => hball (hUmem z)
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 2, one_pos, one_lt_two⟩
  have hfΦ : ∀ i, ContDiff ℝ ∞ (f i ∘ Φ) := fun i =>
    contMDiff_iff_contDiff.1 ((hf i).comp hΦ)
  -- the cut-off series in the coordinates
  have hsum : ContDiff ℝ ∞ fun z => ∑' i, χ z • f i (Φ z) := by
    choose v hv hvb using hb
    choose C hC0 hC using fun k => Manifold.exists_norm_iteratedFDeriv_comp_le (V := ℍ[ℝ]) e.isFrame
      hΦ (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) k
    have hD : ∀ k : ℕ, ∃ D, ∀ z, ‖iteratedFDeriv ℝ k (χ : _ → ℝ) z‖ ≤ D := fun k =>
      ((χ.hasCompactSupport.iteratedFDeriv k).exists_bound_of_continuous
        ((χ.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv (mod_cast le_top)))
    choose D hD using hD
    refine contDiff_tsum
      (v := fun k i => ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * D l * (C (k - l) * v k i))
      (fun i => χ.contDiff.smul (hfΦ i))
      (fun k _ => summable_sum fun l _ => ((hv k).mul_left _).mul_left _) fun k i z _ => ?_
    by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2
    · refine (norm_iteratedFDeriv_smul_le χ.contDiff (hfΦ i) z (mod_cast le_top)).trans ?_
      refine Finset.sum_le_sum fun l hl => mul_le_mul (mul_le_mul_of_nonneg_left (hD l z)
        (Nat.cast_nonneg _)) ?_ (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hD l z)))
      exact hC (k - l) (f i) (hf i) z hz (v k i)
        fun w hw => hvb k i w (hw.trans (Nat.sub_le _ _)) _
    · rw [← χ.tsupport_eq] at hz
      have h0 : z ∉ tsupport fun z => χ z • f i (Φ z) := fun h =>
        hz (tsupport_smul_subset_left _ _ h)
      rw [show iteratedFDeriv ℝ k (fun z => χ z • f i (Φ z)) z = 0 from
        Function.notMem_support.1 fun h =>
          h0 (tsupport_iteratedFDeriv_subset k (subset_tsupport _ h)), norm_zero]
      refine Finset.sum_nonneg fun l _ => mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hD l z))) ?_
      exact mul_nonneg (hC0 _) ((norm_nonneg _).trans (hvb k i [] (Nat.zero_le _) x₀))
  -- back to the manifold
  have hps : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun x => U.symm (extChartAt (𝓡 3) x₀ x)) x₀ :=
    (((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞))).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self hr))).contMDiffAt).comp x₀ contMDiffAt_extChartAt
  refine ((hsum.contMDiff.contMDiffAt).comp x₀ hps).congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ x in 𝓝 x₀, x ∈ (extChartAt (𝓡 3) x₀).source :=
    (isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀)
  have h2 : ∀ᶠ x in 𝓝 x₀, extChartAt (𝓡 3) x₀ x ∈ ball c r :=
    (continuousAt_extChartAt x₀).preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr))
  have h3 : ∀ᶠ x in 𝓝 x₀,
      U.symm (extChartAt (𝓡 3) x₀ x) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    hps.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by
      rw [← hc, hU, OpenPartialHomeomorph.univBall_symm_apply_center]
      exact mem_ball_self one_pos))
  filter_upwards [h1, h2, h3] with x hx hxb hx1
  have hUx : U (U.symm (extChartAt (𝓡 3) x₀ x)) = extChartAt (𝓡 3) x₀ x :=
    U.right_inv (by rwa [hU, OpenPartialHomeomorph.univBall_target c hr])
  simp only [Function.comp_apply, hΦdef, hUx, (extChartAt (𝓡 3) x₀).left_inv hx,
    χ.one_of_mem_closedBall (ball_subset_closedBall hx1), one_smul]

end InstantonFloer.Closed
