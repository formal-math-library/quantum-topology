/-
A gauge on a shell about the origin, from gauges on five balls.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Average
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Oscillation
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Simplex
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# A gauge on a shell

Let a connection form be small in gauges on the five unit balls about the vertices of a simplex.
The transitions between the gauges are near constants, and the constants can be removed because any
two of the balls meet the last one in a common point.  So the normalised average of the gauges is
a gauge on a shell about the origin in which the form is small.

## Main definitions

* `FurtherProofs.PropertyP.IsMorreyGauge A D K u`: a gauge in which the form satisfies the growth
  condition of Morrey's lemma.

## Main results

* `FurtherProofs.PropertyP.exists_gauge_on_shell`.
-/

open MeasureTheory Set Metric
open scoped ContDiff ENNReal Quaternion Topology

noncomputable section

namespace FurtherProofs.PropertyP

/-- The unit function `u` on `D` is a gauge in which the squares of the form `A` have integrals at
most `K ^ 2 * s ^ 3` over balls of radius `s`. -/
structure IsMorreyGauge (A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ])
    (D : Set (EuclideanSpace ℝ (Fin 4))) (K : ℝ) (u : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ u D
  norm_eq_one (x : EuclideanSpace ℝ (Fin 4)) : x ∈ D → ‖u x‖ = 1
  growth (x : EuclideanSpace ℝ (Fin 4)) : x ∈ D → ∀ s ∈ Ioo (0 : ℝ) 2,
    ∫⁻ y in D ∩ closedBall x s, ‖leftCovDeriv A u y‖ₑ ^ 2 ≤ ENNReal.ofReal (K ^ 2 * s ^ 3)

set_option maxSynthPendingDepth 3 in
/-- The transition between two gauges is near a constant. -/
theorem exists_norm_transition_sub_le {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 0 < C ∧
    ∀ {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
      {D D' : Set (EuclideanSpace ℝ (Fin 4))} {u v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]}
      {z : EuclideanSpace ℝ (Fin 4)} {K : ℝ}, IsOpen D → Convex ℝ D → IsOpen D' → Convex ℝ D' →
    ball z r ⊆ D ∩ D' → (∀ x ∈ D, ∀ y ∈ D, ‖y - x‖ ≤ 2) → ContinuousOn A (D ∩ D') →
    (∀ x ∈ D ∩ D', ∀ w, (A x w).re = 0) → 0 ≤ K → IsMorreyGauge A D K u →
    IsMorreyGauge A D' K v → ∀ x ∈ D ∩ D', ∀ y ∈ D ∩ D',
      ‖star (u x) * v x - star (u y) * v y‖ ≤ C * K := by
  obtain ⟨C, hC, hmain⟩ := exists_norm_sub_le_of_growth_of_convex ℍ[ℝ] hr
  refine ⟨C * 2, by positivity, ?_⟩
  intro A D D' u v z K hD hDc hD' hDc' hz h2 hA hAi hK hu hv
  have hstar : StarModule ℝ ℍ[ℝ] :=
    ⟨fun s q => by rw [star_trivial s]; exact Quaternion.star_smul s q⟩
  have hO : IsOpen (D ∩ D') := hD.inter hD'
  have hud (x) (hx : x ∈ D ∩ D') : DifferentiableAt ℝ u x :=
    (hu.contDiffOn.contDiffAt (hD.mem_nhds hx.1)).differentiableAt (by simp)
  have hvd (x) (hx : x ∈ D ∩ D') : DifferentiableAt ℝ v x :=
    (hv.contDiffOn.contDiffAt (hD'.mem_nhds hx.2)).differentiableAt (by simp)
  have hg : ContDiffOn ℝ 1 (fun y => star (u y) * v y) (D ∩ D') := by
    refine ContDiffOn.mul ?_ ((hv.contDiffOn.mono inter_subset_right).of_le (by simp))
    exact (starL' ℝ (A := ℍ[ℝ])).contDiff.comp_contDiffOn
      ((hu.contDiffOn.mono inter_subset_left).of_le (by simp))
  rw [mul_assoc]
  refine hmain (hDc.inter hDc') hO.measurableSet hz (fun x hx y hy => h2 x hx.1 y hy.1)
    (fun x hx => ((hg.contDiffAt (hO.mem_nhds hx)).differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (hg.continuousOn_fderiv_of_isOpen hO le_rfl) (by positivity) fun x hx s hs => ?_
  have hS : MeasurableSet (D ∩ D' ∩ closedBall x s) :=
    hO.measurableSet.inter measurableSet_closedBall
  have hm : AEMeasurable (fun y => ‖leftCovDeriv A u y‖ₑ ^ 2)
      (volume.restrict (D ∩ D' ∩ closedBall x s)) := by
    have h1 := continuousOn_leftCovDeriv hO hA
      ((hu.contDiffOn.mono inter_subset_left).of_le (by simp))
    exact (h1.mono inter_subset_left).enorm.aemeasurable hS |>.pow_const 2
  calc ∫⁻ y in D ∩ D' ∩ closedBall x s, ‖fderiv ℝ (fun y => star (u y) * v y) y‖ₑ ^ 2
      ≤ ∫⁻ y in D ∩ D' ∩ closedBall x s,
          2 * ‖leftCovDeriv A u y‖ₑ ^ 2 + 2 * ‖leftCovDeriv A v y‖ₑ ^ 2 := by
        exact setLIntegral_mono' hS fun y hy => enorm_fderiv_star_mul_sq_le (hAi y hy.1)
          (hud y hy.1) (hvd y hy.1) (hu.norm_eq_one y hy.1.1) (hv.norm_eq_one y hy.1.2)
    _ = 2 * (∫⁻ y in D ∩ D' ∩ closedBall x s, ‖leftCovDeriv A u y‖ₑ ^ 2) +
          2 * ∫⁻ y in D ∩ D' ∩ closedBall x s, ‖leftCovDeriv A v y‖ₑ ^ 2 := by
        rw [lintegral_add_left' (hm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ ≤ 2 * ENNReal.ofReal (K ^ 2 * s ^ 3) + 2 * ENNReal.ofReal (K ^ 2 * s ^ 3) := by
        gcongr
        · exact (lintegral_mono_set (by gcongr; exact inter_subset_left)).trans
            (hu.growth x hx.1 s hs)
        · exact (lintegral_mono_set (by gcongr; exact inter_subset_right)).trans
            (hv.growth x hx.2 s hs)
    _ = _ := by
        have := hs.1
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- The five balls in which the gauges live. -/
def vertexBall (i : Option (Fin 4)) : Set (EuclideanSpace ℝ (Fin 4)) :=
  ball (vertex i) (998 / 1000)

/-- The shell covered by the balls. -/
def thinShell : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | 1 / 8 < ‖x‖ ∧ ‖x‖ < 5 / 24}

theorem isOpen_thinShell : IsOpen thinShell :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem norm_sub_le_of_mem_vertexBall {i : Option (Fin 4)} :
    ∀ x ∈ vertexBall i, ∀ y ∈ vertexBall i, ‖y - x‖ ≤ 2 := fun x hx y hy => by
  have := dist_triangle_right y x (vertex i)
  rw [dist_eq_norm] at this
  linarith [mem_ball.1 hx, mem_ball.1 hy]

theorem ball_subset_vertexBall {i : Option (Fin 4)} {z : EuclideanSpace ℝ (Fin 4)}
    (hz : ‖z - vertex i‖ ≤ 97 / 100) : ball z (1 / 50) ⊆ vertexBall i :=
  ball_subset_ball' (by rw [dist_eq_norm]; linarith)

/-- The gauges on the five balls can be changed by constants so that they are near each other. -/
theorem exists_constants : ∃ C : ℝ, 0 < C ∧
    ∀ {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
      {u : Option (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]} {K : ℝ},
    (∀ i, ContinuousOn A (vertexBall i)) → (∀ i, ∀ x ∈ vertexBall i, ∀ w, (A x w).re = 0) →
    0 ≤ K → (∀ i, IsMorreyGauge A (vertexBall i) K (u i)) →
    ∃ c : Option (Fin 4) → ℍ[ℝ], (∀ i, ‖c i‖ = 1) ∧ ∀ i j, ∀ x ∈ vertexBall i ∩ vertexBall j,
      ‖u i x * c i - u j x * c j‖ ≤ C * K := by
  obtain ⟨C, hC, htrans⟩ := exists_norm_transition_sub_le (r := 1 / 50) (by norm_num)
  choose z hz1 hz2 hz3 using exists_norm_sub_vertex_le_of_pair
  refine ⟨3 * C, by positivity, ?_⟩
  intro A u K hA hAi hK hu
  have hball (i) : IsOpen (vertexBall i) ∧ Convex ℝ (vertexBall i) :=
    ⟨isOpen_ball, convex_ball _ _⟩
  have hmem {i z} (h : ‖z - vertex i‖ ≤ 97 / 100) : z ∈ vertexBall i :=
    ball_subset_vertexBall h (mem_ball_self (by norm_num))
  have ht {i j z} (hi : ‖z - vertex i‖ ≤ 97 / 100) (hj : ‖z - vertex j‖ ≤ 97 / 100) {x}
      (hx : x ∈ vertexBall i ∩ vertexBall j) :
      ‖star (u i z) * u j z - star (u i x) * u j x‖ ≤ C * K :=
    htrans (hball i).1 (hball i).2 (hball j).1 (hball j).2
      (subset_inter (ball_subset_vertexBall hi) (ball_subset_vertexBall hj))
      norm_sub_le_of_mem_vertexBall ((hA i).mono inter_subset_left) (fun x hx => hAi i x hx.1) hK
      (hu i) (hu j) z ⟨hmem hi, hmem hj⟩ x hx
  have hinv {i x} (hx : x ∈ vertexBall i) : u i x * star (u i x) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, (hu i).norm_eq_one x hx]
    simp
  let c : Option (Fin 4) → ℍ[ℝ]
    | none => 1
    | some i => star (u (some i) (z i i)) * u none (z i i)
  have hc (i) : ‖c i‖ = 1 := by
    cases i with
    | none => exact norm_one
    | some i =>
      simp only [c]
      rw [norm_mul, norm_star, (hu _).norm_eq_one _ (hmem (hz1 i i)),
        (hu _).norm_eq_one _ (hmem (hz3 i i)), mul_one]
  have hfac {i x} (hx : x ∈ vertexBall i) (X Y : ℍ[ℝ]) :
      ‖u i x * X - Y‖ = ‖X - star (u i x) * Y‖ := by
    have h : u i x * X - Y = u i x * (X - star (u i x) * Y) := by
      rw [mul_sub, ← mul_assoc, hinv hx, one_mul]
    rw [h, norm_mul, (hu i).norm_eq_one x hx, one_mul]
  have hCK : 0 ≤ C * K := by positivity
  have hone (i) (x) (hx : x ∈ vertexBall i ∩ vertexBall none) :
      ‖u i x * c i - u none x * c none‖ ≤ C * K := by
    cases i with
    | none => simpa [c] using hCK
    | some i =>
      rw [hfac hx.1, show c none = 1 from rfl, mul_one]
      exact ht (hz1 i i) (hz3 i i) hx
  refine ⟨c, hc, fun i j x hx => ?_⟩
  cases i with
  | none =>
    rw [norm_sub_rev]
    linarith [hone j x hx.symm]
  | some i =>
    cases j with
    | none => linarith [hone (some i) x hx]
    | some j =>
      have h1 := hone (some i) (z i j) ⟨hmem (hz1 i j), hmem (hz3 i j)⟩
      have h2 := hone (some j) (z i j) ⟨hmem (hz2 i j), hmem (hz3 i j)⟩
      have h3 := norm_sub_le_norm_sub_add_norm_sub (u (some i) (z i j) * c (some i))
        (u none (z i j) * c none) (u (some j) (z i j) * c (some j))
      rw [norm_sub_rev] at h2
      rw [hfac (hmem (hz1 i j))] at h3
      rw [hfac hx.1]
      have h4 := ht (hz1 i j) (hz2 i j) hx
      have h5 : c (some i) - star (u (some i) x) * (u (some j) x * c (some j)) =
          (c (some i) - star (u (some i) (z i j)) * (u (some j) (z i j) * c (some j))) +
          (star (u (some i) (z i j)) * u (some j) (z i j) -
            star (u (some i) x) * u (some j) x) * c (some j) := by
        noncomm_ring
      have h6 (X : ℍ[ℝ]) : ‖X * c (some j)‖ = ‖X‖ := by
        have := hc (some j)
        rw [norm_mul, this, mul_one]
      rw [h5]
      refine (norm_add_le _ _).trans ?_
      rw [h6]
      linarith

/-- **A gauge on the shell**: if the form is small in gauges on the five balls, it is so in a gauge
on the shell. -/
theorem exists_gauge_on_shell : ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧
    ∀ {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
      {u : Option (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]} {K : ℝ},
    (∀ i, ContinuousOn A (vertexBall i)) → (∀ i, ∀ x ∈ vertexBall i, ∀ w, (A x w).re = 0) →
    0 ≤ K → K ≤ κ → (∀ i, IsMorreyGauge A (vertexBall i) K (u i)) →
    ∃ v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ], ContDiffOn ℝ ∞ v thinShell ∧
      (∀ x ∈ thinShell, ‖v x‖ = 1) ∧ ∀ x ∈ thinShell, ‖leftCovDeriv A v x‖ ≤
        C * (K + ∑ i, (vertexBall i).indicator (fun x => ‖leftCovDeriv A (u i) x‖) x) := by
  classical
  obtain ⟨C, hC, hconst⟩ := exists_constants
  let ψ (i : Option (Fin 4)) : ContDiffBump (vertex i) :=
    ⟨99 / 100, 995 / 1000, by norm_num, by norm_num⟩
  have hM (i) : ∃ M, ∀ x, ‖fderiv ℝ (ψ i) x‖ ≤ M :=
    ((ψ i).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
      ((ψ i).contDiff.continuous_fderiv one_ne_zero)
  choose M hM using hM
  set M₀ := ∑ i, |M i|
  have hM₀ (i) (x) : ‖fderiv ℝ (ψ i) x‖ ≤ M₀ := (hM i x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
  have hM₀0 : 0 ≤ M₀ := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨2 + 10 * C * M₀, 1 / (2 * C), by positivity, by positivity, ?_⟩
  intro A u K hA hAi hK hKκ hu
  obtain ⟨c, hc, hcu⟩ := hconst hA hAi hK hu
  have hη : C * K ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hKκ
    linarith
  have h0 (x) (i) (hi : x ∉ vertexBall i) : (ψ i : EuclideanSpace ℝ (Fin 4) → ℝ) =ᶠ[𝓝 x] 0 := by
    rw [← notMem_tsupport_iff_eventuallyEq, (ψ i).tsupport_eq]
    exact fun h => hi (closedBall_subset_ball (by norm_num [ψ]) h)
  have hud (i) (x) (hx : x ∈ vertexBall i) : ContDiffAt ℝ ∞ (fun y => u i y * c i) x :=
    ((hu i).contDiffOn.contDiffAt (isOpen_ball.mem_nhds hx)).mul contDiffAt_const
  set V := fun y => ∑ i, ψ i y • (u i y * c i) with hV
  have hVs (x) : ContDiffAt ℝ ∞ V x := by
    refine ContDiffAt.sum fun i _ => ?_
    by_cases hx : x ∈ vertexBall i
    · exact (ψ i).contDiffAt.smul (hud i x hx)
    · refine contDiffAt_const (c := (0 : ℍ[ℝ])) |>.congr_of_eventuallyEq ?_
      filter_upwards [h0 x i hx] with y hy
      rw [hy, Pi.zero_apply, zero_smul]
  have key (x) (hx : x ∈ thinShell) : 1 / 2 ≤ ‖V x‖ ∧
      ‖leftCovDeriv A (fun y => ‖V y‖⁻¹ • V y) x‖ ≤
        2 * ∑ i with x ∈ vertexBall i, (‖leftCovDeriv A (fun y => u i y * c i) x‖ +
          C * K * ‖fderiv ℝ (ψ i) x‖) := by
    obtain ⟨i₀, hi₀⟩ := exists_norm_sub_vertex_le hx.1.le hx.2.le
    have hi₀' : x ∈ vertexBall i₀ := by
      rw [vertexBall, mem_ball, dist_eq_norm]
      linarith
    have hψ₀ : ψ i₀ x = 1 := (ψ i₀).one_of_mem_closedBall (by simpa [dist_eq_norm, ψ] using hi₀)
    set J : Finset (Option (Fin 4)) := {i | x ∈ vertexBall i} with hJ
    have hJm {i} : i ∈ J ↔ x ∈ vertexBall i := by simp [hJ]
    have h1 : 1 ≤ ∑ i ∈ J, ψ i x := hψ₀.symm.trans_le (Finset.single_le_sum (f := fun i => ψ i x)
      (fun i _ => (ψ i).nonneg) (hJm.2 hi₀'))
    have h2 (i) (hi : i ∈ J) : ‖u i x * c i‖ = 1 := by
      have := hc i
      rw [norm_mul, (hu i).norm_eq_one x (hJm.1 hi), this, mul_one]
    exact norm_leftCovDeriv_average_le (ψ := fun i => ψ i) (v := fun i y => u i y * c i) (J := J)
      (hAi i₀ x hi₀') (fun i hi => h0 x i (mt hJm.2 hi))
      (fun i _ => (ψ i).contDiff.differentiable one_ne_zero x) (fun i _ => (ψ i).nonneg) h1
      (fun i hi => (hud i x (hJm.1 hi)).differentiableAt (by simp)) h2
      (fun i hi j hj => hcu i j x ⟨hJm.1 hi, hJm.1 hj⟩) hη
  have hV0 (x) (hx : x ∈ thinShell) : V x ≠ 0 :=
    norm_pos_iff.1 (by linarith [(key x hx).1])
  refine ⟨fun y => ‖V y‖⁻¹ • V y, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact (contDiffAt_normalize (hVs x) (hV0 x hx)).contDiffWithinAt
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hV0 x hx))]
  · refine (key x hx).2.trans ?_
    set S := ∑ i, (vertexBall i).indicator (fun x => ‖leftCovDeriv A (u i) x‖) x
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => by positivity) _
    have h1 : ∑ i with x ∈ vertexBall i, (‖leftCovDeriv A (fun y => u i y * c i) x‖ +
        C * K * ‖fderiv ℝ (ψ i) x‖) ≤ S + 5 * (C * K * M₀) := by
      rw [Finset.sum_add_distrib]
      refine add_le_add ?_ ?_
      · rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : x ∈ vertexBall i
        · have hd := ((hu i).contDiffOn.contDiffAt
            (isOpen_ball.mem_nhds hi)).differentiableAt (by simp)
          rw [if_pos hi, indicator_of_mem hi, norm_leftCovDeriv_mul_const hd (hc i)]
        · rw [if_neg hi, indicator_of_notMem hi]
      · refine (Finset.sum_le_card_nsmul _ _ (C * K * M₀) fun i _ => by
          gcongr
          exact hM₀ i x).trans ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    nlinarith [mul_nonneg (mul_nonneg hC.le hM₀0) hS]

end FurtherProofs.PropertyP
