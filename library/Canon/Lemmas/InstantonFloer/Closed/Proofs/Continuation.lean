/-
Solutions of finite energy and regularity for interpolating data.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.SolutionOnto
import Canon.InstantonFloer.Closed.Proofs.Trajectory.FiniteEnergy
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBubbleLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.UniformEndDecay

/-!
# Finite energy and regularity for interpolating data

The solutions of the time dependent equation of interpolating data approach critical points
exponentially by definition.  Where all critical points are non-degenerate this is automatic for a
solution with finite energy at both ends.  Over an integral homology sphere the data are regular
exactly if no solution has an obstruction, a decaying family of 1-forms orthogonal to the image of
the linearised operator.

## Main results

* `InstantonFloer.Closed.Homotopy.exists_isFlowLine_iff`: solutions of finite energy.
* `InstantonFloer.Closed.Homotopy.isRegular_iff_forall_eq_zero`: regular data.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory FarTopology.InstantonClosed FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Closed.Homotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M] {e e' : OrientedFrame o}

section End

variable {P : PerturbationFamily e} {π : P.Element} {A : ℝ → Form M} (hA : IsSmoothPath A)
  (hA' : ∀ t, IsConnection (A t))
include hA hA'

/-- A path which far out solves the flow equation with bounded velocity is bounded with all
derivatives in local gauges. -/
private theorem exists_jets {S : Set ℝ} {a b V : ℝ} (h : ∀ t ∈ S, t ∉ Icc a b →
      ∀ s ∈ Icc (t - 1) (t + 2), formVelocity A s = vectorField P π (A s) ∧
        ∀ i x, ‖formVelocity A s i x‖ ≤ V) :
    ∃ B : ℕ → List (Fin 3) → ℝ, ∀ t ∈ S, ∃ g ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x,
      ‖e.iteratedDeriv u (formVelocity^[k] (fun r => gaugeTransform e g (A r)) s i) x‖ ≤ B k u := by
  obtain ⟨J, hJ⟩ := hasJetBounds P π V 3 1 one_pos
  obtain ⟨C, hC⟩ := exists_jets_bound_of_isSmoothPath hA e a (b + 1)
  refine ⟨fun k u => max (J k u) (C k u), fun t ht => ?_⟩
  by_cases hab : t ∈ Icc a b
  · refine ⟨fun _ => 1, (gaugeGroup M).one_mem, fun s hs k u i x => ?_⟩
    rw [show (fun r => gaugeTransform e (fun _ => (1 : ℍ[ℝ])) (A r)) = A from
      funext fun r => gaugeTransform_const_one _]
    exact (hC s ⟨hab.1.trans hs.1, hs.2.trans (by linarith [hab.2])⟩ k u i x).trans
      (le_max_right _ _)
  · obtain ⟨g, hg, hgB⟩ := hJ A hA hA' (t - 1) (t + 2) (by linarith)
      (fun s hs => (h t ht hab s hs).1) fun s hs => (h t ht hab s hs).2
    exact ⟨g, hg, fun s hs k u i x => (hgB s ⟨by linarith [hs.1], by linarith [hs.2]⟩ k u i x).trans
      (le_max_left _ _)⟩

omit [ConnectedSpace M] in
/-- Where the energy of the windows tends to zero the velocity is bounded far out. -/
private theorem eventually_norm_velocity_le {l : Filter ℝ}
    (hflow : ∀ᶠ t in l, ∀ s ∈ Icc (t - 1) (t + 1), formVelocity A s = vectorField P π (A s))
    (hl : Tendsto (fun t => ∫ s in (t - 1)..(t + 1), l2Inner e (formVelocity A s)
      (formVelocity A s)) l (𝓝 0)) : ∃ V, ∀ᶠ t in l, ∀ i x, ‖formVelocity A t i x‖ ≤ V := by
  obtain ⟨ε, hε, h⟩ := exists_velocity_le_of_small P π
  obtain ⟨V, hV⟩ := h 1 one_pos
  refine ⟨V, ?_⟩
  filter_upwards [hflow, hl.eventually_le_const hε] with t ht hlt
  exact hV A hA hA' t ht hlt

/-- The ends of a solution with finite energy on the left. -/
private theorem exists_jets_Iic (hflow : ∀ t ≤ (0 : ℝ), formVelocity A t = vectorField P π (A t))
    (hE : IntegrableOn (fun t => l2Inner e (formVelocity A t) (formVelocity A t)) (Iic 0)) :
    (∃ B : ℕ → List (Fin 3) → ℝ, ∀ t ≤ 0, ∃ g ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x,
      ‖e.iteratedDeriv u (formVelocity^[k] (fun r => gaugeTransform e g (A r)) s i) x‖ ≤ B k u) ∧
    ∃ m, ∀ t ≤ 0, perturbedChernSimons P π (A t) ≤ m := by
  have hi := fun a b => (continuous_energy e hA).intervalIntegrable (μ := volume) a b
  have hlim := (intervalIntegral_tendsto_integral_Iic 0 hE
    (tendsto_atBot_add_const_right atBot (-1) tendsto_id)).sub
      (intervalIntegral_tendsto_integral_Iic 0 hE
        (tendsto_atBot_add_const_right atBot 1 tendsto_id))
  rw [sub_self] at hlim
  obtain ⟨V, hV⟩ := eventually_norm_velocity_le hA hA' (P := P) (π := π) (l := atBot)
    ((eventually_le_atBot (-1)).mono fun t ht s hs => hflow s (by linarith [hs.2]))
    (hlim.congr fun t => sub_eq_of_eq_add
      (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)).symm)
  obtain ⟨T, hT⟩ := eventually_atBot.1 hV
  refine ⟨exists_jets hA hA' (P := P) (π := π) (S := Iic 0) (a := min T 0 - 2) (b := 0) (V := V)
    fun t ht htT s hs => ?_, perturbedChernSimons P π (A 0) + (2 * Real.pi ^ 2)⁻¹ *
      ∫ t in Iic 0, l2Inner e (formVelocity A t) (formVelocity A t), fun t ht => ?_⟩
  · have h1 : t < min T 0 - 2 := lt_of_not_ge fun h => htT ⟨h, ht⟩
    have h2 := min_le_left T 0
    have h3 := min_le_right T 0
    exact ⟨hflow s (by linarith [hs.2]), hT s (by linarith [hs.2])⟩
  · have h := integral_Icc_energy hA hA' ht fun s hs => hflow s hs.2
    have h1 : ∫ s in Icc t 0, l2Inner e (formVelocity A s) (formVelocity A s) ≤
        ∫ s in Iic 0, l2Inner e (formVelocity A s) (formVelocity A s) :=
      setIntegral_mono_set hE (.of_forall fun s => l2Inner_self_nonneg _)
        (LE.le.eventuallyLE Icc_subset_Iic_self)
    rw [h, ← le_inv_mul_iff₀ (by positivity)] at h1
    linarith

/-- The ends of a solution with finite energy on the right. -/
private theorem exists_jets_Ici (hflow : ∀ t ≥ (1 : ℝ), formVelocity A t = vectorField P π (A t))
    (hE : IntegrableOn (fun t => l2Inner e (formVelocity A t) (formVelocity A t)) (Ici 1)) :
    (∃ B : ℕ → List (Fin 3) → ℝ, ∀ t ≥ 1, ∃ g ∈ gaugeGroup M, ∀ s ∈ Icc t (t + 1), ∀ k u i x,
      ‖e.iteratedDeriv u (formVelocity^[k] (fun r => gaugeTransform e g (A r)) s i) x‖ ≤ B k u) ∧
    ∃ m, ∀ t ≥ 1, m ≤ perturbedChernSimons P π (A t) := by
  have hi := fun a b => (continuous_energy e hA).intervalIntegrable (μ := volume) a b
  have hlim := (intervalIntegral_tendsto_integral_Ioi 1 (hE.mono_set Ioi_subset_Ici_self)
    (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub
      (intervalIntegral_tendsto_integral_Ioi 1 (hE.mono_set Ioi_subset_Ici_self)
        (tendsto_atTop_add_const_right atTop (-1) tendsto_id))
  rw [sub_self] at hlim
  obtain ⟨V, hV⟩ := eventually_norm_velocity_le hA hA' (P := P) (π := π) (l := atTop)
    ((eventually_ge_atTop 2).mono fun t ht s hs => hflow s (by linarith [hs.1]))
    (hlim.congr fun t => intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _))
  obtain ⟨T, hT⟩ := eventually_atTop.1 hV
  refine ⟨exists_jets hA hA' (P := P) (π := π) (S := Ici 1) (a := 1) (b := max T 1 + 1) (V := V)
    fun t ht htT s hs => ?_, perturbedChernSimons P π (A 1) - (2 * Real.pi ^ 2)⁻¹ *
      ∫ t in Ici 1, l2Inner e (formVelocity A t) (formVelocity A t), fun t ht => ?_⟩
  · have h1 : max T 1 + 1 < t := lt_of_not_ge fun h => htT ⟨ht, h⟩
    have h2 := le_max_left T 1
    have h3 := le_max_right T 1
    exact ⟨hflow s (by linarith [hs.1]), hT s (by linarith [hs.1])⟩
  · have h := integral_Icc_energy hA hA' ht fun s hs => hflow s hs.1
    have h1 : ∫ s in Icc 1 t, l2Inner e (formVelocity A s) (formVelocity A s) ≤
        ∫ s in Ici 1, l2Inner e (formVelocity A s) (formVelocity A s) :=
      setIntegral_mono_set hE (.of_forall fun s => l2Inner_self_nonneg _)
        (LE.le.eventuallyLE Icc_subset_Ici_self)
    rw [h, ← le_inv_mul_iff₀ (by positivity)] at h1
    linarith

omit [ConnectedSpace M] hA' in
/-- The energy of a path which approaches its end exponentially is finite. -/
private theorem integrableOn_energy (f : OrientedFrame o) {S : Set ℝ} (hS : MeasurableSet S)
    {γ : Form M} (h : IsExpSmall e S fun t => ((0 : M → ℍ[ℝ]), A t - γ)) :
    IntegrableOn (fun t => l2Inner f (formVelocity A t) (formVelocity A t)) S := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨C, hC⟩ := h 1 []
  obtain ⟨V, hV, hle⟩ := exists_l2Inner_le_sq f
  refine ((integrable_exp_neg_abs_time (add_pos hδ hδ)).const_mul
    (V * |C| ^ 2)).integrableOn.mono' (continuous_energy f hA).aestronglyMeasurable.restrict
      ((ae_restrict_mem hS).mono fun t ht => ?_)
  rw [Real.norm_of_nonneg (l2Inner_self_nonneg _)]
  refine (hle _ (|C| * Real.exp (-δ * |t|)) (by positivity) fun i x => ?_).trans_eq ?_
  · have h1 := (hC t ht x).2 i
    have h2 : e.iteratedDeriv [] ((timeDeriv^[1] (fun s => ((0 : M → ℍ[ℝ]), A s - γ)) t).2 i) x =
        formVelocity A t i x := deriv_sub_const _
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  · rw [mul_pow, ← Real.exp_nat_mul]
    push_cast
    ring_nf

end End

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- **The trajectories of interpolating data are the solutions of finite energy**: a smooth path of
connections which solves the time dependent flow equation runs between critical points, and
approaches them exponentially, exactly if the energy of its velocity at both ends is finite. -/
theorem exists_isFlowLine_iff (hP : ∀ α ∈ criticalSet P π, IsNondegenerate P π α)
    (hP' : ∀ β ∈ criticalSet P' π', IsNondegenerate P' π' β) {A : ℝ → Form M} :
    (∃ α ∈ criticalSet P π, ∃ β ∈ criticalSet P' π', H.IsFlowLine α β A) ↔
      (∀ t, IsConnection (A t)) ∧
        (∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => A p.1 a p.2) ∧
          (∀ t a x, deriv (fun s => A s a x) t = (matForm (H.frameVelocity t) (A t) +
            starCurvature (H.frame t) (A t) + H.gradient t (A t)) a x) ∧
            IntegrableOn (fun t => ∫ x, ∑ a, ‖deriv (fun s => A s a x) t‖ ^ 2
              ∂Manifold.frameVolume e.toFun) (Iic 0) ∧
              IntegrableOn (fun t => ∫ x, ∑ a, ‖deriv (fun s => A s a x) t‖ ^ 2
                ∂Manifold.frameVolume e'.toFun) (Ici 1) := by
  have hl (f : OrientedFrame o) (t : ℝ) : ∫ x, ∑ a, ‖deriv (fun s => A s a x) t‖ ^ 2
      ∂Manifold.frameVolume f.toFun = l2Inner f (formVelocity A t) (formVelocity A t) :=
    integral_velocityDensity_eq_l2Inner _
  simp only [hl]
  constructor
  · rintro ⟨α, hα, β, hβ, hA', hA, hflow, hm, hp⟩
    exact ⟨hA', hA, hflow, integrableOn_energy hA e measurableSet_Iic hm,
      (integrableOn_energy hA e' measurableSet_Ici hp).mono_set (Ici_subset_Ici.2 zero_le_one)⟩
  · rintro ⟨hA', hA, hflow, hm, hp⟩
    have hf (t : ℝ) : formVelocity A t = matForm (H.frameVelocity t) (A t) +
        starCurvature (H.frame t) (A t) + H.gradient t (A t) :=
      funext fun a => funext fun x => hflow t a x
    have hleft : ∀ t ≤ (0 : ℝ), formVelocity A t = vectorField P π (A t) := fun t ht =>
      formVelocity_eq_of_closure hA hA'
        (fun s (hs : s ∈ Iio (0 : ℝ)) => (hf s).trans (flowField_of_neg H hs _))
        t (by rw [closure_Iio]; exact ht)
    have hright : ∀ t ≥ (1 : ℝ), formVelocity A t = vectorField P' π' (A t) := fun t ht =>
      formVelocity_eq_of_closure hA hA'
        (fun s (hs : s ∈ Ioi (1 : ℝ)) => (hf s).trans (flowField_of_one_lt H hs _))
        t (by rw [closure_Ioi]; exact ht)
    obtain ⟨⟨B, hB⟩, m, hm⟩ := exists_jets_Iic hA hA' hleft hm
    obtain ⟨⟨B', hB'⟩, m', hm'⟩ := exists_jets_Ici hA hA' hright hp
    exact exists_isFlowLine_homotopy_of_bounded H hA hA' hf hB hB' hm hm'
      (fun γ hγ => exists_gap_of_isNondegenerate P hγ.1 (hP γ hγ))
      fun γ hγ => exists_gap_of_isNondegenerate P' hγ.1 (hP' γ hγ)

/-- **Interpolating data are regular exactly if no solution has an obstruction**: over an integral
homology sphere, and where the critical points of both ends are non-degenerate, no decaying family
of 1-forms but zero is orthogonal to the image of the linearised operator of a solution. -/
theorem isRegular_iff_forall_eq_zero (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hP : ∀ α ∈ criticalSet P π, IsNondegenerate P π α)
    (hP' : ∀ β ∈ criticalSet P' π', IsNondegenerate P' π' β) :
    H.IsRegular ↔ ∀ α ∈ criticalSet P π, ∀ β ∈ criticalSet P' π', ∀ A, H.IsFlowLine α β A →
      ∀ c ∈ sections e, (∀ t x, (c t).1 x = 0) →
        (∀ u ∈ sections e, ∫ t, ∫ x, pairInner (H.linearizedOperator A u t) (c t) x
          ∂Manifold.frameVolume e.toFun = 0) → c = 0 :=
  ⟨fun h α hα β hβ A hA _ hc _ => homotopy_eq_zero_of_orthogonal H hA (h α hα β hβ A hA) hc,
    fun h α hα β hβ A hA => isRegularSolution_of_no_cokernel H hA (hP α hα) (hP' β hβ) hM hα.1 hβ.1
      (h α hα β hβ A hA)⟩

end InstantonFloer.Closed.Homotopy
