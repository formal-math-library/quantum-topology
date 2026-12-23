/-
The Coulomb gauge of a path of connections of bounded energy.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SpinorBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SlabBounds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Coulomb

/-!
# The Coulomb gauge of a path of connections

A path of connections on a three-manifold, cut off in the time, is a one-form on the cylinder. Its
exterior derivative is bounded in `L²` by the curvature and the speed, so the Coulomb gauge on the
cylinder bounds it in `L²_1`.

## Main result

* `FurtherProofs.MonopoleKnot.exists_coulombForm`: the Coulomb gauge.
-/

open scoped ContDiff NNReal
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))

/-- A smooth cut-off of an interval. -/
private theorem exists_interval_cutoff {a a' b' b : ℝ} (ha : a < a') (hab : a' ≤ b')
    (hb : b' < b) : ∃ (β : ℝ → ℝ) (U : Set ℝ) (N : ℝ), ContDiff ℝ ∞ β ∧ tsupport β ⊆ Icc a b ∧
      IsOpen U ∧ Icc a' b' ⊆ U ∧ (∀ t ∈ U, β t = 1) ∧ ∀ t, |β t| ≤ N ∧ |deriv β t| ≤ N := by
  set δ := min (a' - a) (b - b')
  have hδ : 0 < δ := lt_min (sub_pos.2 ha) (sub_pos.2 hb)
  let β : ContDiffBump ((a' + b') / 2) := ⟨(b' - a') / 2 + δ / 2, (b' - a') / 2 + δ, by
    linarith, by linarith⟩
  obtain ⟨N₁, h1⟩ := β.hasCompactSupport.exists_bound_of_continuous β.continuous
  obtain ⟨N₂, h2⟩ := β.hasCompactSupport.deriv.exists_bound_of_continuous
    ((β.contDiff (n := 1)).continuous_deriv le_rfl)
  refine ⟨β, Metric.ball ((a' + b') / 2) ((b' - a') / 2 + δ / 2), max N₁ N₂, β.contDiff, ?_,
    Metric.isOpen_ball, fun t ht => ?_, fun t ht => β.one_of_mem_closedBall
      (Metric.ball_subset_closedBall ht), fun t => ⟨(h1 t).trans (le_max_left _ _),
        (h2 t).trans (le_max_right _ _)⟩⟩
  · have hr : β.rOut = (b' - a') / 2 + δ := rfl
    rw [β.tsupport_eq, Real.closedBall_eq_Icc, hr]
    exact Icc_subset_Icc (by linarith [min_le_left (a' - a) (b - b')])
      (by linarith [min_le_right (a' - a) (b - b')])
  · rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩


include hdir in
/-- **The Coulomb gauge of a path of connections** of bounded energy. -/
theorem exists_coulombForm [T2Space Y] (R : ℝ) {a a' b' b : ℝ} (ha : a < a') (hab : a' ≤ b')
    (hb : b' < b) : ∃ C : ℝ≥0, ∀ (w : ℝ → MonopoleFloer.Field Y) (D : ℝ × Y → ℝ),
      IsSmoothFamily w → Continuous D → (∀ p, ∑ k, starCurvature he u (w p.1).1 p.2 k ^ 2 +
        ∑ i, (w p.1).1 p.2 i ^ 2 + ∑ i, (timeDeriv 1 w p.1).1 p.2 i ^ 2 ≤ D p) →
      ∫ t in a..b, ∫ y, D (t, y) ∂frameVolume e ≤ R →
      ∃ (θ : ℝ × Y → ℝ) (B : Fin 4 → ℝ × Y → ℝ) (U : Set ℝ),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ θ ∧
        (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (B i)) ∧ IsOpen U ∧ Icc a' b' ⊆ U ∧
        (∀ i p, p.1 ∈ U → B i p = (Fin.cons 0 ((w p.1).1 p.2) : Fin 4 → ℝ) i -
          frameDeriv (cylinderFrame e) i θ p) ∧
        (∀ p, p.1 ∈ Icc a' b' → ∑ i, (frameDeriv (cylinderFrame e) i (B i) p +
          frameDivergence (isLocalFrameOn_cylinderFrame he) i p * B i p) = 0) ∧
        ∑ i, sobolevSize (cylinderFrame e) univ 1 (B i) ≤ C := by
  obtain ⟨β, U, N, hβ, hβs, hU, hU', hβ1, hN⟩ := exists_interval_cutoff ha hab hb
  obtain ⟨K, hK0, hK⟩ := exists_abs_exteriorDeriv_le he hdir
  obtain ⟨C, hC⟩ := exists_coulomb he (max |a| |b|)
  have hab' : a ≤ b := by linarith
  have hce := isLocalFrameOn_cylinderFrame he
  have hβ0 : ∀ t, t ∉ Icc a b → β t = 0 ∧ deriv β t = 0 := fun t ht =>
    ⟨image_eq_zero_of_notMem_tsupport fun h => ht (hβs h), image_eq_zero_of_notMem_tsupport
      fun h => ht (hβs (tsupport_deriv_subset h))⟩
  set R' := 4 * N ^ 2 * (R + (b - a) * (K ^ 2 * (frameVolume e).real univ))
  set r : ℝ≥0 := (R' ^ ((2 : ℕ) : ℝ)⁻¹).toNNReal
  refine ⟨C * (4 * r + 16 * r), fun w D hw hDc hD hR => ?_⟩
  have hD1 : ∀ p, ∑ i, (w p.1).1 p.2 i ^ 2 + ∑ i, (timeDeriv 1 w p.1).1 p.2 i ^ 2 ≤ D p := fun p =>
    (add_le_add (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)) le_rfl).trans
      (hD p)
  have hD0 : ∀ p, 0 ≤ D p := fun p => (by positivity : (0 : ℝ) ≤ _).trans (hD1 p)
  have hsq : ∀ p s t, s ^ 2 + t ^ 2 ≤ 2 * (D p + K ^ 2) →
      (deriv β p.1 * s + β p.1 * t) ^ 2 ≤ 4 * N ^ 2 * (D p + K ^ 2) := fun p s t h => by
    have h1 := sq_le_sq' (abs_le.1 (hN p.1).1).1 (abs_le.1 (hN p.1).1).2
    have h2 := sq_le_sq' (abs_le.1 (hN p.1).2).1 (abs_le.1 (hN p.1).2).2
    nlinarith [sq_nonneg (deriv β p.1 * s - β p.1 * t), mul_le_mul_of_nonneg_right h1 (sq_nonneg t),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg s), mul_le_mul_of_nonneg_left h (sq_nonneg N)]
  have hGR : ∫ t in a..b, ∫ y, 4 * N ^ 2 * (D (t, y) + K ^ 2) ∂frameVolume e ≤ R' := by
    have := isFiniteMeasure_frameVolume he
    have h1 : ∀ t, ∫ y, 4 * N ^ 2 * (D (t, y) + K ^ 2) ∂frameVolume e =
        4 * N ^ 2 * (∫ y, D (t, y) ∂frameVolume e + K ^ 2 * (frameVolume e).real univ) := by
      intro t
      have h2 : Integrable (fun y => D (t, y)) (frameVolume e) :=
        integrable_frameVolume he (hDc.comp (f := fun y : Y => (t, y)) (by fun_prop))
      rw [integral_const_mul, integral_add h2 (integrable_const _), integral_const, smul_eq_mul,
        mul_comm (K ^ 2)]
    simp only [h1]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((continuous_integral_frameVolume he hDc).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hR le_rfl) (by positivity)
  have hle : ∀ {F : ℝ × Y → ℝ}, Continuous F → (∀ p : ℝ × Y, p.1 ∉ Icc a b → F p = 0) →
      (∀ p, F p ^ 2 ≤ 4 * N ^ 2 * (D p + K ^ 2)) →
      eLpNorm F 2 (frameVolume (cylinderFrame e)) ≤ r := fun {F} hF h0 h => by
    rw [← eLpNorm_restrict_eq_of_support_subset (s := Icc a b ×ˢ univ) fun p hp =>
      ⟨not_not.1 fun h => hp (h0 p h), mem_univ _⟩]
    exact eLpNorm_slab_le he hF (continuous_const.mul (hDc.add continuous_const)) two_ne_zero hab'
      (fun p _ => by simpa using h p) hGR
  set A : Fin 4 → ℝ × Y → ℝ := Fin.cons 0 fun k p => β p.1 * (w p.1).1 p.2 k with hA
  have hAs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (A i) := fun i =>
    Fin.cases contMDiff_const (fun k => (contMDiff_comp_time hβ).mul
      (contMDiff_pi_space.1 hw.1 k)) i
  have hA0 : ∀ i, ∀ p : ℝ × Y, p.1 ∉ Icc a b → A i p = 0 := fun i p hp =>
    Fin.cases rfl (fun k => by simp [hA, (hβ0 _ hp).1]) i
  obtain ⟨θ, hθ, hdiv, hsize⟩ := hC A hAs fun i => closure_minimal (fun p hp =>
    ⟨abs_le.1 (abs_le_max_abs_abs (not_not.1 fun h => hp (hA0 i p h)).1
      (not_not.1 fun h => hp (hA0 i p h)).2), mem_univ _⟩) (isClosed_Icc.prod isClosed_univ)
  refine ⟨θ, fun i x => A i x - frameDeriv (cylinderFrame e) i θ x, U, hθ, fun i =>
    (hAs i).sub (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hce i) hθ), hU, hU',
    fun i p hp => ?_, fun p hp => hdiv p (abs_le_max_abs_abs (ha.le.trans hp.1)
      (hp.2.trans hb.le)), hsize.trans ?_⟩
  · refine congrArg (· - frameDeriv (cylinderFrame e) i θ p) (Fin.cases rfl (fun k => ?_) i)
    simp [hA, hβ1 _ hp]
  · have h1 : ∀ i j, eLpNorm (fun x => frameDeriv (cylinderFrame e) i (A j) x -
        frameDeriv (cylinderFrame e) j (A i) x - ∑ k, structureFunction hce i j k x * A k x) 2
          (frameVolume (cylinderFrame e)) ≤ r := fun i j => by
      have h2 : ∀ p, ∃ s t, frameDeriv (cylinderFrame e) i (A j) p -
          frameDeriv (cylinderFrame e) j (A i) p - ∑ k, structureFunction hce i j k p * A k p =
            deriv β p.1 * s + β p.1 * t ∧ s ^ 2 + t ^ 2 ≤ 2 * (D p + K ^ 2) := fun p => by
        have e0 : ∀ i, frameDeriv (cylinderFrame e) i (A 0) p = 0 := fun i =>
          frameDeriv_fun_const _ i 0 p
        have e1 : ∀ k : Fin 3, frameDeriv (cylinderFrame e) 0 (A k.succ) p =
            deriv β p.1 * (w p.1).1 p.2 k + β p.1 * (timeDeriv 1 w p.1).1 p.2 k := fun k => by
          rw [PropertyP.frameDeriv_cylinderFrame_zero ((hAs k.succ).mdifferentiableAt (by simp))]
          exact ((hβ.differentiable (by simp) p.1).hasDerivAt.mul
            (hasDerivAt_pi.1 (hasDerivAt_timeDeriv hw p.1 p.2).1 k)).deriv
        have e2 : ∀ i k : Fin 3, frameDeriv (cylinderFrame e) i.succ (A k.succ) p =
            β p.1 * frameDeriv e i (fun y => (w p.1).1 y k) p.2 := fun i k => by
          rw [PropertyP.frameDeriv_cylinderFrame_succ ((hAs k.succ).mdifferentiableAt (by simp))]
          exact frameDeriv_const_smul i (β p.1)
            ((contMDiff_pi_space.1 (isSmoothField_slice hw p.1).1 k).mdifferentiableAt (by simp))
        have hz : ∀ k : Fin 3, (w p.1).1 p.2 k ^ 2 + (timeDeriv 1 w p.1).1 p.2 k ^ 2 ≤
            2 * (D p + K ^ 2) := fun k => by
          have h3 := Finset.single_le_sum (f := fun i => (w p.1).1 p.2 i ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
          have h4 := Finset.single_le_sum (f := fun i => (timeDeriv 1 w p.1).1 p.2 i ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
          linarith [hD0 p, hD1 p, sq_nonneg K]
        have ez : ∀ {i j : Fin 4}, i = 0 ∨ j = 0 → ∑ k, structureFunction hce i j k p * A k p = 0 :=
          fun h => Finset.sum_eq_zero fun k _ => by
            rw [PropertyP.structureFunction_cylinderFrame_eq_zero he h, zero_mul]
        refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
        · exact ⟨0, 0, by rw [e0, ez (Or.inl rfl)]; ring, by linarith [hD0 p, sq_nonneg K]⟩
        · exact ⟨_, _, by rw [e0, e1, ez (Or.inl rfl), sub_zero, sub_zero], hz j⟩
        · exact ⟨-(w p.1).1 p.2 i, -(timeDeriv 1 w p.1).1 p.2 i, by
            rw [e0, e1, ez (Or.inr rfl)]; ring, by simpa using hz i⟩
        · refine ⟨0, frameDeriv e i (fun y => (w p.1).1 y j) p.2 -
            frameDeriv e j (fun y => (w p.1).1 y i) p.2 -
              ∑ k, structureFunction he i j k p.2 * (w p.1).1 p.2 k, ?_, ?_⟩
          · rw [e2, e2, Fin.sum_univ_succ, show A 0 p = 0 from rfl]
            simp only [PropertyP.structureFunction_cylinderFrame_succ he, show ∀ k : Fin 3,
              A k.succ p = β p.1 * (w p.1).1 p.2 k from fun _ => rfl, mul_left_comm _ (β p.1),
              ← Finset.mul_sum]
            ring
          · have h3 : 0 ≤ ∑ k, starCurvature he u (w p.1).1 p.2 k ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            have h4 := pow_le_pow_left₀ (abs_nonneg _) (hK (w p.1) p.2 i j) 2
            rw [sq_abs] at h4
            have h5 : ∑ k, starCurvature he u (w p.1).1 p.2 k ^ 2 ≤ D p :=
              ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
                (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans (hD p)
            nlinarith [Real.sq_sqrt h3,
              sq_nonneg (√(∑ k, starCurvature he u (w p.1).1 p.2 k ^ 2) - K)]
      refine hle ?_ (fun p hp => ?_) fun p => ?_
      · exact (((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hce i) (hAs j)).sub
          (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hce j) (hAs i))).sub
            (ContMDiff.sum fun k _ => (contMDiff_structureFunction hce i j k).mul
              (hAs k))).continuous
      · obtain ⟨s, t, h3, -⟩ := h2 p
        rw [h3, (hβ0 _ hp).1, (hβ0 _ hp).2]
        ring
      · obtain ⟨s, t, h3, h4⟩ := h2 p
        rw [h3]
        exact hsq p s t h4
    have h2 : ∀ i, eLpNorm (A i) 2 (frameVolume (cylinderFrame e)) ≤ r := fun i =>
      hle (hAs i).continuous (hA0 i) fun p => by
        have h3 := hsq p 0 ((Fin.cons 0 ((w p.1).1 p.2) : Fin 4 → ℝ) i) (by
          refine Fin.cases ?_ (fun k => ?_) i
          · simpa using add_nonneg (hD0 p) (sq_nonneg K)
          · have h4 := Finset.single_le_sum (f := fun i => (w p.1).1 p.2 i ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
            have h5 : 0 ≤ ∑ i, (timeDeriv 1 w p.1).1 p.2 i ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            simp only [Fin.cons_succ]
            linarith [hD0 p, hD1 p, sq_nonneg K])
        rwa [mul_zero, zero_add, show β p.1 * (Fin.cons 0 ((w p.1).1 p.2) : Fin 4 → ℝ) i = A i p
          from Fin.cases (mul_zero _) (fun _ => rfl) i] at h3
    refine (mul_le_mul_right (add_le_add (Finset.sum_le_sum fun i _ => h2 i)
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j)) _).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

end FurtherProofs.MonopoleKnot
