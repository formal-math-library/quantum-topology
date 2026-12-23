/-
Critical points of a perturbed Chern-Simons function which are near each other.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Gap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.NewtonStep

/-!
# Critical connections are isolated

Let all critical points of a perturbed Chern-Simons function be irreducible and non-degenerate.  Two
critical connections which are near each other, in the supremum norm and up to gauge
transformations, are gauge equivalent.  For this they are compared in a harmonic gauge, in which the
extended Hessian of their difference is quadratically small.  So there are finitely many classes.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.exists_isGaugeEquivalent_of_norm_le`: critical
  connections near each other.
* `FurtherProofs.InstantonKnot.SliceTerm.finite_criticalClass`: there are finitely many classes.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceTerm

/-- The imaginary part of a quaternion. -/
private def imPart : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] where
  toFun := Quaternion.im
  map_add' p q := by simp
  map_smul' c p := by simp

private theorem im_eq (q : ℍ[ℝ]) : q.im = (2⁻¹ : ℝ) • (q - star q) := by
  ext <;> simp [← two_mul]

private theorem isParallel_im {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} (F : QuaternionBundle T) :
    IsParallel F.toMetricBundle F.toMetricBundle imPart where
  turn {k x} _ p := by
    show F.turn k x p.im = (F.turn k x p).im
    rw [im_eq, im_eq, map_smul, map_sub, F.turn_star]
  form {k x} _ i p := by
    show F.form k i x p.im = (F.form k i x p).im
    rw [im_eq, im_eq, map_smul, map_sub, F.form_star]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} (S : SliceTerm F)

/-- **Critical connections near each other** are gauge equivalent. -/
theorem exists_isGaugeEquivalent_of_norm_le (hS : S.IsRegular) : ∃ δ > 0, ∀ X X', S.IsCritical X →
    S.IsCritical X' → (∃ g ∈ F.gaugeGroup, ∀ x, ‖F.gaugeTransform g X x - X' x‖ ≤ δ) →
      F.IsGaugeEquivalent X X' := by
  obtain ⟨δ, hδ, c, hc, hgap⟩ := S.exists_norm_le_hessian hS
  obtain ⟨C, hC, hsup⟩ := S.exists_norm_le_of_hessian hδ.le hc
  obtain ⟨D, hD, hquad⟩ := S.exists_norm_gradient_add_le
  obtain ⟨ε, hε, hgauge⟩ := QuaternionBundle.exists_harmonicGauge_le T S.bound
    (η := (2 * C * (6 + D))⁻¹) (by positivity)
  set η := (2 * C * (6 + D))⁻¹ with hη
  have hη0 : 0 < η := by positivity
  refine ⟨ε, hε, fun X X' hX hX' ⟨g, hg, hgX⟩ => .trans ⟨g, hg, rfl⟩ ?_⟩
  have hcurv {A} (hA : S.IsCritical A) (i j : Fin 3) (x : N) : ‖F.curvature A i j x‖ ≤ S.bound :=
    (S.norm_curvature_le hA.1 i j x).trans_eq (by
      rw [(S.isCritical_iff.1 hA).2, norm_zero, zero_add])
  have hA := hX.gaugeTransform hg
  obtain ⟨u, hu, a, μ, -, ha, haη, hv, hdiv, -⟩ := hgauge F _ X' hA.1 hX'.1 (hcurv hA) (hcurv hX')
    hgX
  have hB := hA.gaugeTransform hu
  set B := F.gaugeTransform u (F.gaugeTransform g X)
  refine ⟨u, hu, ?_⟩
  -- the difference is the imaginary part of `a`
  have hw : F.IsConnection (B - X') := hB.1.sub hX'.1
  set w := B - X'
  have hwa (x : N) (i : Fin 3) : w x i = (a x i).im := sub_eq_of_eq_add' (hv x i)
  have hwη (x : N) : ‖w x‖ ≤ η := by
    refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) (haη x)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hwa, sq, sq, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def', Quaternion.normSq_def']
    simp [sq_nonneg]
  have h1 (x : N) : (S.hessian hX'.1 (formPair hw) x).1.fst =
      -∑ i, (2 * (a x i).re) • w x i := by
    have h := (isParallel_im (F.recentre hX'.1.1)).divergence (ha.isDiffAt x)
    have h' : (fun y => mapForm 3 imPart (a y)) = w :=
      funext fun y => PiLp.ext fun i => (hwa y i).symm
    rw [h', hdiv] at h
    rw [hessian_formPair_fst, ← QuaternionBundle.divergence_recentre hX'.1.1, h, map_sub, map_neg,
      map_sum]
    refine (congrArg (· - _) (neg_eq_zero.2 (Quaternion.im_coe μ))).trans ((zero_sub _).trans
      (congrArg _ (Finset.sum_congr rfl fun i _ => ?_)))
    rw [hwa]
    show (a x i * a x i).im = _
    ext <;> simp <;> ring
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    hw.1.continuous_norm.continuousOn
  replace hy (x : N) : ‖w x‖ ≤ ‖w y‖ := hy (mem_univ x)
  have h2 (x : N) : ‖S.hessian hX'.1 (formPair hw) x‖ ≤ (6 + D) * η * ‖w y‖ := by
    have h3 : ‖(S.hessian hX'.1 (formPair hw) x).1.fst‖ ≤ 6 * η * ‖w y‖ := by
      rw [h1, norm_neg]
      refine (norm_sum_le_of_le (n := fun _ => 2 * η * ‖w y‖) _ fun i _ => ?_).trans_eq ?_
      · have h4 : |(a x i).re| ≤ η := by
          refine (abs_le_of_sq_le_sq ?_ (norm_nonneg _)).trans
            ((PiLp.norm_apply_le _ i).trans (haη x))
          rw [sq ‖_‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
          linarith [sq_nonneg (a x i).imI, sq_nonneg (a x i).imJ, sq_nonneg (a x i).imK]
        rw [norm_smul, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]
        gcongr
        exact (PiLp.norm_apply_le _ i).trans (hy x)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    have h4 : ‖(S.hessian hX'.1 (formPair hw) x).1.snd‖ ≤ D * η * ‖w y‖ := by
      have h5 := hquad X' w hX'.1 hw _ hy x
      rw [show X' + w = B from add_sub_cancel _ _, (S.isCritical_iff.1 hX').2,
        (S.isCritical_iff.1 hB).2, sub_zero, zero_sub, norm_neg, sq, ← mul_assoc] at h5
      refine h5.trans ?_
      gcongr
      exact hwη y
    have h5 : (S.hessian hX'.1 (formPair hw) x).1 =
        WithLp.toLp 2 ((S.hessian hX'.1 (formPair hw) x).1.fst, 0) +
          WithLp.toLp 2 (0, (S.hessian hX'.1 (formPair hw) x).1.snd) :=
      WithLp.ofLp_injective 2 (Prod.ext (add_zero _).symm (zero_add _).symm)
    refine (congrArg norm h5).trans_le ((norm_add_le _ _).trans ?_)
    rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]
    exact (add_le_add h3 h4).trans_eq (by ring)
  have h3 := hsup X' hX'.1 (fun x => ?_) (hgap X' hX'.1 fun x => ?_) _ _ h2 y
  · have h4 : ‖w y‖ ≤ C * ((6 + D) * η * ‖w y‖) := (WithLp.norm_toLp_snd 2 _ _ _).symm.trans_le h3
    have h5 : C * ((6 + D) * η * ‖w y‖) = ‖w y‖ / 2 := by
      rw [hη]
      field_simp
    rw [h5] at h4
    have h6 : ‖w y‖ = 0 := by linarith [norm_nonneg (w y)]
    exact sub_eq_zero.1 (funext fun x => norm_le_zero_iff.1 ((hy x).trans h6.le))
  all_goals rw [(S.isCritical_iff.1 hX').2, norm_zero]; exact hδ.le

/-- **There are finitely many classes of critical connections.** -/
theorem finite_criticalClass (hS : S.IsRegular) : Finite S.CriticalClass := by
  by_contra hcon
  have := not_finite_iff_infinite.1 hcon
  obtain ⟨δ, hδ, hiso⟩ := S.exists_isGaugeEquivalent_of_norm_le hS
  set X : ℕ → {A // S.IsCritical A} := fun n => (Infinite.natEmbedding S.CriticalClass n).out
  obtain ⟨Y, hY, hlim⟩ := S.exists_isCritical (l := hyperfilter ℕ) (fun n => (X n).2.1)
    fun ε hε => .of_forall fun n x => by
      rw [(S.isCritical_iff.1 (X n).2).2, norm_zero]
      exact hε.le
  have h1 : ∀ᶠ n in hyperfilter ℕ, Infinite.natEmbedding S.CriticalClass n = ⟦⟨Y, hY⟩⟧ :=
    (hlim δ hδ).mono fun n hn => (Quotient.out_eq _).symm.trans
      (Quotient.sound (hiso _ _ (X n).2 hY hn))
  obtain ⟨n, hn⟩ := h1.exists
  obtain ⟨m, hm, hm'⟩ := (h1.and (Nat.hyperfilter_le_atTop (eventually_gt_atTop n))).exists
  exact hm'.ne ((Infinite.natEmbedding S.CriticalClass).injective (hn.trans hm.symm))

end FurtherProofs.InstantonKnot.SliceTerm
