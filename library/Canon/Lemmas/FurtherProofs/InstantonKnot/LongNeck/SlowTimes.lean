/-
Times at which solutions on a long neck have small curvature.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.SliceEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SlowLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckEnergy

/-!
# Slow times on long necks

A four-manifold contains a long piece of a cylinder.  An anti-self-dual connection whose charge is
small against the length of this piece has small curvature there for some time.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.exists_gradient_le_of_sliceEnergy`: solutions on a
  cylinder with little energy.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_curvature_le_of_charge`: long necks.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [CompactSpace N] [MeasurableSpace N]
  [BorelSpace N] {T' : MetricFrame J N 3} {F' : QuaternionBundle T'}

/-- **Solutions with little energy** around a time have small gradients near it. -/
theorem SliceTerm.exists_gradient_le_of_sliceEnergy (S : SliceTerm F') {δ : ℝ} (hδ : 0 < δ) :
    ∃ e > 0, ∀ (A : ℝ × N → FormSpace) (t : ℝ), S.IsSolutionOn (Ioo (t - 1) (t + 1)) A →
      ∫ s in (t - 1)..(t + 1), F'.sliceEnergy A s ≤ e → ∀ s, |s - t| ≤ 1 / 2 → ∀ y,
        ‖S.gradient (timeSlice A s) y‖ ≤ δ := by
  obtain ⟨ε, hε, C, hC, h⟩ := S.exists_velocity_le
  set e := min ε (δ / C)
  have he : 0 < e := by positivity
  refine ⟨e ^ 2, by positivity, fun A t hA hE s hs y => ?_⟩
  obtain ⟨B, hB, hBA⟩ := hA.exists_isFlowLine
  have h1 (t : ℝ) (y : N) : ‖S.gradient (B t) y‖ = ‖S.gradient (timeSlice A t) y‖ := by
    obtain ⟨g, hg, h1⟩ := hBA t
    rw [h1, S.norm_gradient_gaugeTransform
      (hA.isConnection.isConnectionPath_timeSlice.isConnection t) hg]
  rw [← h1]
  refine (h B t e hB he.le (min_le_left _ _) (le_trans (le_of_eq ?_) hE) s hs y).trans ?_
  · rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by
      simp only [hA.sliceEnergy_eq ht, h1]
  · have h2 : e ≤ δ / C := min_le_right _ _
    rwa [le_div_iff₀' hC] at h2

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- The density of the charge of an anti-self-dual connection. -/
private theorem IsSolution.chargeDensity_eq {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}
    (hA : F.IsSolution 0 A) (x : M) :
    F.chargeDensity A x = ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 := by
  rw [chargeDensity, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : F.curvature A 0 i.succ x + F.curvature A (i + 1).succ (i + 2).succ x = 0 :=
    (add_zero _).symm.trans (hA.selfDualCurvature_add i x)
  rw [← neg_eq_of_add_eq_zero_right h, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]

variable [MeasurableSpace E] [BorelSpace E]

variable (F') in
/-- **Anti-self-dual connections on a long neck** have small curvature for some time, if their
charge is bounded. -/
theorem exists_curvature_le_of_charge (c : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ ℓ > 0,
    ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
      [BorelSpace M] [BoundarylessManifold I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
      {j : OpenPartialHomeomorph (ℝ × N) M} {A : M → FormSpace} {a b : ℝ},
      F'.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j → a + ℓ ≤ b →
      Ioo a b ×ˢ univ ⊆ j.source → F.IsSolution 0 A → Integrable (F.chargeDensity A) T.volume →
      F.charge A ≤ c → ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ∀ t ∈ Ioo a' b', ∀ y, ∀ i k : Fin 3,
        ‖F.curvature A i.succ k.succ (j (t, y))‖ ≤ δ := by
  have := J.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H' N
  obtain ⟨e, he, h⟩ := (0 : SliceTerm F').exists_gradient_le_of_sliceEnergy hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * Real.pi ^ 2 * c / e)
  rw [div_lt_iff₀ he] at hn
  refine ⟨2 * (n + 1), by positivity, fun {M} _ _ _ _ _ _ {T F j A a b} hj hab hs hA hi hc => ?_⟩
  have hO : IsOpen (Ioo a b ×ˢ (univ : Set N)) := isOpen_Ioo.prod isOpen_univ
  have hj' := hj.restrOpen hO
  have hO' : (j.restrOpen _ hO).source = Ioo a b ×ˢ univ := inter_eq_right.2 hs
  have hK : Icc (a + 1) (a + 1 + 2 * n) ⊆ Ioo a b := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨B, hB, hBA⟩ := exists_isConnection_cylinder hj' hO' hA.isConnection isClosed_Icc hK
  have hcurv {t : ℝ} (ht : t ∈ Icc (a + 1) (a + 1 + 2 * n)) (y : N) (i k : Fin 4) :
      F'.cylinder.curvature B i k (t, y) = F.curvature A i k (j (t, y)) := by
    rw [curvature_congr (hBA (t, y) ht)]
    exact curvature_comp (F' := F'.cylinder) hj (hs ⟨hK ht, mem_univ _⟩)
      (hA.isConnection.1.isDiffAt _) i k
  have hsol : (0 : SliceTerm F').IsSolutionOn (Icc (a + 1) (a + 1 + 2 * n)) B :=
    ⟨hB, fun t ht y i => by
      refine Eq.trans ?_ (hA.selfDualCurvature_add i (j (t, y)))
      simp only [selfDualCurvature, hcurv ht]
      rfl⟩
  -- the energy on the neck
  have hle : a + 1 ≤ a + 1 + 2 * n := le_add_of_nonneg_right (by positivity)
  have h0 (x : M) : 0 ≤ F.chargeDensity A x := by
    rw [hA.chargeDensity_eq]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hE : ∫ t in (a + 1)..(a + 1 + 2 * n), F'.sliceEnergy B t ≤ 2 * Real.pi ^ 2 * c := by
    have h1 := hB.continuous_sum_sq_curvature_zero.continuousOn.integrableOn_compact
      (μ := T'.cylinder.volume) ((isCompact_Icc (a := a + 1) (b := a + 1 + 2 * n)).prod
        (isCompact_univ (X := N)))
    have h2 : ∫ t in (a + 1)..(a + 1 + 2 * n), F'.sliceEnergy B t =
        ∫ p in Icc (a + 1) (a + 1 + 2 * n) ×ˢ univ, F.chargeDensity A (j p)
          ∂T'.cylinder.volume := by
      have h3 : EqOn (fun p => F.chargeDensity A (j p))
          (fun p => ∑ i : Fin 3, ‖F'.cylinder.curvature B 0 i.succ p‖ ^ 2)
          (Icc (a + 1) (a + 1 + 2 * n) ×ˢ univ) := fun p hp => by
        simp only [hA.chargeDensity_eq, hcurv hp.1]
      rw [setIntegral_congr_fun (measurableSet_Icc.prod .univ) h3]
      rw [MetricFrame.volume_cylinder] at h1 ⊢
      rw [setIntegral_prod _ h1, intervalIntegral.integral_of_le hle, integral_Icc_eq_integral_Ioc]
      simp [sliceEnergy]
    have h3 := hj.toIsIdentification.integral_comp hi.aestronglyMeasurable
    have h4 : IntegrableOn (fun p => F.chargeDensity A (j p)) j.source T'.cylinder.volume := by
      have h5 := hi.integrableOn (s := j.target)
      rw [IntegrableOn, ← hj.toIsIdentification.map_restrict] at h5
      exact (integrable_map_measure h5.aestronglyMeasurable hj.toIsIdentification.aemeasurable).1 h5
    rw [h2]
    refine (setIntegral_mono_set h4 (.of_forall fun p => h0 _) (.of_forall fun p hp => ?_)).trans ?_
    · exact hs ⟨hK hp.1, hp.2⟩
    · rw [h3]
      refine (setIntegral_le_integral hi (.of_forall h0)).trans ?_
      rwa [charge, inv_mul_le_iff₀ (by positivity)] at hc
  -- a window with little energy
  obtain ⟨m, hm, hmE⟩ : ∃ m < n, ∫ t in (a + 1 + 2 * m)..(a + 1 + 2 * (m + 1 : ℕ)),
      F'.sliceEnergy B t ≤ e := by
    by_contra! hcon
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (n := n)
      (a := fun k : ℕ => a + 1 + 2 * (k : ℝ)) (f := F'.sliceEnergy B) (μ := volume)
      fun k _ => hB.continuous_sliceEnergy.intervalIntegrable _ _
    have h2 := Finset.card_nsmul_le_sum (Finset.range n) _ e fun k hk =>
      (hcon k (Finset.mem_range.1 hk)).le
    rw [h1, Finset.card_range, nsmul_eq_mul, Nat.cast_zero, mul_zero, add_zero] at h2
    linarith
  have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  have h1 := h B (a + 2 + 2 * m) (hsol.mono fun t ht =>
    ⟨by linarith [ht.1, m.cast_nonneg (α := ℝ)], by linarith [ht.2]⟩) (le_of_eq_of_le (by
      congr 1 <;> push_cast <;> ring) hmE)
  refine ⟨a + 2 + 2 * m - 1 / 2, a + 2 + 2 * m + 1 / 2, by linarith [m.cast_nonneg (α := ℝ)],
    by linarith, by linarith, fun t ht y i k => ?_⟩
  have ht' : t ∈ Icc (a + 1) (a + 1 + 2 * n) :=
    ⟨by linarith [ht.1, m.cast_nonneg (α := ℝ)], by linarith [ht.2]⟩
  rw [← hcurv ht', curvature_cylinder_succ (hB.1.isDiffAt _)]
  refine ((0 : SliceTerm F').norm_curvature_le
    (hB.isConnectionPath_timeSlice.isConnection t) i k y).trans ?_
  have h2 : ((0 : SliceTerm F').bound : ℝ) = 0 := NNReal.coe_eq_zero.2 (add_zero 0)
  rw [h2, add_zero]
  exact h1 t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) y

end QuaternionBundle

end FurtherProofs.InstantonKnot
