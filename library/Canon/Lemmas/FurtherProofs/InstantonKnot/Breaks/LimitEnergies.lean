/-
The energies of broken limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Limit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LimitSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sum

/-!
# The energies of broken limits

The energy of a solution on a four-manifold with cylindrical ends is determined by its charge and by
its limits.  Trajectories have energy, so the energy does not increase in broken limits.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.limitEnergy W x q`: the energy of a solution
  with the limits `x` and the charge `q`.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.tendsto_integral_sliceEnergy`: the energy of a
  trajectory.
* `FurtherProofs.InstantonKnot.SliceDatum.value_sub_le`: it is not negative.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.tendsto_energy`: the energy up to a time.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsBrokenLimit.limitEnergy_le`: the energy of
  broken limits.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J}

/-- The function of the slice term at connections which tend to a critical class. -/
theorem SliceDatum.tendsto_function {ι : Type*} {l : Filter ι}
    {A : ι → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {s : N.CriticalClass}
    (hA : ∀ᶠ n in l, N.bundle.IsConnection (A n))
    (h : ∀ δ > 0, ∀ᶠ n in l, N.IsNear δ (A n) s) :
    Tendsto (fun n => N.term.function (A n)) l (𝓝 (N.value s)) := by
  set K := N.term.bound * N.frame.volume.real univ
  have hK : 0 ≤ K := by positivity
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  filter_upwards [hA, h (δ / (K + 1)) (by positivity)] with n hA hn
  refine (hn.abs_function_sub_le hA).trans_lt ?_
  have h3 : (N.term.bound : ℝ) * (δ / (K + 1)) * N.frame.volume.real univ =
      δ * (K / (K + 1)) := by ring
  rw [h3]
  exact mul_lt_of_lt_one_right hδ ((div_lt_one (by positivity)).2 (lt_add_one K))

variable [ConnectedSpace N.Slice]

/-- **The energy of a trajectory** is determined by its charge and its limits. -/
theorem SliceDatum.tendsto_integral_sliceEnergy {B : ℝ × N.Slice → FormSpace}
    {s s' : N.CriticalClass} (hB : N.term.IsSolutionOn univ B)
    (h : B ∈ N.cylinder.between (fun _ => s) fun _ => s')
    (hi : Integrable (N.bundle.cylinder.chargeDensity B) N.frame.cylinder.volume) :
    Tendsto (fun t => ∫ τ in (-t)..t, N.bundle.sliceEnergy B τ) atTop
      (𝓝 (2 * Real.pi ^ 2 * N.bundle.cylinder.charge B - (N.value s' - N.value s))) := by
  have (k : Fin 1 ⊕ Fin 1) : ConnectedSpace
      (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).Slice := by
    rcases k with k | k <;> exact ‹ConnectedSpace N.Slice›
  have hnear (δ : ℝ) (hδ : δ > 0) : ∀ᶠ t in atTop,
      N.IsNear δ (timeSlice B t) s' ∧ N.IsNear δ (timeSlice B (-t)) s := by
    obtain ⟨R, hR⟩ := N.cylinder.exists_isNearAfter hB.isConnection h
      (fun k => ⟨0, fun t y _ i => by
        rcases k with k | k <;> exact hB.selfDualCurvature_add _ trivial y i⟩) hδ
    filter_upwards [eventually_ge_atTop (R + 1)] with t ht
    have h1 : N.IsNear δ (timeSlice B (t - 1 + 1)) s' := hR (.inr 0) _ (by simp; linarith)
    have h2 : N.IsNear δ (timeSlice B (-t - -1 + -1)) s := hR (.inl 0) _ (by simp; linarith)
    rw [sub_add_cancel] at h1 h2
    exact ⟨h1, h2⟩
  have hc (t : ℝ) : N.bundle.IsConnection (timeSlice B t) :=
    hB.isConnection.isConnectionPath_timeSlice.isConnection t
  have h1 := (SliceDatum.tendsto_function (.of_forall hc) fun δ hδ => (hnear δ hδ).mono
    fun _ h => h.1).sub (SliceDatum.tendsto_function (A := fun t => timeSlice B (-t))
      (.of_forall fun t => hc (-t)) fun δ hδ => (hnear δ hδ).mono fun _ h => h.2)
  have : SecondCountableTopology H := J.secondCountableTopology
  have : SecondCountableTopology N.Slice := ChartedSpace.secondCountable_of_sigmaCompact H N.Slice
  rw [MetricFrame.volume_cylinder] at hi
  have h2 := intervalIntegral_tendsto_integral hi.integral_prod_left tendsto_neg_atTop_atBot
    tendsto_id
  have h3 : 2 * Real.pi ^ 2 * N.bundle.cylinder.charge B =
      ∫ t, ∫ y, N.bundle.cylinder.chargeDensity B (t, y) ∂N.frame.volume := by
    rw [QuaternionBundle.charge, MetricFrame.volume_cylinder, integral_prod _ hi]
    exact mul_inv_cancel_left₀ (by positivity) _
  rw [h3]
  refine (h2.sub h1).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h4 := (hB.mono (subset_univ (Icc (-t) t))).intervalCharge_eq (by linarith)
  rw [QuaternionBundle.intervalCharge] at h4
  exact sub_eq_iff_eq_add.2 (mul_left_cancel₀ (by positivity) h4)

/-- **The energy of a trajectory** is not negative. -/
theorem SliceDatum.value_sub_le {B : ℝ × N.Slice → FormSpace} {s s' : N.CriticalClass}
    (hB : N.term.IsSolutionOn univ B) (h : B ∈ N.cylinder.between (fun _ => s) fun _ => s')
    (hi : Integrable (N.bundle.cylinder.chargeDensity B) N.frame.cylinder.volume) :
    N.value s' - N.value s ≤ 2 * Real.pi ^ 2 * N.bundle.cylinder.charge B := by
  refine sub_nonneg.1 (ge_of_tendsto (SliceDatum.tendsto_integral_sliceEnergy hB h hi) ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact intervalIntegral.integral_nonneg (by linarith) fun s _ => N.bundle.sliceEnergy_nonneg B s

/-- **The energy of a chain** is not negative. -/
theorem SliceDatum.IsChain.value_sub_le {ι : Type*} {l : Filter ι}
    {A : ι → ℝ × N.Slice → FormSpace} {a b : ι → ℝ} {s s' : N.CriticalClass} {q : ℝ}
    (h : N.IsChain l A b s' a s q) : N.value s' - N.value s ≤ 2 * Real.pi ^ 2 * q := by
  induction h with
  | calm => simp
  | @step a t T s u B k q _ _ hB _ _ ih =>
    have h1 := SliceDatum.value_sub_le hB.isSolutionOn hB.mem_between hB.integrable
    have h2 : 0 ≤ 2 * Real.pi ^ 2 * (k : ℝ) := by positivity
    rw [mul_add, mul_add]
    linarith

end Slice

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N ε)

namespace QuaternionBundle.Ends

/-- The energy of a solution with the limits `x` and the charge `q`. -/
def limitEnergy (_ : F.Ends N ε) (x : ∀ k, (N k).CriticalClass) (q : ℝ) : ℝ :=
  2 * Real.pi ^ 2 * q - ∑ k, ε k * (N k).value (x k)

/-- **The energy up to a time** tends to it. -/
theorem tendsto_energy [I.Boundaryless] [T2Space M] [∀ k, ConnectedSpace (N k).Slice]
    {A : M → FormSpace}
    (hA : F.IsConnection A) {x : ∀ k, (N k).CriticalClass}
    (hx : A ∈ W.withLimits x) (h : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A R)
    (hi : Integrable (F.chargeDensity A) T.volume) :
    Tendsto (W.energy A) atTop (𝓝 (W.limitEnergy x (F.charge A))) := by
  refine Tendsto.sub ?_ (tendsto_finsetSum _ fun k _ => Tendsto.const_mul _ ?_)
  · have hτ := W.isEndSystem.contMDiff.continuous
    have h1 : ⋃ R : ℝ, {p | W.time p ≤ R} = univ :=
      iUnion_eq_univ_iff.2 fun p => ⟨W.time p, le_refl (W.time p)⟩
    have h2 := tendsto_setIntegral_of_monotone (μ := T.volume) (f := F.chargeDensity A)
      (s := fun R : ℝ => {p | W.time p ≤ R}) (fun R => measurableSet_le hτ.measurable
        measurable_const) (fun R R' h p hp => hp.trans h) (h1 ▸ hi.integrableOn)
    rw [h1, setIntegral_univ] at h2
    rwa [QuaternionBundle.charge, mul_inv_cancel_left₀ (by positivity)]
  · have hε (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
    refine SliceDatum.tendsto_function ?_ fun δ hδ => ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      refine (W.toEnd k).isConnection_slice hA ?_
      exact (hε t).symm ▸ ht
    · obtain ⟨R, hR⟩ := W.exists_isNearAfter hA hx h hδ
      filter_upwards [eventually_ge_atTop R] with t ht
      exact hR k _ ((hε t).symm ▸ ht)

variable {W}

omit [Fintype κ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- The energy of the trajectories at an end is not negative. -/
theorem IsBrokenAfter.value_sub_le [∀ k, ConnectedSpace (N k).Slice] {ι : Type*} {l : Filter ι}
    {A : ι → M → FormSpace} {t : ι → ℝ} {k : κ} {s s' : (N k).CriticalClass} {q : ℝ}
    (h : W.IsBrokenAfter l A t k s s' q) :
    ε k * ((N k).value s' - (N k).value s) ≤ 2 * Real.pi ^ 2 * q := by
  obtain ⟨B, b, -, -, h⟩ := h
  rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hk | hk
  · rw [if_pos (hk ▸ one_pos)] at h
    simpa [hk] using h.value_sub_le
  · rw [if_neg (by rw [hk]; norm_num)] at h
    simpa [hk] using h.value_sub_le

/-- **The energy does not increase in broken limits.** -/
theorem IsBrokenLimit.limitEnergy_le [∀ k, ConnectedSpace (N k).Slice] {Λ Φ : Type*}
    [NormedAddCommGroup Λ] {P : Problem F.theory Λ Φ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {z : ι → Λ × (M → FormSpace)} {x u : ∀ k, (N k).CriticalClass} {z' : Λ × (M → FormSpace)}
    {m : ℕ} {q : κ → ℝ} (h : W.IsBrokenLimit P l z x z' u m q) {e : ℝ}
    (he : ∀ᶠ n in l, W.limitEnergy x (F.charge (z n).2) ≤ e) :
    W.limitEnergy u (F.charge z'.2) ≤ e := by
  refine le_trans ?_ (le_of_tendsto ((h.tendsto_charge.const_mul _).sub_const _) he)
  obtain ⟨t, -, -, ht⟩ := h.exists_isLimitBefore
  have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (ht k).value_sub_le
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  have h2 : 0 ≤ 2 * Real.pi ^ 2 * (m : ℝ) := by positivity
  rw [limitEnergy, finsum_eq_sum_of_fintype, mul_add, mul_add]
  linarith

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
