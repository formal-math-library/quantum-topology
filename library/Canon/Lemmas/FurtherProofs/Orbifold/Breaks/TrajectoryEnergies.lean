/-
The energies of trajectories over orbifolds do not increase in broken limits.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Limit
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.LimitEnergies

/-!
# The energies of trajectories over orbifolds

The energy of a trajectory is determined by its charge and by its limits.  Trajectories have energy,
so the energy of solutions does not increase in broken limits.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.tendsto_integral_sliceEnergy`: the energy of a trajectory.
* `FurtherProofs.Orbifold.SliceDatum.value_sub_le`: it is not negative.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsBrokenLimit.limitEnergy_le`: the energy of
  broken limits.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.InstantonKnot (timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} [ConnectedSpace N.Slice]

/-- **The energy of a trajectory** is determined by its charge and its limits. -/
theorem SliceDatum.tendsto_integral_sliceEnergy {B : ℝ × N.Slice → FormSpace}
    {s s' : N.CriticalClass} (hB : N.term.IsSolutionOn univ B)
    (h : B ∈ N.cylinder.between (fun _ => s) fun _ => s')
    (hi : Integrable (N.bundle.cylinder.chargeDensity B) N.frame.cylinder.volume) :
    Tendsto (fun t => ∫ τ in (-t)..t, N.bundle.sliceEnergy B τ) atTop
      (𝓝 (Real.pi ^ 2 * N.bundle.cylinder.charge B - (N.value s' - N.value s))) := by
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
  have : SecondCountableTopology N.Slice :=
    OrbifoldSpace.secondCountableTopology_quotient J N.Slice
  rw [MetricFrame.volume_cylinder] at hi
  have h2 := intervalIntegral_tendsto_integral hi.integral_prod_left tendsto_neg_atTop_atBot
    tendsto_id
  have h3 : Real.pi ^ 2 * N.bundle.cylinder.charge B =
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
    N.value s' - N.value s ≤ Real.pi ^ 2 * N.bundle.cylinder.charge B := by
  refine sub_nonneg.1 (ge_of_tendsto (SliceDatum.tendsto_integral_sliceEnergy hB h hi) ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact intervalIntegral.integral_nonneg (by linarith) fun s _ => N.bundle.sliceEnergy_nonneg B s

/-- **The energy of a chain** is not negative. -/
theorem SliceDatum.IsChain.value_sub_le {ι : Type*} {l : Filter ι}
    {A : ι → ℝ × N.Slice → FormSpace} {a b : ι → ℝ} {s s' : N.CriticalClass} {q : ℝ}
    (h : N.IsChain l A b s' a s q) : N.value s' - N.value s ≤ Real.pi ^ 2 * q := by
  induction h with
  | calm => simp
  | @step a t T s u B k q _ _ hB _ _ ih =>
    have h1 := SliceDatum.value_sub_le hB.isSolutionOn hB.mem_between hB.integrable
    have h2 : 0 ≤ Real.pi ^ 2 * (k : ℝ) := by positivity
    rw [mul_add, mul_add]
    linarith

end Slice

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε}

namespace QuaternionBundle.Ends

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [Fintype κ] in
/-- The energy of the trajectories at an end is not negative. -/
theorem IsBrokenAfter.value_sub_le [∀ k, ConnectedSpace (N k).Slice] {ι : Type*} {l : Filter ι}
    {A : ι → M → FormSpace} {t : ι → ℝ} {k : κ} {s s' : (N k).CriticalClass} {q : ℝ}
    (h : W.IsBrokenAfter l A t k s s' q) :
    ε k * ((N k).value s' - (N k).value s) ≤ Real.pi ^ 2 * q := by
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
  have h2 : 0 ≤ Real.pi ^ 2 * (m : ℝ) := by positivity
  rw [limitEnergy, finsum_eq_sum_of_fintype, mul_add, mul_add]
  linarith

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
