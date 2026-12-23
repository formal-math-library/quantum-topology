/-
Times at which solutions on a cylinder have little energy.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Loud
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.OppositeViews
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Quiet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.FamilyLimit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.CylindricalAfter
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FieldOperator

/-!
# Calm times

Solutions on longer and longer parts of cylinders with bounded energy have times near which their
energy tends to zero.  Near these times they tend to critical classes.

## Main results

* `FurtherProofs.InstantonKnot.exists_quiet_time`: times near which finitely many functions have
  small integrals.
* `FurtherProofs.InstantonKnot.SliceDatum.IsMorse.exists_isCalmAt`: the classes.
* `FurtherProofs.InstantonKnot.SliceDatum.AgreeOnNeck.isCalmAt`: both views of a neck.
* `FurtherProofs.InstantonKnot.Family.IsCylindricalAfter.isSolutionOn`: solutions on an end.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

/-- **Quiet times** of functions with bounded integrals. -/
theorem exists_quiet_time {ι η : Type*} [Finite η] (l : Ultrafilter ι) {f : η → ι → ℝ → ℝ}
    (hf : ∀ k i, Continuous (f k i)) (h0 : ∀ k i t, 0 ≤ f k i t) {ρ : ι → ℝ}
    (hρ : Tendsto ρ l atTop) {C : ℝ}
    (hC : ∀ᶠ i in l, ∀ k b, 1 ≤ b → b ≤ ρ i → ∫ t in 1..b, f k i t ≤ C) :
    ∃ τ : ι → ℝ, Tendsto τ l atTop ∧ (∀ b, ∀ᶠ i in l, τ i + b ≤ ρ i) ∧
      ∀ k b, 0 ≤ b → Tendsto (fun i => ∫ t in (τ i - b)..(τ i + b), f k i t) l (𝓝 0) := by
  cases nonempty_fintype η
  have hi k i a b : IntervalIntegrable (f k i) volume a b := (hf k i).intervalIntegrable _ _
  have hm k i {a b : ℝ} (hab : a ≤ b) :
      ∫ t in 1..max 1 a, f k i t ≤ ∫ t in 1..max 1 b, f k i t :=
    intervalIntegral.integral_mono_interval le_rfl (le_max_left _ _) (max_le_max le_rfl hab)
      (ae_of_all _ (h0 k i)) (hi k i _ _)
  obtain ⟨τ, h1, h2, h3⟩ := exists_window l (G := fun i R => ∑ k, ∫ t in 1..max 1 R, f k i t)
    (fun i a b hab => Finset.sum_le_sum fun k _ => hm k i hab) (C := Fintype.card η * C)
    (fun R => by
      filter_upwards [hC, hρ.eventually_ge_atTop (max 1 R)] with i h1 h2
      rw [abs_of_nonneg (Finset.sum_nonneg fun k _ => intervalIntegral.integral_nonneg
        (le_max_left _ _) fun t _ => h0 k i t)]
      exact (Finset.sum_le_card_nsmul _ _ C fun k _ => h1 k _ (le_max_left _ _) h2).trans_eq
        (nsmul_eq_mul _ _)) hρ
  refine ⟨τ, h1, h2, fun k b hb => tendsto_order.2 ⟨fun e he => .of_forall fun i =>
    he.trans_le (intervalIntegral.integral_nonneg (by linarith) fun t _ => h0 k i t),
      fun e he => ?_⟩⟩
  obtain ⟨R, hR⟩ := h3 (e / 2) (half_pos he)
  filter_upwards [hR b, h1.eventually_ge_atTop (max 1 R + b)] with i h4 h5
  have h6 : max 1 (τ i + b) = τ i + b := max_eq_right (by linarith [le_max_left 1 R])
  have h7 : R ≤ τ i + b := by linarith [le_max_right 1 R]
  have h8 := Finset.single_le_sum (fun k _ => sub_nonneg.2 (hm k i h7)) (Finset.mem_univ k)
  rw [Finset.sum_sub_distrib] at h8
  have h9 := intervalIntegral.integral_interval_sub_left (hi k i 1 (max 1 (τ i + b)))
    (hi k i 1 (max 1 R))
  have h10 := intervalIntegral.integral_mono_interval (c := max 1 R) (by linarith)
    (by linarith : τ i - b ≤ τ i + b) le_rfl (ae_of_all _ (h0 k i)) (hi k i _ _)
  rw [h6] at h4 h8 h9
  linarith

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

/-- **Solutions on a part of an end** solve the equation of the slices there. -/
theorem Family.IsCylindricalAfter.isSolutionOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {A : M → FormSpace}
    {P : Family F Unit} {W : F.Ends N ε} {R : ℝ}
    (hP : P.IsCylindricalAfter W R) (hR : 1 ≤ R) (hA : F.IsConnection A) {k : κ}
    {D : ℝ × (N k).Slice → FormSpace} (hD : (N k).bundle.cylinder.IsConnection D)
    (hDA : ∀ t : ℝ, 1 ≤ ε k * t → timeSlice D t = (W.toEnd k).slice A t ∧ ∀ y j,
      (N k).bundle.cylinder.selfDualCurvature D j (t, y) =
        F.selfDualCurvature A j ((W.endAt k).map (t, y))) {s : Set ℝ}
    (hs : ∀ t ∈ s, R < ε k * t) (h0 : ∀ t ∈ s, ∀ y,
      (P.problem fun _ _ => ()).equation ((), A) ((W.endAt k).map (t, y)) = 0) :
    (N k).term.IsSolutionOn s D := by
  refine ⟨hD, fun t ht y i => ?_⟩
  have h1 : 1 ≤ ε k * t := hR.trans (hs t ht).le
  have h2 : F.theory.equation (P.metric ()) A ((W.endAt k).map (t, y)) +
      P.term () A ((W.endAt k).map (t, y)) = 0 := h0 t ht y
  rw [F.equation_congr (G' := 1) (hA.1.isSmoothAt _) (hP.metric_eq_one
      ((hs t ht).trans_eq (W.time_map k (p := (t, y)) (one_pos.trans_le h1)).symm)),
    equation_of_eq_one (fun _ => rfl) (hA.1.isSmoothAt _),
    hP.term_map hA (zero_le_one.trans hR) (hs t ht)] at h2
  rw [(hDA t h1).1, (hDA t h1).2]
  exact congrArg (fun v : FormSpace => v i.succ) h2

variable [J.Boundaryless]

/-- **Solutions with less and less energy near given times** tend to a critical class there. -/
theorem SliceDatum.IsMorse.exists_isCalmAt {N : SliceDatum J} (hN : N.IsMorse) {ι : Type*}
    {l : Ultrafilter ι} {A : ι → ℝ × N.Slice → FormSpace} {a : ι → ℝ}
    (hA : ∀ᶠ n in l, N.term.IsSolutionOn (Ioo (a n - 1) (a n + 1)) (A n))
    (hE : ∀ r, 0 ≤ r → Tendsto (fun n =>
      ∫ t in (a n - r)..(a n + r), N.bundle.sliceEnergy (A n) t) l (𝓝 0)) :
    ∃ s, N.IsCalmAt l A a s := by
  have := hN.connectedSpace
  have := hN.finite
  obtain ⟨δ₀, hδ₀, hu⟩ := exists_forall_isNear_eq hN.isRegular
  have h1 {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in l, ∃ s, N.IsNear δ (timeSlice (A n) (a n)) s := by
    obtain ⟨e, he, h⟩ := exists_isNear_of_energy_le hN.isRegular hδ
    filter_upwards [hA, (hE 1 zero_le_one).eventually_le_const he] with n h1 h2
    obtain ⟨s, hs⟩ := h (A n) (a n - 1) (a n + 1) h1 (by
      rwa [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)])
      (by linarith)
    exact ⟨s, hs _ ⟨by linarith, by linarith⟩⟩
  obtain ⟨s, hs⟩ := Ultrafilter.eventually_exists_iff.1 (h1 hδ₀)
  refine ⟨s, fun {r} => hE r, fun {δ} hδ => ?_⟩
  filter_upwards [hs, h1 (lt_min hδ hδ₀)] with n h2 ⟨s', h3⟩
  exact hu _ _ _ (h3.mono (min_le_right _ _)) h2 ▸ h3.mono (min_le_left _ _)

/-- **Calm times of a neck**, seen from the other end. -/
theorem SliceDatum.AgreeOnNeck.isCalmAt {N : SliceDatum J} {ι : Type*} {l : Filter ι}
    {c t : ι → ℝ} {D C : ι → ℝ × N.Slice → FormSpace} {u : N.CriticalClass}
    (h : ∀ i, N.AgreeOnNeck (c i) (D i) (C i)) (ht : Tendsto t l atTop)
    (htc : ∀ b, ∀ᶠ i in l, t i + b ≤ c i) (hD : N.IsCalmAt l D t u) :
    N.IsCalmAt l C (fun i => -1 * (c i - t i)) u where
  tendsto_energy {b} hb := by
    refine (hD.tendsto_energy hb).congr' ?_
    filter_upwards [ht.eventually_ge_atTop (b + 4), htc (b + 4)] with i h1 h2
    rw [(h i).integral_sliceEnergy (by linarith) (by linarith) (by linarith)]
    congr 1 <;> ring
  isNear {δ} hδ := by
    filter_upwards [hD.isNear hδ, ht.eventually_ge_atTop 4, htc 4] with i h1 h2 h3
    have h5 : timeSlice (D i) (t i) = timeSlice (C i) (-1 * (c i - t i)) := funext fun y => by
      have h5 := ((h i).eventuallyEq (t i, y) ⟨by linarith, by linarith⟩).eq_of_nhds
      have h6 : translate N.Slice (-c i) (t i, y) = (-1 * (c i - t i), y) :=
        Prod.ext (show t i + -c i = -1 * (c i - t i) by ring) rfl
      rw [timeSlice, h5, Function.comp_apply, h6, timeSlice]
    exact h5 ▸ h1

end FurtherProofs.InstantonKnot
