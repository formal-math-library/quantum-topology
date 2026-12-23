/-
Times at which solutions on a cylinder have little energy.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.HalfLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.OppositeViews
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylindricalAfter
import Canon.Lemmas.FurtherProofs.Orbifold.Count.RegularFamily

/-!
# Calm times

Near times at which their energy tends to zero, solutions on cylinders tend to critical classes.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.IsMorse.exists_isCalmAt`: the classes.
* `FurtherProofs.Orbifold.SliceDatum.AgreeOnNeck.isCalmAt`: both views of a neck.
* `FurtherProofs.Orbifold.Family.IsCylindricalAfter.isSolutionOn`: solutions on an end.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsLimitBefore.isCalmAt`: the ends at quiet times.
-/

open scoped Topology
open Set MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle
open FurtherProofs.InstantonKnot (timeSlice translate)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

/-- **Solutions on a part of an end** solve the equation of the slices there. -/
theorem Family.IsCylindricalAfter.isSolutionOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
    [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
    {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
    {A : M → FormSpace} {P : Family F Unit} {W : F.Ends N ε} {R : ℝ}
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {ι : Type*} {l : Filter ι} {Λ Φ : Type*} [NormedAddCommGroup Λ]

/-- **Up to quiet times the ends are calm.** -/
theorem QuaternionBundle.Ends.IsLimitBefore.isCalmAt {W : F.Ends N ε}
    {P : Problem F.theory Λ Φ} {z : ι → Λ × (M → FormSpace)} {t : ι → ℝ} {z' : Λ × (M → FormSpace)}
    {u : ∀ k, (N k).CriticalClass} {m : ℕ} (h : W.IsLimitBefore P l z t z' u m)
    (ht : Tendsto t l atTop) (hq : ∀ δ > 0, ∃ R, ∀ r, ∀ᶠ n in l,
      ∫⁻ x in {x | R < W.time x ∧ W.time x < t n + r}, F.endDensity W.time (z n).2 x ∂T.volume ≤
        ENNReal.ofReal δ) (hz : ∀ i, F.IsConnection (z i).2) {k : κ}
    {D : ι → ℝ × (N k).Slice → FormSpace} (hD : ∀ i, (N k).bundle.cylinder.IsConnection (D i))
    (hDz : ∀ i (p : ℝ × (N k).Slice), 1 ≤ ε k * p.1 → D i =ᶠ[𝓝 p] (z i).2 ∘ (W.endAt k).map) :
    (N k).IsCalmAt l D (fun i => ε k * t i) (u k) := by
  refine W.isCalmAt hz hD hDz ht (W.tendsto_lintegral_of_quiet ht hq) fun δ hδ => ?_
  obtain ⟨S, hS⟩ := h.exists_isNear hδ
  filter_upwards [hS, ht.eventually_ge_atTop S] with i h1 h2
  have h3 : ε k * (ε k * t i) = t i := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  exact h1 k _ (h2.trans_eq h3.symm) h3.le

end FurtherProofs.Orbifold
