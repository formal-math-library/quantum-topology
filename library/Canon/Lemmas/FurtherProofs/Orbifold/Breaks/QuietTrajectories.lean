/-
Solutions on a cylinder which converge to a trajectory have little energy far out.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Dimensions
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.EnergyNearTimes
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.LimitEnergies
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.QuietBefore
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.TrajectoryLimits

/-!
# Solutions which converge to a trajectory are quiet

On a cylinder let solutions converge to a trajectory in longer and longer windows without bubbles.
Then their energy in the windows tends to that of the trajectory, and if they are calm at the ends
of the windows, then they have little energy away from the middle.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.IsTrajectoryLimit.tendsto_energy`: the energy in the windows.
* `FurtherProofs.Orbifold.SliceDatum.IsTrajectoryLimit.exists_integral_le`: the energy away from
  the middle.
-/

open scoped Topology NNReal
open Set Filter MeasureTheory
open FurtherProofs.InstantonKnot (timeSlice translate)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

open QuaternionBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {ι : Type*} {l : Filter ι} {A : ι → ℝ × N.Slice → FormSpace}

theorem IsChain.isCalmAt_left {a b : ι → ℝ} {s s' : N.CriticalClass} {q : ℝ}
    (h : N.IsChain l A b s' a s q) : N.IsCalmAt l A a s := by
  cases h with
  | calm h => exact h.left
  | step h => exact h.left

theorem IsChain.isCalmAt_right {a b : ι → ℝ} {s s' : N.CriticalClass} {q : ℝ}
    (h : N.IsChain l A b s' a s q) : N.IsCalmAt l A b s' := by
  induction h with
  | calm h => exact h.right
  | step _ _ _ _ _ h => exact h

theorem IsChain.isConnection {a b : ι → ℝ} {s s' : N.CriticalClass} {q : ℝ}
    (h : N.IsChain l A b s' a s q) (n : ι) : N.bundle.cylinder.IsConnection (A n) := by
  cases h with
  | calm h => exact h.isConnection n
  | step h => exact h.isConnection n

variable {T : ι → ℝ} {s s' : N.CriticalClass} {B : ℝ × N.Slice → FormSpace}

/-- **The energy of solutions which converge to a trajectory** tends to that of the trajectory. -/
theorem IsTrajectoryLimit.tendsto_energy (h : N.IsTrajectoryLimit l A T s s' B 0)
    (hT : Tendsto T l atTop) (hA : ∀ᶠ n in l, N.term.IsSolutionOn (Icc (-T n) (T n)) (A n)) :
    Tendsto (fun n => ∫ t in (-T n)..(T n), N.bundle.sliceEnergy (A n) t) l
      (𝓝 (Real.pi ^ 2 * N.bundle.cylinder.charge B - (N.value s' - N.value s))) := by
  have h1 (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in l, N.IsNear δ (timeSlice (A n) (-T n)) s ∧
      N.IsNear δ (timeSlice (A n) (T n)) s' := by
    obtain ⟨R, hR⟩ := h.exists_isNear hδ
    filter_upwards [hR, hT.eventually_ge_atTop R] with n hn hRT
    exact ⟨hn.1 _ ⟨le_rfl, by linarith⟩, hn.2 _ ⟨hRT, le_rfl⟩⟩
  have hc (c : ι → ℝ) : ∀ᶠ n in l, N.bundle.IsConnection (timeSlice (A n) (c n)) :=
    hA.mono fun n hn => hn.isConnection.isConnectionPath_timeSlice.isConnection _
  have h2 := h.tendsto_charge.const_mul (Real.pi ^ 2)
  rw [Nat.cast_zero, zero_div, add_zero] at h2
  refine (h2.sub ((SliceDatum.tendsto_function (hc T) fun δ hδ => (h1 δ hδ).mono fun _ h => h.2).sub
    (SliceDatum.tendsto_function (hc fun n => -T n) fun δ hδ => (h1 δ hδ).mono
      fun _ h => h.1))).congr' ?_
  filter_upwards [hA, hT.eventually_ge_atTop 0] with n hn hT
  rw [hn.intervalCharge_eq (by linarith), mul_inv_cancel_left₀ (by positivity),
    add_sub_cancel_right]

/-- The energy of the slices of a translated connection. -/
private theorem integral_sliceEnergy_comp_translate {A : ℝ × N.Slice → FormSpace}
    (hA : N.bundle.cylinder.IsConnection A) (a b c : ℝ) :
    ∫ t in a..b, N.bundle.sliceEnergy (A ∘ translate N.Slice c) t =
      ∫ t in (a + c)..(b + c), N.bundle.sliceEnergy A t := by
  simp only [hA.sliceEnergy_comp_translate]
  exact intervalIntegral.integral_comp_add_right _ _

/-- The energy on the ends of the cylinder. -/
private theorem lintegral_end_eq {A : ℝ × N.Slice → FormSpace}
    (hA : N.bundle.cylinder.IsConnection A) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫⁻ p in {p | a < N.cylinder.time p ∧ N.cylinder.time p ≤ b} ∩
      (N.cylinder.endAt (.inl 0)).map.target, N.bundle.cylinder.endDensity N.cylinder.time A p
        ∂N.frame.cylinder.volume =
          ENNReal.ofReal (∫ t in (-(b + 1))..(-(a + 1)), N.bundle.sliceEnergy A t)) ∧
    ∫⁻ p in {p | a < N.cylinder.time p ∧ N.cylinder.time p ≤ b} ∩
      (N.cylinder.endAt (.inr 0)).map.target, N.bundle.cylinder.endDensity N.cylinder.time A p
        ∂N.frame.cylinder.volume =
          ENNReal.ofReal (∫ t in (a + 1)..(b + 1), N.bundle.sliceEnergy A t) := by
  constructor
  · refine (N.cylinder.ofReal_abs_integral_sliceEnergy (k := .inl 0) hA (hA.comp_translate (-1)) ha
      hab fun p _ => .rfl).symm.trans (congrArg ENNReal.ofReal ?_)
    refine (congrArg abs (integral_sliceEnergy_comp_translate hA (-1 * a) (-1 * b) (-1))).trans ?_
    rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonneg (intervalIntegral.integral_nonneg
      (by linarith) fun _ _ => sliceEnergy_nonneg _ _)]
    ring_nf
  · refine (N.cylinder.ofReal_abs_integral_sliceEnergy (k := .inr 0) hA (hA.comp_translate 1) ha
      hab fun p _ => .rfl).symm.trans (congrArg ENNReal.ofReal ?_)
    refine (congrArg abs (integral_sliceEnergy_comp_translate hA (1 * a) (1 * b) 1)).trans ?_
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg
      (by linarith) fun _ _ => sliceEnergy_nonneg _ _), one_mul, one_mul]

/-- **Solutions which converge to a trajectory are quiet**: they have little energy far out, up to
the ends of the windows in which they converge. -/
theorem IsTrajectoryLimit.exists_integral_le [ConnectedSpace N.Slice] (hN : N.term.IsRegular)
    (h : N.IsTrajectoryLimit l A T s s' B 0) (hT : Tendsto T l atTop)
    (hA : ∀ n, N.bundle.cylinder.IsConnection (A n))
    (hs : ∀ᶠ n in l, N.term.IsSolutionOn (Icc (-T n) (T n)) (A n))
    (h₁ : N.IsCalmAt l A (fun n => -T n) s) (h₂ : N.IsCalmAt l A T s') {e : ℝ} (he : 0 < e) :
    ∃ R, ∀ᶠ n in l, ∫ t in (-T n)..(-R), N.bundle.sliceEnergy (A n) t ≤ e ∧
      ∫ t in R..(T n), N.bundle.sliceEnergy (A n) t ≤ e := by
  have hN' (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.IsRegular := by
    rcases k with k | k <;> exact hN
  have (k : Fin 1 ⊕ Fin 1) :
      ConnectedSpace (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).Slice := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
  have ht : Tendsto (fun n => T n - 1) l atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1) hT
  have h0 : ∀ᶠ n in l, ∀ k r y,
      0 < Sum.elim (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => 1) k * r →
      Sum.elim (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => 1) k * r < T n - 1 → ∀ i : Fin 3,
      N.bundle.cylinder.selfDualCurvature (A n) i ((N.cylinder.endAt k).map (r, y)) +
        (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).term.toFun
          ((N.cylinder.toEnd k).slice (A n) r) y i = 0 := by
    refine hs.mono fun n hn k r y h1 h2 i => ?_
    rcases k with k | k
    · have h1 : 0 < -1 * r := h1
      have h2 : -1 * r < T n - 1 := h2
      exact hn.selfDualCurvature_add (r + -1) ⟨by linarith, by linarith⟩ y i
    · have h1 : 0 < 1 * r := h1
      have h2 : 1 * r < T n - 1 := h2
      exact hn.selfDualCurvature_add (r + 1) ⟨by linarith, by linarith⟩ y i
  have hE : ∃ C : ℝ≥0, ∀ᶠ n in l, ∫⁻ p in {p | 0 < N.cylinder.time p ∧ N.cylinder.time p ≤ T n - 1},
      N.bundle.cylinder.endDensity N.cylinder.time (A n) p ∂N.frame.cylinder.volume ≤ C := by
    set e' := Real.pi ^ 2 * N.bundle.cylinder.charge B - (N.value s' - N.value s)
    refine ⟨2 * (e' + 1).toNNReal, ?_⟩
    filter_upwards [(h.tendsto_energy hT hs).eventually_le_const (lt_add_one e'),
      hT.eventually_ge_atTop 1] with n h1 hn
    obtain ⟨h2, h3⟩ := lintegral_end_eq (hA n) le_rfl (b := T n - 1) (by linarith)
    have h4 {a b : ℝ} (ha : -T n ≤ a) (hab : a ≤ b) (hb : b ≤ T n) :
        ENNReal.ofReal (∫ t in a..b, N.bundle.sliceEnergy (A n) t) ≤ (e' + 1).toNNReal :=
      ENNReal.ofReal_le_ofReal ((intervalIntegral.integral_mono_interval ha hab hb
        (.of_forall fun _ => sliceEnergy_nonneg _ _)
        ((hA n).continuous_sliceEnergy.intervalIntegrable _ _)).trans h1)
    refine (lintegral_mono_set (fun p hp => ?_)).trans ((lintegral_union_le _ _ _).trans
      ((add_le_add (h2.trans_le (h4 (by linarith) (by linarith) (by linarith)))
        (h3.trans_le (h4 (by linarith) (by linarith) (by linarith)))).trans_eq ?_))
    · obtain ⟨k, p, hp', rfl⟩ := N.cylinder.isEndSystem.exists_map_eq hp.1
      rcases k with k | k <;> rw [Subsingleton.elim k 0] at hp hp' ⊢
      · exact .inl ⟨hp, (N.cylinder.endAt _).map.map_source hp'⟩
      · exact .inr ⟨hp, (N.cylinder.endAt _).map.map_source hp'⟩
    · push_cast
      ring
  have hq : Tendsto (fun n => ∫⁻ p in {p | |N.cylinder.time p - (T n - 1)| ≤ 2},
      N.bundle.cylinder.endDensity N.cylinder.time (A n) p ∂N.frame.cylinder.volume) l (𝓝 0) := by
    refine N.cylinder.tendsto_lintegral_near hA ht
      (D := fun
        | .inl _, n => A n ∘ translate N.Slice (-1)
        | .inr _, n => A n ∘ translate N.Slice 1)
      (fun k n => ?_) (fun k n p hp => ?_) (fun k r hr => ?_) 2
    · rcases k with k | k
      · exact (hA n).comp_translate _
      · exact (hA n).comp_translate _
    · rcases k with k | k <;> exact .rfl
    · rcases k with k | k
      · refine (h₁.tendsto_energy hr).congr fun n => ?_
        refine Eq.trans ?_ (integral_sliceEnergy_comp_translate (hA n) (-1 * (T n - 1) - r)
          (-1 * (T n - 1) + r) (-1)).symm
        ring_nf
      · refine (h₂.tendsto_energy hr).congr fun n => ?_
        refine Eq.trans ?_ (integral_sliceEnergy_comp_translate (hA n) (1 * (T n - 1) - r)
          (1 * (T n - 1) + r) 1).symm
        ring_nf
  obtain ⟨R, hR⟩ := N.cylinder.exists_lintegral_le_of_isClose hN' ht h.isSolutionOn.isConnection
    ((between_eq s s').subset h.mem_between) (fun k => ⟨0, fun t y _ i => by
      rcases k with k | k <;> exact h.isSolutionOn.selfDualCurvature_add _ trivial y i⟩) h0 hE hq
    (fun δ hδ => by
      filter_upwards [h.exists_isClose rfl hδ, hT.eventually_ge_atTop 1] with n ⟨A', h1, h2, h3⟩ hn
      exact ⟨A', h1, fun p hp =>
        h2 p (((N.time_le_iff (by linarith) p).1 hp).trans (by linarith)), h3⟩) he
  refine ⟨max R 0 + 1, ?_⟩
  filter_upwards [hR, hT.eventually_ge_atTop (max R 0 + 1)] with n h1 hn
  obtain ⟨h2, h3⟩ := lintegral_end_eq (hA n) (le_max_right R 0) (b := T n - 1) (by linarith)
  have h4 (k) := (lintegral_mono_set (μ := N.frame.cylinder.volume)
    (f := N.bundle.cylinder.endDensity N.cylinder.time (A n))
    (fun p (hp : p ∈ {p | max R 0 < N.cylinder.time p ∧ N.cylinder.time p ≤ T n - 1} ∩
      (N.cylinder.endAt k).map.target) =>
        (⟨(le_max_left _ _).trans_lt hp.1.1, hp.1.2⟩ :
          R < N.cylinder.time p ∧ N.cylinder.time p ≤ T n - 1))).trans h1
  rw [sub_add_cancel] at h2 h3
  exact ⟨(ENNReal.ofReal_le_ofReal_iff he.le).1 (h2.symm.trans_le (h4 _)),
    (ENNReal.ofReal_le_ofReal_iff he.le).1 (h3.symm.trans_le (h4 _))⟩

end FurtherProofs.Orbifold.SliceDatum
