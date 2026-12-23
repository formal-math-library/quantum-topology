/-
The energy of solutions on cylindrical ends whose equation changes with the time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ChargeBefore
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.TailEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Good.EndsSeries

/-!
# Ends on which the equation changes

On the ends of a four-orbifold the perturbation changes with the time, from the terms of the slices
to other terms `S k`.  If the functions of the new terms are not larger, at incoming ends not
smaller, then the energy of a solution does not decrease.  So if the whole energy is not larger than
that before the change, the solution does not depend on the time on the ends, up to a gauge
transformation.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.integral_sliceEnergy_add_le`: the energy on a cylinder.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.energy_add_sum_le`: the energy on the ends.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isCritical_slice`: **without energy on the ends**
  the slices are critical.
-/

open scoped Topology
open Set MeasureTheory
open FurtherProofs.InstantonKnot (timeSlice pathForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A : ℝ × N → FormSpace} {a b : ℝ}

/-- **The energy on a piece of the cylinder** if the weight `φ` of the term `V` depends on the time
and its function does not increase the energy. -/
theorem SliceTerm.integral_sliceEnergy_add_le (S V : SliceTerm F) {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hA : F.cylinder.IsConnection A) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∀ y i, F.cylinder.selfDualCurvature A i (t, y) +
      (S + φ t • V).toFun (timeSlice A t) y i = 0)
    (hV : ∀ t ∈ Icc a b, deriv φ t * V.function (timeSlice A t) ≤ 0) :
    (∫ t in a..b, F.sliceEnergy A t) + ((S + φ b • V).function (timeSlice A b) -
      (S + φ a • V).function (timeSlice A a)) ≤
        ∫ t in a..b, ∫ y, F.cylinder.chargeDensity A (t, y) ∂T.volume := by
  have hq := QuaternionBundle.continuous_chargeDensity hA
  have hc : Continuous fun t => ∫ y, F.cylinder.chargeDensity A (t, y) ∂T.volume := by
    simpa using continuous_parametric_integral_of_continuous (μ := T.volume)
      (f := fun t y => F.cylinder.chargeDensity A (t, y)) hq isCompact_univ
  have he := hA.continuous_sliceEnergy
  have h1 (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun s => (S + φ s • V).function (timeSlice A s))
      ((∫ y, F.cylinder.chargeDensity A (t, y) ∂T.volume) - F.sliceEnergy A t +
        deriv φ t * V.function (timeSlice A t)) t := by
    have h1 := S.hasDerivAt_function_timeSlice hA t
    have h2 := V.hasDerivAt_function_timeSlice hA t
    have h3 := (h1.add (h2.const_mul (φ t))).unique
      ((S + φ t • V).hasDerivAt_function_timeSlice hA t)
    refine (h1.add ((hφ t).hasDerivAt.mul h2)).congr_deriv ?_
    rw [add_left_comm, h3, add_comm]
    refine congrArg (· + _) ?_
    have hi {f : ℝ × N → ℝ} (hf : Continuous f) : Integrable (fun y => f (t, y)) T.volume :=
      (hf.comp (Continuous.prodMk_right t)).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [QuaternionBundle.sliceEnergy, ← integral_sub (hi hq)
      (hi hA.continuous_sum_sq_curvature_zero)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    beta_reduce
    rw [QuaternionBundle.chargeDensity, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_neg_right, ← real_inner_self_eq_norm_sq, ← inner_sub_right, real_inner_comm]
    congr 1
    have h4 : F.cylinder.curvature A 0 i.succ (t, y) +
        F.cylinder.curvature A (i + 1).succ (i + 2).succ (t, y) + _ = 0 := h t ht y i
    rw [← sub_eq_zero, ← h4]
    abel
  have h2 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
    (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h1 t (Ioo_subset_Icc_self ht)).hasDerivWithinAt)
    (hc.sub he).integrableOn_Icc fun t ht =>
      add_le_of_nonpos_right (hV t (Ioo_subset_Icc_self ht))
  have h3 := intervalIntegral.integral_sub (μ := volume) (hc.intervalIntegrable a b)
    (he.intervalIntegrable a b)
  exact le_sub_iff_add_le'.1 (h2.trans_eq h3)

/-- **The energy on a piece of an end**, the times of which have the sign `ε`. -/
theorem SliceTerm.abs_integral_sliceEnergy_add_le (S V : SliceTerm F) {ε : ℝ} (hε : ε * ε = 1)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (hφ' : Monotone φ)
    (hV : ∀ B, F.IsConnection B → ε * V.function B ≤ 0) (hA : F.cylinder.IsConnection A)
    (hab : a ≤ b) (h : ∀ t, ε * t ∈ Icc a b → ∀ y i, F.cylinder.selfDualCurvature A i (t, y) +
      (S + φ (ε * t) • V).toFun (timeSlice A t) y i = 0) :
    |∫ t in ε * a..ε * b, F.sliceEnergy A t| + ε * ((S + φ b • V).function (timeSlice A (ε * b)) -
      (S + φ a • V).function (timeSlice A (ε * a))) ≤
        ε * ∫ t in ε * a..ε * b, ∫ y, F.cylinder.chargeDensity A (t, y) ∂T.volume := by
  have key {c d : ℝ} (hcd : c ≤ d) (h0 : ∀ t ∈ Icc c d, ε * t ∈ Icc a b) :=
    S.integral_sliceEnergy_add_le V (φ := fun t => φ (ε * t))
      (hφ.comp (differentiable_id.const_mul ε)) hA hcd (fun t ht => h t (h0 t ht)) fun t _ => by
        have h1 := mul_nonpos_of_nonneg_of_nonpos (hφ'.deriv_nonneg (x := ε * t))
          (hV _ (hA.isConnectionPath_timeSlice.isConnection t))
        rwa [deriv_comp_mul_left, smul_eq_mul, mul_assoc, mul_left_comm]
  have h0 {c d : ℝ} (hcd : c ≤ d) := abs_of_nonneg (intervalIntegral.integral_nonneg (μ := volume)
    hcd fun t _ => F.sliceEnergy_nonneg A t)
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · simpa [h0 hab] using key hab fun t ht => by rwa [one_mul]
  · have h1 := key (neg_le_neg hab) fun t ht => by simpa using ⟨le_neg.1 ht.2, neg_le.1 ht.1⟩
    simp only [neg_one_mul, neg_neg] at h1 ⊢
    rw [intervalIntegral.integral_symm, abs_neg, h0 (neg_le_neg hab),
      intervalIntegral.integral_symm (-b), neg_neg]
    linarith

/-- Without energy in a slice the curvature in the direction of the time is zero there. -/
theorem QuaternionBundle.IsConnection.curvature_eq_zero_of_sliceEnergy
    (hA : F.cylinder.IsConnection A) {t : ℝ} (h : F.sliceEnergy A t = 0) (y : N) (i : Fin 3) :
    F.cylinder.curvature A 0 i.succ (t, y) = 0 := by
  have hc : Continuous fun y => ∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ (t, y)‖ ^ 2 :=
    hA.continuous_sum_sq_curvature_zero.comp (Continuous.prodMk_right t)
  have h1 := congrFun ((hc.ae_eq_iff_eq T.volume continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun y => Finset.sum_nonneg fun i _ => sq_nonneg _)
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).1 h)) y
  exact norm_eq_zero.1 (sq_eq_zero_iff.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h1 i (Finset.mem_univ i)))

/-- **Without energy all slices are critical** if one of them solves the equation. -/
theorem SliceTerm.isCritical_timeSlice [T2Space N] (S : SliceTerm F)
    (hA : F.cylinder.IsConnection A) {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (h : ∀ t ∈ s, F.sliceEnergy A t = 0) {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s)
    (h0 : ∀ y i, F.cylinder.selfDualCurvature A i (t₀, y) + S.toFun (timeSlice A t₀) y i = 0) :
    S.IsCritical (timeSlice A t) := by
  have hA0 (t) (ht : t ∈ s) := hA.curvature_eq_zero_of_sliceEnergy (h t ht)
  obtain ⟨u, hu, -, hu0⟩ := F.exists_temporalGauge hA
  have hB := (hA.gaugeTransform hu).isConnectionPath_timeSlice
  set B := F.cylinder.gaugeTransform u A with hBdef
  have h1 : pathForm (timeSlice B) = B :=
    funext fun p => PiLp.ext (Fin.cases (hu0 p).symm fun _ => rfl)
  have h2 (t) (ht : t ∈ s) (y : N) : HasDerivAt (fun s => timeSlice B s y) 0 t := by
    have h3 := MetricBundle.hasDerivAt_cylinder (p := (t, y)) (hB.isSmooth.isDiffAt (t, y))
    refine h3.congr_deriv (h3.deriv.symm.trans (PiLp.ext fun i => ?_))
    refine (hB.curvature_pathForm_zero (t, y) i).symm.trans ?_
    rw [h1, hBdef, QuaternionBundle.curvature_gaugeTransform (hA.1.isDiffAt _) (hu.1.isSmoothAt _)
      (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu _), hA0 t ht, mul_zero, zero_mul]
    rfl
  have h3 : timeSlice B t = timeSlice B t₀ := funext fun y => hs.is_const_of_deriv_eq_zero hs'
    (fun t ht => (h2 t ht y).differentiableAt.differentiableWithinAt)
      (fun t ht => (h2 t ht y).deriv) ht ht₀
  have h4 : S.IsCritical (timeSlice A t₀) :=
    S.isCritical_iff.2 ⟨hA.isConnectionPath_timeSlice.isConnection t₀, fun y => PiLp.ext fun i => by
      have h5 := (SliceTerm.IsSolutionOn.curvature_eq (S := S) (s := {t₀})
        ⟨hA, fun t ht => ht ▸ h0⟩ rfl y i).symm.trans (hA0 t₀ ht₀ y i)
      exact neg_eq_zero.1 h5⟩
  rw [hBdef, timeSlice_gaugeTransform hu.1, timeSlice_gaugeTransform hu.1] at h3
  have h5 := h4.gaugeTransform (QuaternionBundle.slice_mem_gaugeGroup hu t₀)
  obtain ⟨g, hg, hgA⟩ := QuaternionBundle.IsGaugeEquivalent.symm
    ⟨_, QuaternionBundle.slice_mem_gaugeGroup hu t, h3⟩
  exact hgA ▸ h5.gaugeTransform hg

end Cylinder

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {S V : ∀ k, SliceTerm (N k).bundle} {φ : ℝ → ℝ} {A : M → FormSpace}
  {a b : ℝ}

namespace QuaternionBundle.Ends

/-- **The energy between two times** if the weight `φ` of the terms `V k` depends on the time and
their functions do not increase the energy. -/
theorem energy_add_sum_le (hφ : Differentiable ℝ φ) (hφ' : Monotone φ)
    (hV : ∀ k B, (N k).bundle.IsConnection B → ε k * (V k).function B ≤ 0) (hA : F.IsConnection A)
    {D : ∀ k, ℝ × (N k).Slice → FormSpace} (hD : ∀ k, (N k).bundle.cylinder.IsConnection (D k))
    (hDA : ∀ k (p : ℝ × (N k).Slice), 1 ≤ ε k * p.1 → D k =ᶠ[𝓝 p] A ∘ (W.endAt k).map)
    (ha : 1 ≤ a) (hab : a ≤ b) (h : ∀ k t, ε k * t ∈ Icc a b → ∀ y i,
      (N k).bundle.cylinder.selfDualCurvature (D k) i (t, y) +
        ((N k).term + φ (ε k * t) • V k).toFun (timeSlice (D k) t) y i = 0) :
    (W.withTerm fun k => (N k).term + φ a • V k).energy A a +
        ∑ k, |∫ t in ε k * a..ε k * b, (N k).bundle.sliceEnergy (D k) t| ≤
      (W.withTerm fun k => (N k).term + φ b • V k).energy A b := by
  have h1 : ∫ x in {x | W.time x ≤ b}, F.chargeDensity A x ∂T.volume =
      ∫ x in {x | W.time x ≤ a}, F.chargeDensity A x ∂T.volume +
        ∑ k, ε k * ∫ t in ε k * a..ε k * b, ∫ y,
          (N k).bundle.cylinder.chargeDensity (D k) (t, y) ∂(N k).frame.volume := by
    have h1 := W.chargeBefore_eq_add hA hD hDA (t := fun _ => a) (t' := fun _ => b) (fun _ => ha)
      fun _ => hab
    rw [W.chargeBefore_const (by linarith), W.chargeBefore_const (by linarith)] at h1
    refine mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 Real.pi_ne_zero)) (h1.trans ?_)
    rw [mul_add, Finset.mul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h
    · simp [h, intervalCharge]
    · rw [if_neg (by rw [h]; norm_num), intervalCharge, h]
      simp only [neg_one_mul]
      rw [intervalIntegral.integral_symm (-a)]
  have h2 (k : κ) {t : ℝ} (ht : 1 ≤ ε k * t) : timeSlice (D k) t = (W.toEnd k).slice A t := by
    funext y
    rw [timeSlice, (hDA k (t, y) ht).eq_of_nhds]
    rfl
  have h3 (k : κ) := (N k).term.abs_integral_sliceEnergy_add_le (V k) (W.sign_mul_self k) hφ hφ'
    (hV k) (hD k) hab (h k)
  have h4 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h3 k
  have h5 {c : ℝ} (hc : 1 ≤ c) : (W.withTerm fun k => (N k).term + φ c • V k).energy A c =
      ∫ x in {x | W.time x ≤ c}, F.chargeDensity A x ∂T.volume -
        ∑ k, ε k * ((N k).term + φ c • V k).function (timeSlice (D k) (ε k * c)) := by
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun k _ => ?_)
    rw [h2 k (by rwa [← mul_assoc, W.sign_mul_self, one_mul])]
    rfl
  rw [h5 ha, h5 (ha.trans hab), h1]
  simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h4
  linarith

/-- **Without energy on the ends the slices are critical.**  From the time `r` on the terms of the
slices change to `S k`, whose functions do not increase the energy.  Then all slices of a solution
from the time `a` on are critical, if its whole energy is at most that up to the time `a`. -/
theorem isCritical_slice [∀ k, ConnectedSpace (N k).Slice] (hφ : Differentiable ℝ φ)
    (hφ' : Monotone φ) {r : ℝ} (h0 : ∀ t < r, φ t = 0) (h1 : ∀ t, r + 1 < t → φ t = 1)
    (hS : ∀ k, (S k).IsRegular) (hle : ∀ k B, (N k).bundle.IsConnection B →
      ε k * (S k).function B ≤ ε k * (N k).term.function B) (hA : F.IsConnection A)
    {x : ∀ k, (S k).CriticalClass} (hx : A ∈ (W.withTerm S).withLimits x) (ha : 1 ≤ a)
    (har : a < r) (h : ∀ k t, a ≤ ε k * t → ∀ y i,
      F.selfDualCurvature A i ((W.endAt k).map (t, y)) + ((N k).term +
        φ (ε k * t) • (S k + (-1 : ℝ) • (N k).term)).toFun ((W.toEnd k).slice A t) y i = 0)
    (hE : (W.withTerm S).limitEnergy x (F.charge A) ≤ W.energy A a) {k : κ} {t : ℝ}
    (ht : a < ε k * t) : (N k).term.IsCritical ((W.toEnd k).slice A t) := by
  choose D hD hDA hDs using fun k => W.exists_isConnection (k := k) hA
  let V (k : κ) : SliceTerm (N k).bundle := S k + (-1 : ℝ) • (N k).term
  have hV (k B) (hB : (N k).bundle.IsConnection B) : ε k * (V k).function B ≤ 0 := by
    have h2 : (V k).function B = (S k).function B + -1 * (N k).term.function B := rfl
    rw [h2]
    linarith [hle k B hB]
  have hDh (k t) (ht : a ≤ ε k * t) (y i) :
      (N k).bundle.cylinder.selfDualCurvature (D k) i (t, y) +
        ((N k).term + φ (ε k * t) • V k).toFun (timeSlice (D k) t) y i = 0 := by
    rw [(hDs k t (ha.trans ht)).2, (hDs k t (ha.trans ht)).1]
    exact h k t ht y i
  -- far out the equation is that of `S`
  have hsol (k : κ) : ((W.withTerm S).toEnd k).IsSolutionAfter A (r + 1) := fun t y ht i => by
    have ht' : r + 1 < ε k * t := ht
    have h2 := h k t (by linarith) y i
    rw [h1 _ ht'] at h2
    refine Eq.trans (congrArg (F.selfDualCurvature A i ((W.endAt k).map (t, y)) + ·) ?_) h2
    show (S k).toFun ((W.toEnd k).slice A t) y i = (N k).term.toFun ((W.toEnd k).slice A t) y i +
      (1 : ℝ) • ((S k).toFun ((W.toEnd k).slice A t) y i +
        (-1 : ℝ) • (N k).term.toFun ((W.toEnd k).slice A t) y i)
    module
  have hi := (W.withTerm S).integrable_chargeDensity hS hA hx fun k => ⟨_, hsol k⟩
  have key (b : ℝ) (hb : r + 1 < b) :
      ∑ k, |∫ t in ε k * a..ε k * b, (N k).bundle.sliceEnergy (D k) t| ≤ 0 := by
    have h2 := energy_add_sum_le (W := W) (b := b) hφ hφ' hV hA hD hDA ha (by linarith)
      fun k t ht => hDh k t ht.1
    have h3 := (W.withTerm S).limitEnergy_sub hA hx hsol hb (by linarith) hi
    have h4 : (W.withTerm fun k => (N k).term + φ a • V k).energy A a = W.energy A a := by
      refine congrArg (_ - ·) (Finset.sum_congr rfl fun k _ => ?_)
      show ε k * ((N k).term.function _ + φ a * _) = _
      rw [h0 a har, zero_mul, add_zero]
      rfl
    have h5 : (W.withTerm fun k => (N k).term + φ b • V k).energy A b =
        (W.withTerm S).energy A b := by
      refine congrArg (_ - ·) (Finset.sum_congr rfl fun k _ => congrArg (ε k * ·) ?_)
      show (N k).term.function ((W.toEnd k).slice A (ε k * b)) +
        φ b * ((S k).function ((W.toEnd k).slice A (ε k * b)) +
          -1 * (N k).term.function ((W.toEnd k).slice A (ε k * b))) =
            (S k).function ((W.toEnd k).slice A (ε k * b))
      rw [h1 b hb]
      ring
    have h6 := h3.ge.trans' ENNReal.toReal_nonneg
    linarith
  -- the energy is zero in all slices
  have hE0 (k t) (ht : a < ε k * t) : (N k).bundle.sliceEnergy (D k) t = 0 := by
    by_contra h2
    obtain ⟨b, hb, htb⟩ : ∃ b, r + 1 < b ∧ ε k * t ≤ b :=
      ⟨max (r + 2) (ε k * t), lt_max_of_lt_left (by linarith), le_max_right _ _⟩
    have h3 := abs_nonpos_iff.1 ((Finset.single_le_sum
      (f := fun k => |∫ t in ε k * a..ε k * b, (N k).bundle.sliceEnergy (D k) t|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans (key b hb))
    have h4 {c d : ℝ} (hcd : c < d) (ht : t ∈ Icc c d) :
        0 < ∫ t in c..d, (N k).bundle.sliceEnergy (D k) t :=
      intervalIntegral.integral_pos hcd (hD k).continuous_sliceEnergy.continuousOn
        (fun _ _ => sliceEnergy_nonneg _ _) ⟨t, ht, (sliceEnergy_nonneg _ _).lt_of_ne' h2⟩
    rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h5 | h5
    · simp only [h5, one_mul] at h3 ht htb
      exact (h4 (ht.trans_le htb) ⟨ht.le, htb⟩).ne' h3
    · simp only [h5, neg_one_mul] at h3 ht htb
      rw [intervalIntegral.integral_symm, neg_eq_zero] at h3
      exact (h4 (by linarith) ⟨by linarith, by linarith⟩).ne' h3
  have h2 : ε k * (ε k * ((a + r) / 2)) = (a + r) / 2 := by
    rw [← mul_assoc, W.sign_mul_self, one_mul]
  rw [← (hDs k t (by linarith)).1]
  refine (N k).term.isCritical_timeSlice (hD k) (s := {t | a < ε k * t})
    (isOpen_lt continuous_const (by fun_prop))
    (convex_halfSpace_gt (IsLinearMap.isLinearMap_smul (ε k)) a).isPreconnected (hE0 k) ht
    (t₀ := ε k * ((a + r) / 2)) ?_ fun y i => ?_
  · show a < ε k * (ε k * ((a + r) / 2))
    linarith
  · refine Eq.trans (congrArg ((N k).bundle.cylinder.selfDualCurvature (D k) i _ + ·) ?_)
      (hDh k (ε k * ((a + r) / 2)) (by linarith) y i)
    rw [h2, h0 _ (by linarith)]
    show (N k).term.toFun (timeSlice (D k) (ε k * ((a + r) / 2))) y i =
      (N k).term.toFun (timeSlice (D k) (ε k * ((a + r) / 2))) y i +
        (0 : ℝ) • (V k).toFun (timeSlice (D k) (ε k * ((a + r) / 2))) y i
    rw [zero_smul, add_zero]

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
