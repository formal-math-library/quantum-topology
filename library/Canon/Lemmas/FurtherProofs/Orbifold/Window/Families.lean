/-
Families of perturbations with terms in windows of the ends of a four-dimensional orbifold.
-/
import Canon.Lemmas.InstantonFloer.Closed.PerturbationDense
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Combination
import Canon.Lemmas.FurtherProofs.Orbifold.Good.EndsTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Data
import Canon.Lemmas.FurtherProofs.Orbifold.Window.Basic

/-!
# Families with terms in windows

On the ends of a four-orbifold the perturbations of the slices are switched on late, and there are
further terms in a window before.  These are the families of perturbations for which the solutions
are shown to be regular.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasWindow W φ b S P`: the terms of the family `P`.

## Main results

* `FurtherProofs.Orbifold.exists_isWindow_le`: windows have small weights with small derivatives.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasTerms.lintegral_toFun_add_le`: the square of
  the terms in the mean.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasWindow.isRegularBelow`: the functions of the
  terms on the slices determine whether the family is regular.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open MeasureTheory Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

/-- Multiples of weights of windows. -/
theorem IsWindow.const_mul {L c : ℝ} {b : ℝ → ℝ} (hb : IsWindow L b) (hc : 0 < c) :
    IsWindow L fun t => c * b t := by
  have h1 : logDeriv (fun t => c * b t) = logDeriv b := funext fun t =>
    logDeriv_const_mul t c hc.ne'
  exact ⟨contDiff_const.mul hb.contDiff, fun t ht => mul_pos hc (hb.pos t ht),
    fun t ht => by rw [hb.eq_zero t ht, mul_zero],
    fun s t hs ht => by rw [mul_right_inj' hc.ne', hb.eq_iff s t hs ht],
    fun t ht => h1 ▸ hb.frequently_ne t ht⟩

/-- Windows have small weights with small derivatives. -/
theorem exists_isWindow_le {L : ℝ} (hL : 0 < L) :
    ∃ b, IsWindow L b ∧ ∀ t, |b t| ≤ 1 ∧ |deriv b t| ≤ 1 := by
  obtain ⟨b, hb⟩ := exists_isWindow hL
  have hbc : HasCompactSupport b := .intro isCompact_Icc fun t ht =>
    hb.eq_zero t fun h => ht (Ioo_subset_Icc_self h)
  obtain ⟨C, hC⟩ := hb.contDiff.continuous.bounded_above_of_compact_support hbc
  obtain ⟨D, hD⟩ := (hb.contDiff.continuous_deriv (by simp)).bounded_above_of_compact_support
    hbc.deriv
  have h1 (x : ℝ) (hx : x ≤ |C| + |D|) : (|C| + |D| + 1)⁻¹ * x ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  refine ⟨_, hb.const_mul (c := (|C| + |D| + 1)⁻¹) (by positivity), fun t => ⟨?_, ?_⟩⟩
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    exact h1 _ ((hC t).trans (by linarith [le_abs_self C, abs_nonneg D]))
  · rw [deriv_const_mul _ (hb.contDiff.differentiable (by simp) t), abs_mul,
      abs_of_nonneg (by positivity)]
    exact h1 _ ((hD t).trans (by linarith [le_abs_self D, abs_nonneg C]))

/-- There are infinitely many twin data: those without loops. -/
theorem infinite_twinData {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] (R : Set Y) : Infinite (TwinData R) := by
  obtain ⟨D⟩ := InstantonFloer.Closed.nonempty_cylinderData (M := Y)
  let f (r : ℝ) : TwinData R :=
    { tori :=
        { D with
          l := 0
          q := Fin.elim0
          h := fun _ => 0
          contMDiff_q := fun j => j.elim0
          periodic_q := fun j => j.elim0
          immersion_q := fun j => j.elim0
          base_q := ⟨1, one_pos, fun j => j.elim0⟩
          contDiff_h := contDiff_const
          invariant_h := fun _ _ _ => rfl }
      l := 0
      pair := Equiv.equivOfIsEmpty _ _
      f := fun _ => r
      contDiff_f := contDiff_const
      mem_q := fun k => k.elim0 }
  exact .of_injective f fun r s h => congrArg (fun D : TwinData R => D.f 0) h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {κ : Type} {ε : κ → ℝ} {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {N : κ → SliceDatum (𝓡 3)} {W : F.Ends N ε} {P Q : Perturbation F} {φ b : ℝ → ℝ}
  {S : ∀ k, SliceTerm (N k).bundle}

namespace QuaternionBundle.Ends

variable (W φ b S) in
/-- The equation has the metric of the orbifold.  Its terms live on the ends: they are the
perturbations of the slices with the weight `φ` and the terms `S` with the weight `b`. -/
structure HasWindow (P : Family F Unit) : Prop where
  metric_eq : P.metric () = 1
  term_eq_zero {A : M → FormSpace} {x : M} : F.IsConnection A → W.time x ≤ 0 → P.term () A x = 0
  term_map {A : M → FormSpace} {k : κ} {t : ℝ} (y : (N k).Slice) : F.IsConnection A →
    0 < ε k * t → P.term () A ((W.endAt k).map (t, y)) =
      liftForm (φ (ε k * t) • (N k).term.toFun ((W.toEnd k).slice A t) y +
        b (ε k * t) • (S k).toFun ((W.toEnd k).slice A t) y)

/-- The terms on the ends are bounded by their weights. -/
theorem HasTerms.norm_toFun_le (hP : W.HasTerms φ S P) {C : ℝ≥0} (hC : ∀ k, (S k).bound ≤ C)
    {A : M → FormSpace} (hA : F.IsConnection A) {x : M} (hx : 0 < W.time x) :
    ‖P.toFun A x‖ ≤ |φ (W.time x)| * C := by
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
  have h1 : 0 < ε k * p.1 := ((W.endAt k).mem_source_map p).1 hp
  have h2 : W.time ((W.endAt k).map p) = ε k * p.1 := W.isEndSystem.apply_map k p hp
  have h3 : ‖(S k).toFun ((W.toEnd k).slice A p.1) p.2‖ ≤ C :=
    (enorm_le_coe.1 ((S k).enorm_le p.2 ((W.toEnd k).isConnection_slice hA h1))).trans
      (NNReal.coe_le_coe.2 (hC k))
  refine (congrArg norm (hP.isWeightedTerm k A hA p.1 h1 p.2)).trans_le ?_
  rw [norm_smul, InstantonKnot.norm_liftForm]
  exact (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans_eq
    (congrArg (|φ ·| * (C : ℝ)) h2.symm)

/-- **The square of the terms in the mean** up to the time `β`, if the terms of the slices are
switched on after the time `r` and the other ones act between the times `s` and `t`. -/
theorem HasTerms.lintegral_toFun_add_le (hP : W.HasTerms φ (fun k => (N k).term) P)
    (hQ : W.HasTerms b S Q) {μ : Measure M} {V : ℝ≥0}
    (hV : ∀ s t : ℝ, μ {x | 0 < W.time x ∧ W.time x ∈ Icc s t} ≤ V * ENNReal.ofReal (t - s))
    {s t r β : ℝ} (hst : s ≤ t) (htr : t ≤ r) (hr : r ≤ β) (hφ : ∀ t, |φ t| ≤ 1)
    (hb : ∀ t, |b t| ≤ 1) (hφ0 : ∀ t ≤ r, φ t = 0) (hb0 : ∀ r, r ∉ Ioo s t → b r = 0) {C D : ℝ≥0}
    (hC : ∀ k, (N k).term.bound ≤ C) (hD : ∀ k, (S k).bound ≤ D) {A : M → FormSpace}
    (hA : F.IsConnection A) : ∫⁻ x in {x | W.time x ≤ β}, ‖(P + Q).toFun A x‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal (V * (β - r) * C ^ 2 + V * (t - s) * D ^ 2) := by
  have hτ : Continuous W.time := W.isEndSystem.contMDiff.continuous
  set I : ℝ → ℝ → Set M := fun s t => {x | 0 < W.time x ∧ W.time x ∈ Icc s t}
  have hI (s t : ℝ) : MeasurableSet (I s t) :=
    (measurableSet_lt measurable_const hτ.measurable).inter (hτ.measurable measurableSet_Icc)
  have h1 (x : M) (hx : W.time x ≤ β) : ‖(P + Q).toFun A x‖ₑ ^ 2 ≤
      (I r β).indicator (fun _ => (C : ℝ≥0∞) ^ 2) x +
        (I s t).indicator (fun _ => (D : ℝ≥0∞) ^ 2) x := by
    show ‖P.toFun A x + Q.toFun A x‖ₑ ^ 2 ≤ _
    rcases le_or_gt (W.time x) 0 with h0 | h0
    · simp [hP.toFun_eq_zero hA h0, hQ.toFun_eq_zero hA h0]
    have h2 := hP.norm_toFun_le hC hA h0
    have h3 := hQ.norm_toFun_le hD hA h0
    rcases le_or_gt (W.time x) r with h4 | h4
    · rw [hφ0 _ h4, abs_zero, zero_mul, norm_le_zero_iff] at h2
      rw [h2, zero_add]
      by_cases h5 : W.time x ∈ Ioo s t
      · refine le_trans ?_ le_add_self
        rw [indicator_of_mem (show x ∈ I s t from ⟨h0, Ioo_subset_Icc_self h5⟩)]
        exact pow_le_pow_left' (enorm_le_coe.2 (h3.trans (mul_le_of_le_one_left D.2 (hb _)))) 2
      · rw [hb0 _ h5, abs_zero, zero_mul, norm_le_zero_iff] at h3
        simp [h3]
    · rw [hb0 _ fun h => (h.2.trans_le htr).not_gt h4, abs_zero, zero_mul, norm_le_zero_iff] at h3
      rw [h3, add_zero]
      refine le_trans ?_ le_self_add
      rw [indicator_of_mem (show x ∈ I r β from ⟨h0, h4.le, hx⟩)]
      exact pow_le_pow_left' (enorm_le_coe.2 (h2.trans (mul_le_of_le_one_left C.2 (hφ _)))) 2
  calc _ ≤ ∫⁻ x, ((I r β).indicator (fun _ => (C : ℝ≥0∞) ^ 2) x +
        (I s t).indicator (fun _ => (D : ℝ≥0∞) ^ 2) x) ∂μ :=
        (setLIntegral_mono' (hτ.measurable measurableSet_Iic) h1).trans
          (setLIntegral_le_lintegral _ _)
    _ = (C : ℝ≥0∞) ^ 2 * μ (I r β) + (D : ℝ≥0∞) ^ 2 * μ (I s t) := by
        rw [lintegral_add_left (measurable_const.indicator (hI _ _)), lintegral_indicator_const
          (hI _ _), lintegral_indicator_const (hI _ _)]
    _ ≤ (C : ℝ≥0∞) ^ 2 * (V * ENNReal.ofReal (β - r)) +
        (D : ℝ≥0∞) ^ 2 * (V * ENNReal.ofReal (t - s)) := by gcongr <;> exact hV _ _
    _ = _ := by
        have h2 := sub_nonneg.2 hst
        have h3 := sub_nonneg.2 hr
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (p := V * (β - r)) (by positivity),
          ENNReal.ofReal_mul (p := V * (t - s)) (by positivity),
          ENNReal.ofReal_mul (p := V) (by positivity), ENNReal.ofReal_mul (p := V) (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity)]
        simp only [ENNReal.ofReal_coe_nnreal]
        ring

/-- After the window the terms are those of the slices. -/
theorem HasTerms.isSliceTermAfter_add (hP : W.HasTerms φ (fun k => (N k).term) P)
    (hQ : W.HasTerms b S Q) {β : ℝ} (hβ : 0 ≤ β) (h1 : ∀ t, β ≤ t → φ t = 1 ∧ b t = 0) (k : κ) :
    (W.toEnd k).IsSliceTermAfter (P + Q).toFun β := fun A hA t y ht => by
  obtain ⟨h2, h3⟩ := h1 (ε k * t) (le_of_lt ht)
  have h4 : 0 < ε k * t := hβ.trans_lt ht
  refine (congrArg₂ (· + ·) (hP.isWeightedTerm k A hA t h4 y)
    (hQ.isWeightedTerm k A hA t h4 y)).trans ?_
  dsimp only
  rw [h2, h3, one_smul, zero_smul, add_zero]
  rfl

/-- The functions of the slice terms determine the terms in the window. -/
theorem HasWindow.term_eq
    {S' : ∀ k, SliceTerm (N k).bundle} {P' : Family F Unit} (h : W.HasWindow φ b S' P')
    (hP : W.HasTerms φ (fun k => (N k).term) P) (hQ : W.HasTerms b S Q)
    (hS : ∀ k a, (N k).bundle.IsConnection a → (S' k).function a = (S k).function a)
    {A : M → FormSpace} (hA : F.IsConnection A) : P'.term () A = (P + Q).toFun A := by
  funext x
  show _ = P.toFun A x + Q.toFun A x
  rcases le_or_gt (W.time x) 0 with hx | hx
  · rw [hP.toFun_eq_zero hA hx, hQ.toFun_eq_zero hA hx, add_zero, h.term_eq_zero hA hx]
  obtain ⟨k, z, hz, rfl⟩ := W.isEndSystem.exists_map_eq hx
  have h1 : 0 < ε k * z.1 := ((W.endAt k).mem_source_map z).1 hz
  have h2 : (S k).toFun ((W.toEnd k).slice A z.1) = (S' k).toFun ((W.toEnd k).slice A z.1) := by
    simpa using SliceTerm.toFun_eq_add_sum (c := 0) (R := fun _ : Fin 0 => S' k)
      (fun b hb => by rw [hS k b hb]; simp) ((W.toEnd k).isConnection_slice hA h1)
  refine (h.term_map z.2 hA h1).trans (Eq.trans ?_ (congrArg₂ (· + ·)
    (hP.isWeightedTerm k A hA z.1 h1 z.2) (hQ.isWeightedTerm k A hA z.1 h1 z.2)).symm)
  rw [h2]
  refine PiLp.ext (Fin.cases ?_ fun i => rfl)
  show 0 = (_ : ℝ) • (0 : ℍ[ℝ]) + (_ : ℝ) • (0 : ℍ[ℝ])
  rw [smul_zero, smul_zero, add_zero]

/-- **The functions of the slice terms** determine whether the family is regular. -/
theorem HasWindow.isRegularBelow [T2Space M] {S' : ∀ k, SliceTerm (N k).bundle} {P' : Family F Unit}
    (h : W.HasWindow φ b S' P') (hP : W.HasTerms φ (fun k => (N k).term) P)
    (hQ : W.HasTerms b S Q)
    (hS : ∀ k a, (N k).bundle.IsConnection a → (S' k).function a = (S k).function a) {C : Set M}
    (hC : P'.IsWithin C) {K : Set Unit} {j : ℤ}
    (hPQ : ((P + Q).family Unit).IsRegularBelow W C K j) : P'.IsRegularBelow W C K j :=
  hPQ.congr hC fun _ => ⟨h.metric_eq, fun A hA => by
    rw [Perturbation.family_term]
    exact h.term_eq hP hQ hS hA⟩

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
