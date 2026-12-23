/-
The charge and the energy of solutions before given times on the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.PartEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Partial

/-!
# Charge and energy before given times

A four-manifold is cut at one time on each of its cylindrical ends.  If the times change, so does
the charge of a connection before them, by the charges of pieces of the cylinders.  This charge
bounds the energy of solutions there, for all late times and for all parameters near a given one.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.chargeBefore_const`: the same time on all
  ends.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.chargeBefore_eq_add`: other times.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_lintegral_between_eq`: the energy
  between two times on an end.
* `FurtherProofs.InstantonKnot.Family.IsAdapted.exists_forall_lintegral_before_le`: the energy
  before given times.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

namespace QuaternionBundle.Ends

variable {t t' : κ → ℝ} {a : ℝ}

/-- The points of one end before given times. -/
theorem mem_before_iff_of_mem_target (ht : ∀ k, 0 ≤ t k) {k : κ} {x : M}
    (hx : x ∈ (W.endAt k).map.target) : x ∈ W.before t ↔ W.time x ≤ t k := by
  obtain ⟨p, hp, rfl⟩ := (W.endAt k).map.image_source_eq_target.ge hx
  have h1 : W.time ((W.endAt k).map p) = ε k * p.1 := W.isEndSystem.apply_map k p hp
  rw [h1, map_mem_before ht (((W.endAt k).mem_source_map p).1 hp)]

variable [J.Boundaryless] [FiniteDimensional ℝ E] [BoundarylessManifold I M] {A : M → FormSpace}
  {k : κ} {D : ℝ × (N k).Slice → FormSpace}

/-- Solutions of the equation of an end, as connections on the cylinder. -/
theorem isSolutionOn (hA : F.IsConnection A) (hD : (N k).bundle.cylinder.IsConnection D)
    (hDA : ∀ p : ℝ × (N k).Slice, 1 ≤ ε k * p.1 → D =ᶠ[𝓝 p] A ∘ (W.endAt k).map) {S : Set ℝ}
    (hS : ∀ τ ∈ S, 1 ≤ ε k * τ) (h : ∀ τ ∈ S, ∀ y, ∀ i : Fin 3,
      F.selfDualCurvature A i ((W.endAt k).map (τ, y)) +
        (N k).term.toFun ((W.toEnd k).slice A τ) y i = 0) : (N k).term.IsSolutionOn S D := by
  refine ⟨hD, fun τ hτ y i => ?_⟩
  have h1 : timeSlice D τ = (W.toEnd k).slice A τ := funext fun y => by
    rw [timeSlice, (hDA (τ, y) (hS τ hτ)).eq_of_nhds]
    rfl
  rw [h1, ← h τ hτ y i, ← selfDualCurvature_comp (F' := (N k).bundle.cylinder)
    (W.endAt k).isIdentification (((W.endAt k).mem_source_map (τ, y)).2
      (one_pos.trans_le (hS τ hτ))) (hA.1.isDiffAt _)]
  simp only [selfDualCurvature, curvature_congr (hDA (τ, y) (hS τ hτ))]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

omit [J.Boundaryless] [BoundarylessManifold I M] in
/-- **The charge before the same time on all ends.** -/
theorem chargeBefore_const (W : F.Ends N ε) (ha : 0 ≤ a) (A : M → FormSpace) :
    W.chargeBefore A (fun _ => a) =
      (2 * Real.pi ^ 2)⁻¹ * ∫ x in {x | W.time x ≤ a}, F.chargeDensity A x ∂T.volume := by
  rw [chargeBefore, W.before_const ha]

/-- **The energy between two times on an end** is bounded by the charge. -/
theorem exists_lintegral_between_eq (hA : F.IsConnection A)
    (hDA : ∀ p : ℝ × (N k).Slice, 1 ≤ ε k * p.1 → D =ᶠ[𝓝 p] A ∘ (W.endAt k).map) {a b : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hs : (N k).term.IsSolutionOn {τ | a ≤ ε k * τ ∧ ε k * τ ≤ b} D) :
    ∃ e, 0 ≤ e ∧ ∫⁻ x in {x | a < W.time x ∧ W.time x ≤ b} ∩ (W.endAt k).map.target,
      F.endDensity W.time A x ∂T.volume = ENNReal.ofReal e ∧
        e ≤ 2 * Real.pi ^ 2 * (if 0 < ε k then (N k).bundle.intervalCharge D a b else
          (N k).bundle.intervalCharge D (-b) (-a)) + 2 * (N k).term.bound := by
  have h1 {c d : ℝ} (hcd : c ≤ d) (h : ∀ τ ∈ Icc c d, a ≤ ε k * τ ∧ ε k * τ ≤ b) :
      |∫ τ in c..d, (N k).bundle.sliceEnergy D τ| ≤
        2 * Real.pi ^ 2 * (N k).bundle.intervalCharge D c d + 2 * (N k).term.bound := by
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hcd fun _ _ => sliceEnergy_nonneg _ _),
      intervalCharge, mul_inv_cancel_left₀ (by positivity)]
    exact (N k).term.integral_sum_sq_le hs.isConnection hcd fun τ hτ =>
      hs.selfDualCurvature_add τ (h τ hτ)
  refine ⟨_, abs_nonneg _, (W.ofReal_abs_integral_sliceEnergy hA hs.isConnection (by linarith) hab
    fun p hp => hDA p (by linarith)).symm, ?_⟩
  rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h
  · simp only [h, one_mul, zero_lt_one, if_true] at h1 ⊢
    exact h1 hab fun τ hτ => hτ
  · rw [if_neg (by rw [h]; norm_num), h, neg_one_mul, neg_one_mul, intervalIntegral.integral_symm,
      abs_neg]
    exact h1 (neg_le_neg hab) fun τ hτ => by
      rw [h]
      constructor <;> linarith [hτ.1, hτ.2]

/-- **The charge before other times.** -/
theorem chargeBefore_eq_add [T2Space M] [Fintype κ] (W : F.Ends N ε) (hA : F.IsConnection A)
    {D : ∀ k, ℝ × (N k).Slice → FormSpace} (hD : ∀ k, (N k).bundle.cylinder.IsConnection (D k))
    (hDA : ∀ k (p : ℝ × (N k).Slice), 1 ≤ ε k * p.1 → D k =ᶠ[𝓝 p] A ∘ (W.endAt k).map)
    (ht : ∀ k, 1 ≤ t k) (htt' : ∀ k, t k ≤ t' k) :
    W.chargeBefore A t' = W.chargeBefore A t + ∑ k, if 0 < ε k then
      (N k).bundle.intervalCharge (D k) (t k) (t' k) else
        (N k).bundle.intervalCharge (D k) (-t' k) (-t k) := by
  rw [chargeBefore, W.setIntegral_before_eq_add (fun k => zero_le_one.trans (ht k)) htt'
    (W.integrableOn_before (continuous_chargeDensity hA) t'), mul_add, finsum_eq_sum_of_fintype,
      Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
  have h2 : MeasurableSet {p : ℝ × (N k).Slice | ε k * p.1 ≤ t' k} :=
    measurableSet_le (measurable_fst.const_mul _) measurable_const
  have h3 : {p : ℝ × (N k).Slice | t k < ε k * p.1 ∧ ε k * p.1 ≤ t' k} =
      {p | t k < ε k * p.1} ∩ {p | ε k * p.1 ≤ t' k} := rfl
  rw [h3, ← setIntegral_indicator h2]
  refine (congrArg _ (SliceDatum.setIntegral_piece (W.sign_mul_self k) (htt' k)
    (continuous_chargeDensity (hD k)).continuousOn (fun p hp hp' => ?_) fun p hp => ?_)).trans ?_
  · rw [indicator_of_mem (show p ∈ {p | ε k * p.1 ≤ t' k} from hp'.le),
      chargeDensity_congr (hDA k p (by linarith [ht k])), chargeDensity_comp
        (F' := (N k).bundle.cylinder) (W.endAt k).isIdentification
          (((W.endAt k).mem_source_map p).2 (by linarith [ht k])) (hA.1.isDiffAt _)]
  · exact indicator_of_notMem (show p ∉ {p | ε k * p.1 ≤ t' k} from not_le.2 hp) _
  · rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with h | h
    · simp only [h, one_mul, zero_lt_one, if_true]
      rfl
    · rw [if_neg (by rw [h]; norm_num), intervalCharge, ← intervalIntegral.integral_comp_neg]
      simp only [h, neg_one_mul]

end QuaternionBundle.Ends

open QuaternionBundle QuaternionBundle.Ends

variable [J.Boundaryless] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [T2Space M] [Finite κ]

/-- **The charge before given times** bounds the energy there, for solutions of the equations of a
family and for all parameters near a given one. -/
theorem Family.IsAdapted.exists_forall_lintegral_before_le {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] {P : Family F Λ} (hP : P.IsAdapted W) (l₀ : Λ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ l in 𝓝 l₀, ∀ A, F.IsConnection A → ∀ t : κ → ℝ, (∀ k, C ≤ t k) →
      (∀ x ∈ W.before t, (P.problem fun _ _ => ()).equation (l, A) x = 0) →
        0 ≤ W.chargeBefore A t + C ∧ ∫⁻ x in W.before t, F.endDensity W.time A x ∂T.volume ≤
          ENNReal.ofReal (C * (W.chargeBefore A t + C)) := by
  cases nonempty_fintype κ
  obtain ⟨R, hR, h⟩ := hP.exists_forall_selfDualCurvature_add
  set a := R + 1
  have ha : 1 ≤ a := le_add_of_nonneg_left hR
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  obtain ⟨C, hC, c, hc⟩ :=
    P.exists_setIntegral_energyDensity_le l₀ (W.isEndSystem.isCompact_le a)
  set b := ∑ k, 2 * ((N k).term.bound : ℝ)
  set d := 2 * Real.pi ^ 2
  have hd : 0 < d := by positivity
  set m := (C + 1) * d
  refine ⟨a + m + |d⁻¹ * (c + b)|, by positivity, hc.mono fun l hl A hA t ht h0 => ?_⟩
  have h1 := abs_nonneg (d⁻¹ * (c + b))
  have hm : 0 ≤ m := by positivity
  have hat (k : κ) : a ≤ t k := by linarith [ht k]
  have ht0 (k : κ) : 0 ≤ t k := ha0.trans (hat k)
  choose D hD hDA _ using fun k => W.exists_isConnection (k := k) hA
  choose e he0 he he' using fun k => exists_lintegral_between_eq hA (hDA k) ha (hat k)
    (isSolutionOn hA (hD k) (hDA k) (fun τ hτ => ha.trans hτ.1) fun τ hτ y i =>
      h l A hA k τ y (by linarith [hτ.1])
        (h0 _ ((map_mem_before ht0 (by linarith [hτ.1])).2 hτ.2)) i)
  have h2 := hl A hA fun x hx => h0 x (before_mono hat ((W.before_const ha0).ge hx))
  have h3 := W.chargeBefore_eq_add hA hD hDA (fun _ => ha) hat
  rw [W.chargeBefore_const ha0] at h3
  set q₀ := ∫ x in {x | W.time x ≤ a}, F.chargeDensity A x ∂T.volume
  set q : κ → ℝ := fun k => if 0 < ε k then (N k).bundle.intervalCharge (D k) a (t k) else
    (N k).bundle.intervalCharge (D k) (-t k) (-a)
  -- both parts of the energy
  have h4 : 0 ≤ q₀ + c := (mul_nonneg_iff_of_pos_left hC).1
    ((integral_nonneg (F.energyDensity_nonneg A)).trans h2)
  have h5 : 0 ≤ ∑ k, e k := Finset.sum_nonneg fun k _ => he0 k
  have h6 : q₀ + c + ∑ k, e k ≤ d * (W.chargeBefore A t + (a + m + |d⁻¹ * (c + b)|)) := by
    have h6 : ∑ k, e k ≤ d * ∑ k, q k + b := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => he' k
    have h7 : c + b ≤ d * |d⁻¹ * (c + b)| :=
      (mul_inv_cancel_left₀ hd.ne' _).ge.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hd.le)
    have h8 : d * W.chargeBefore A t = q₀ + d * ∑ k, q k := by
      rw [h3, mul_add, mul_inv_cancel_left₀ hd.ne']
    have h9 : 0 ≤ d * (a + m) := by positivity
    rw [mul_add, h8, mul_add d (a + m)]
    linarith
  have h7 := (mul_nonneg_iff_of_pos_left hd).1 ((add_nonneg h4 h5).trans h6)
  refine ⟨h7, ?_⟩
  have h8 : W.before t ⊆ {x | W.time x ≤ a} ∪
      ⋃ k, {x | a < W.time x ∧ W.time x ≤ t k} ∩ (W.endAt k).map.target := fun x hx => by
    refine (le_or_gt (W.time x) a).imp id fun h8 => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 (W.isEndSystem.iUnion_target.ge (ha0.trans_lt h8))
    exact mem_iUnion.2 ⟨k, ⟨h8, (mem_before_iff_of_mem_target ht0 hk).1 hx⟩, hk⟩
  have h9 : ∫⁻ x in {x | W.time x ≤ a}, F.endDensity W.time A x ∂T.volume ≤
      ENNReal.ofReal (C * (q₀ + c)) := by
    refine (lintegral_mono fun x => (F.isEnergyPart_endDensity W.time).le A x).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((continuous_energyDensity hA).continuousOn.integrableOn_compact
        (W.isEndSystem.isCompact_le a)) (ae_of_all _ (F.energyDensity_nonneg A))]
    exact ENNReal.ofReal_le_ofReal h2
  calc ∫⁻ x in W.before t, F.endDensity W.time A x ∂T.volume
      ≤ ENNReal.ofReal (C * (q₀ + c)) + ∑ k, ENNReal.ofReal (e k) :=
        (lintegral_mono_set h8).trans ((lintegral_union_le _ _ _).trans (add_le_add h9
          ((lintegral_iUnion_le _ _).trans_eq ((tsum_fintype _).trans
            (Finset.sum_congr rfl fun k _ => he k)))))
    _ = ENNReal.ofReal (C * (q₀ + c) + ∑ k, e k) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => he0 k, ENNReal.ofReal_add (by positivity) h5]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h10 : C * (q₀ + c) + ∑ k, e k ≤ (C + 1) * (q₀ + c + ∑ k, e k) := by
          linarith [mul_nonneg hC.le h5]
        refine h10.trans ((mul_le_mul_of_nonneg_left h6 (by positivity)).trans ?_)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) h7

end FurtherProofs.InstantonKnot
