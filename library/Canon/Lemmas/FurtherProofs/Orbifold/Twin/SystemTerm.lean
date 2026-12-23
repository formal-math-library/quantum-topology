/-
Slice terms of perturbations by twin traces.
-/
import Canon.Lemmas.InstantonFloer.Closed.HolonomyVariation
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Combination
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.TermCombination
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.PairingBound
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.System
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Terms

/-!
# Slice terms of perturbations by twin traces

Perturbations by twin traces are the functions of smooth slice terms.  The gradients on all bundles
have a common bound.

## Main results

* `FurtherProofs.Orbifold.TwinBundle.exists_isTerm`: the slice terms.
* `FurtherProofs.Orbifold.TwinBundle.exists_norm_toFun_le`: the bound.
* `FurtherProofs.Orbifold.TwinBundle.IsTerm.add_combination`: sums.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set TopologicalSpace MeasureTheory
open InstantonFloer.Closed (CylinderData Form OrientedFrame contDiff_loopPullback contDiff_loopSpeed
  contDiff_timeCut contDiff_weightFun hasDerivAt_eval_eq_integral loopArg loopPullback loopSpeed
  re_loopPullback timeCut timeCut_eq_zero weightFun)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [OrbifoldSpace (𝓡 3) X]
  [MeasurableSpace X] [BorelSpace X] {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)}
  {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {R : Set X}

variable (T e) in
/-- The derivatives of a cylinder function are at most a multiple of the integral of the length of
the direction. -/
private theorem exists_abs_deriv_eval_le [T2Space X] (D : CylinderData U) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {A b : Form U} {β : X → ℝ}, InstantonFloer.Closed.IsConnection A →
      InstantonFloer.Closed.IsConnection b → Continuous β → 0 ≤ β →
        (∀ i x, ‖b i x‖ ≤ β x.1.1) →
          |deriv (fun s : ℝ => D.eval e (A + s • b)) 0| ≤ C * ∫ x, β x ∂T.volume := by
  obtain ⟨η, hη, hbase⟩ := D.base_q
  set δ := min (η / 2) (2 * Real.pi)
  have hδ : 0 < δ := lt_min (half_pos hη) Real.two_pi_pos
  have hδη : 2 * δ ≤ η := by linarith [min_le_left (η / 2) (2 * Real.pi)]
  set K : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := Icc (-δ) (2 * Real.pi) ×ˢ Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 1)
  let q (k : Fin D.l) (p : ℝ × EuclideanSpace ℝ (Fin 2)) : U := D.q k p.1 p.2
  have hq (k : Fin D.l) : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (q k) :=
    D.contMDiff_q k
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod volume volume).IsAddHaarMeasure
  have hr (k : Fin D.l) : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞
      fun p => (q k p).1 := contMDiff_subtype_val.comp (hq k)
  have hvol (k : Fin D.l) : ∃ C : ℝ≥0,
      (volume.restrict K).map (fun p => (q k p).1.1) ≤ (C : ℝ≥0∞) • T.volume := by
    obtain ⟨C, -, hC⟩ := InstantonKnot.exists_map_restrict_le T.onRegular (hr k) (by simp) hK
      fun p hp => by
        have h := mfderiv_comp p ((contMDiff_subtype_val (I := 𝓡 3) (n := ∞)
          (U := U)).mdifferentiableAt (by simp)) ((hq k).mdifferentiableAt (x := p) (by simp))
        rw [Manifold.mfderiv_opens_subtype_val] at h
        exact fun v w hvw => D.immersion_q k p.1 p.2 (mem_closedBall_zero_iff.1 hp.2)
          ((DFunLike.congr_fun h v).symm.trans (hvw.trans (DFunLike.congr_fun h w)))
    have h := Measure.map_mono hC T.measurePreserving_val.measurable
    rw [Measure.map_map T.measurePreserving_val.measurable (hr k).continuous.measurable,
      Measure.map_smul, T.measurePreserving_val.map_eq] at h
    exact ⟨C, h⟩
  choose C hC using hvol
  -- the integrand
  have hint (k : Fin D.l) : ∃ B : ℝ, ∀ p ∈ K, ∀ v, ‖v‖ ≤ 1 →
      |timeCut δ p.1 * D.μ p.2| * ‖weightFun D.h k v‖ *
        ∑ c, |loopSpeed e (q k) c p| ≤ B := by
    have h1 := (contDiff_weightFun D.contDiff_h k).continuous
    have h2 := (contDiff_timeCut δ).continuous
    have h3 := D.contDiff_μ.continuous
    have h4 (c : Fin 3) := (contDiff_loopSpeed e (hq k) c).continuous
    obtain ⟨B, hB⟩ := (hK.prod (isCompact_closedBall 0 1)).exists_bound_of_continuousOn
      (f := fun z : (ℝ × EuclideanSpace ℝ (Fin 2)) ×
        ((ℍ[ℝ] × ℍ[ℝ]) × (Fin D.l → ℍ[ℝ] × ℍ[ℝ])) =>
        |timeCut δ z.1.1 * D.μ z.1.2| *
          ‖weightFun D.h k z.2‖ *
            ∑ c, |loopSpeed e (q k) c z.1|) (by fun_prop)
    exact ⟨B, fun p hp v hv => (le_abs_self _).trans
      (hB (p, v) ⟨hp, mem_closedBall_zero_iff.2 hv⟩)⟩
  choose B hB using hint
  refine ⟨∑ k, |B k| * C k, by positivity, fun {A b β} hA hb hβ hβ0 hbβ => ?_⟩
  rw [(hasDerivAt_eval_eq_integral e D hδ (min_le_right _ _)
    (fun j j' τ y hτ => hbase j j' τ y (hτ.trans hδη)) le_rfl hA hb).deriv, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hβq : Continuous fun p => β (q k p).1.1 := hβ.comp (continuous_subtype_val.comp
    (hr k).continuous)
  have hβi : Integrable β T.volume := hβ.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : ∫ p in K, β (q k p).1.1 ≤ C k * ∫ x, β x ∂T.volume := by
    rw [← integral_map (φ := fun p => (q k p).1.1) (f := β)
      (continuous_subtype_val.comp (hr k).continuous).aemeasurable hβ.aestronglyMeasurable]
    refine (integral_mono_measure (hC k) (.of_forall hβ0)
      (hβi.smul_measure ENNReal.coe_ne_top)).trans_eq ?_
    rw [integral_smul_measure]
    simp
  rw [mul_assoc, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (g := K.indicator fun p => |B k| * β (q k p).1.1) ?_
    (.of_forall fun p => ?_)).trans ?_
  · exact (integrable_indicator_iff hK.measurableSet).2
      ((hβq.const_mul |B k|).continuousOn.integrableOn_compact hK)
  · by_cases hp : p ∈ K
    · have h2 (k : Fin D.l) (p : ℝ × EuclideanSpace ℝ (Fin 2)) :=
        (LinearTransport.norm_fromBase (L := 2 * Real.pi)
          (contDiff_loopPullback e (hq k) hA)
          (re_loopPullback e hA) p).le
      have h3 := hB k p hp (loopArg e (2 * Real.pi) q k A p)
        (norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨h2 _ _, h2 _ _⟩,
          (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => norm_prod_le_iff.2 ⟨h2 _ _, h2 _ _⟩⟩)
      have h4 : ‖loopPullback e (q k) b p‖ ≤
          (∑ c, |loopSpeed e (q k) c p|) * β (q k p).1.1 := by
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hbβ c _) (abs_nonneg _)
      rw [indicator_of_mem hp, norm_mul, Real.norm_eq_abs]
      calc _ ≤ |timeCut δ p.1 * D.μ p.2| *
            (‖weightFun D.h k
              (loopArg e (2 * Real.pi) q k A p)‖ *
                ((∑ c, |loopSpeed e (q k) c p|) * β (q k p).1.1)) := by
            gcongr
            exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
        _ = |timeCut δ p.1 * D.μ p.2| *
            ‖weightFun D.h k
              (loopArg e (2 * Real.pi) q k A p)‖ *
                (∑ c, |loopSpeed e (q k) c p|) * β (q k p).1.1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (h3.trans (le_abs_self _)) (hβ0 _)
    · rw [indicator_of_notMem hp, norm_le_zero_iff]
      obtain ⟨r, hr1, hμ⟩ := D.support_μ
      rcases not_and_or.1 hp with h | h
      · rw [timeCut_eq_zero hδ h, zero_mul, zero_mul]
      · rw [hμ p.2 (hr1.le.trans (not_le.1 (mt mem_closedBall_zero_iff.2 h)).le), mul_zero,
          zero_mul]
  · rw [integral_indicator hK.measurableSet, integral_const_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

namespace TwinBundle

/-- **Perturbations** are the functions of smooth slice terms. -/
theorem exists_isTerm [T2Space X] (Y : TwinBundle T e R)
    (π : List (ℝ × TwinData {y : U | y.1.1 ∈ R})) : ∃ S, Y.IsTerm π S := by
  induction π with
  | nil => exact ⟨0, SliceTerm.isSmoothTerm_ofField .zero, fun _ => rfl⟩
  | cons t π ih =>
    obtain ⟨S, hS, h⟩ := Y.trivialization.exists_sliceTerm
      (t.2.cylinder fun k => Y.sign fun τ => t.2.tori.q (t.2.pair (k, 1)) τ 0)
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨t.1 • S + Q, SliceTerm.isSmoothTerm_ofField
      ((SliceTerm.isSmoothTerm_ofField (hS.1.smul t.1)).add hQ.isSmoothTerm), fun ha => ?_⟩
    rw [SliceTerm.add_function, SliceTerm.smul_function, h _ ha, hQ.function_eq ha]
    exact (List.sum_cons ..).symm

/-- **The gradients** of a cylinder function on all bundles have a common bound. -/
theorem exists_norm_toFun_le [T2Space X] (D : TwinData {y : U | y.1.1 ∈ R}) :
    ∃ C : ℝ, ∀ (Y : TwinBundle T e R) (S : SliceTerm Y.bundle), Y.IsTerm [(1, D)] S →
      ∀ a, Y.bundle.IsConnection a → ∀ x, ‖S.toFun a x‖ ≤ C := by
  choose C hC0 hC using fun ε : Fin D.l → ({1, -1} : Set ℝ) =>
    exists_abs_deriv_eval_le T e (D.cylinder fun k => ε k)
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  refine ⟨B, fun Y S hS a ha => ?_⟩
  let ε (k : Fin D.l) : ({1, -1} : Set ℝ) :=
    ⟨Y.sign fun τ => D.tori.q (D.pair (k, 1)) τ 0, Y.isSign.eq_one_or _⟩
  refine (S.isConnection ha).norm_le_of_integral_inner_le
    ((hC0 ε).trans (hB (mem_range_self ε))) fun b hb => ?_
  have h1 := S.hasDerivAt_function 0 (ha.line hb)
  have h2 (x : X) : _root_.deriv (fun s : ℝ => (a + s • b) x) 0 = b x :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (b x)).const_add (a x)).deriv.trans (one_smul ℝ _)
  simp only [h2, zero_smul, add_zero] at h1
  have h3 (s : ℝ) : S.function (a + s • b) = (D.cylinder fun k => ε k).eval e
      (Y.trivialization.connection a + s • Y.trivialization.form b) := by
    rw [hS.function_eq ((ha.line hb).isConnection s), eval,
      Y.trivialization.connection_add_smul]
    simp [TwinData.eval, ε]
  simp only [h3] at h1
  rw [← h1.deriv]
  have h4 := hC ε (Y.trivialization.isConnection_connection ha)
    (Y.trivialization.isConnection_form hb) hb.1.continuous_norm (fun _ => norm_nonneg _)
      (Y.trivialization.norm_form_le)
  exact (le_abs_self _).trans (h4.trans (mul_le_mul_of_nonneg_right (hB (mem_range_self ε))
    (integral_nonneg fun _ => norm_nonneg _)))

variable {Y : TwinBundle T e R} {π : List (ℝ × TwinData {y : U | y.1.1 ∈ R})}
  {S S' : SliceTerm Y.bundle} {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The gradient depends only on the function. -/
theorem IsTerm.toFun_eq (hS : Y.IsTerm π S) (hS' : Y.IsTerm π S') (ha : Y.bundle.IsConnection a) :
    S.toFun a = S'.toFun a := by
  simpa using SliceTerm.toFun_eq_add_sum (c := 0) (R := fun _ : Fin 0 => S') (fun b hb => by
    simp [hS.function_eq hb, hS'.function_eq hb]) ha

/-- **Longer perturbations.** -/
theorem IsTerm.add_combination (hS : Y.IsTerm π S) {n : ℕ}
    {D : Fin n → TwinData {y : U | y.1.1 ∈ R}} {Q : Fin n → SliceTerm Y.bundle}
    (hQ : ∀ j, Y.IsTerm [(1, D j)] (Q j)) (c : Fin n → ℝ) :
    Y.IsTerm (π ++ List.ofFn fun j => (c j, D j)) (S + SliceTerm.combination Q c) where
  isSmoothTerm := SliceTerm.isSmoothTerm_ofField
    (hS.isSmoothTerm.add (SliceTerm.isSmoothTerm_combination c fun j => (hQ j).isSmoothTerm))
  function_eq ha := by
    rw [SliceTerm.add_function, SliceTerm.combination_function, hS.function_eq ha, eval, eval,
      List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn]
    simp [fun j => (hQ j).function_eq ha, eval]

end TwinBundle

end FurtherProofs.Orbifold
