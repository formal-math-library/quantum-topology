/-
The energy of solutions with given limits at cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.BoundedEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FiniteEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.CurvatureForm

/-!
# Solutions with given limits have finite energy

A connection with given limits at the ends of a four-manifold has finite energy if it solves the
equation of anti-self-duality with the slice terms far out.  So the finiteness of the energy is no
condition on the solutions which are counted.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.End.IsSolutionAfter e A R`: from the time `R` on
  the connection `A` solves the equation of the end `e`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.End.exists_isSolutionOn`: solutions on an end are
  solutions on the cylinder.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.lintegral_endDensity_lt_top`: the energy.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.hasBoundedEnergy`: the energy between two
  times.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {A A₀ : M → FormSpace}

namespace QuaternionBundle.End

variable (e : F.End J) {u : M → ℍ[ℝ]} {R R₀ r : ℝ}

/-- From the time `R` on the connection `A` solves the equation of the end. -/
def IsSolutionAfter (A : M → FormSpace) (R : ℝ) : Prop :=
  ∀ t y, R < e.toEnd.sign * t → ∀ i : Fin 3,
    F.selfDualCurvature A i (e.toEnd.map (t, y)) + e.term.toFun (e.slice A t) y i = 0

variable {e}

/-- Solutions of an equation whose term is that of the slices far out. -/
theorem IsSliceTermAfter.isSolutionAfter {Q : (M → FormSpace) → M → FormSpace}
    (h : e.IsSliceTermAfter Q R) (hA : F.IsSolution Q A) : e.IsSolutionAfter A R :=
  fun t y ht i => by
    rw [← hA.selfDualCurvature_add i (e.toEnd.map (t, y)), h A hA.isConnection t y ht]
    rfl

variable [BoundarylessManifold I M] [J.Boundaryless]

/-- Transforms of solutions are solutions. -/
theorem IsSolutionAfter.gaugeTransform (h : e.IsSolutionAfter A R) (hR : 0 ≤ R)
    (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup) :
    e.IsSolutionAfter (F.gaugeTransform u A) R := fun t y ht i => by
  have ht' := hR.trans_lt ht
  rw [e.slice_gaugeTransform hu.1 A ht', selfDualCurvature_gaugeTransform (hA.1.isDiffAt _)
    (hu.1.isSmoothAt _) (ne_zero_of_mem_gaugeGroup hu _), e.term.toFun_gaugeTransform
      (e.isConnection_slice hA ht') (e.slice_mem_gaugeGroup hu ht'), ← add_mul, ← mul_add,
    h t y ht, mul_zero, zero_mul]

variable (e) in
/-- **Solutions on a part of an end as solutions on the cylinder.** -/
theorem exists_isSolutionOn (hA : F.IsConnection A) (h0 : 0 < r) {s : Set ℝ}
    (hs : ∀ t ∈ s, r ≤ e.toEnd.sign * t) (h : ∀ t ∈ s, ∀ y, ∀ i : Fin 3,
      F.selfDualCurvature A i (e.toEnd.map (t, y)) + e.term.toFun (e.slice A t) y i = 0) :
    ∃ D, e.term.IsSolutionOn s D ∧
      ∀ p : ℝ × e.toEnd.Slice, r ≤ e.toEnd.sign * p.1 → D =ᶠ[𝓝 p] A ∘ e.toEnd.map := by
  obtain ⟨D, hD, hDA⟩ := exists_isConnection_cylinder e.isIdentification
    (O := {t | 0 < e.toEnd.sign * t})
    (Set.ext fun p => (e.toEnd.mem_source_map p).trans (by simp)) hA
    (isClosed_le continuous_const (continuous_const.mul continuous_id))
    fun t (ht : r ≤ e.toEnd.sign * t) => h0.trans_le ht
  refine ⟨D, ⟨hD, fun t ht y i => ?_⟩, hDA⟩
  have h1 : timeSlice D t = e.slice A t := funext fun y => by
    rw [timeSlice, (hDA (t, y) (hs t ht)).eq_of_nhds]
    rfl
  have h2 : e.bundle.cylinder.selfDualCurvature D i (t, y) =
      F.selfDualCurvature A i (e.toEnd.map (t, y)) := by
    rw [← selfDualCurvature_comp (F' := e.bundle.cylinder) e.isIdentification
      ((e.toEnd.mem_source_map (t, y)).2 (h0.trans_le (hs t ht))) (hA.1.isDiffAt _)]
    simp only [selfDualCurvature, curvature_congr (hDA (t, y) (hs t ht))]
  rw [h1, h2, h t ht y]

/-- **Solutions on an end as solutions on the cylinder.** -/
theorem IsSolutionAfter.exists_isSolutionOn (h : e.IsSolutionAfter A R) (hA : F.IsConnection A)
    (hr : R < r) (h0 : 0 < r) : ∃ D, e.term.IsSolutionOn {t | r ≤ e.toEnd.sign * t} D ∧
      ∀ p : ℝ × e.toEnd.Slice, r ≤ e.toEnd.sign * p.1 → D =ᶠ[𝓝 p] A ∘ e.toEnd.map :=
  e.exists_isSolutionOn hA h0 (fun _ ht => ht) fun t ht y => h t y (hr.trans_le ht)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {x : e.term.CriticalClass}

/-- **Solutions with a limit at an end** are near it on the cylinder, in a gauge of the whole
manifold. -/
theorem IsSolutionAfter.exists_hasLimit (h : e.IsSolutionAfter A R) (hA : F.IsConnection A)
    (hn : F.InClass A₀ A) (hx : e.IsConstantAfter A₀ x R₀) (hR : R < r) (hR₀ : R₀ < r)
    (h0 : 0 < r) : ∃ u ∈ F.gaugeGroup, ∃ D B, (⟦B⟧ : e.term.CriticalClass) = x ∧
      e.term.HasLimit e.toEnd.sign r D B.1 ∧ ∀ p : ℝ × e.toEnd.Slice, r ≤ e.toEnd.sign * p.1 →
        D =ᶠ[𝓝 p] F.gaugeTransform u A ∘ e.toEnd.map := by
  obtain ⟨u, hu, hn⟩ := hn
  obtain ⟨B, hBx, hB⟩ := hx
  obtain ⟨D, hD, hDA⟩ := IsSolutionAfter.exists_isSolutionOn (r := r) (R := max R 0)
    (IsSolutionAfter.gaugeTransform (R := max R 0)
      (fun t y ht => h t y ((le_max_left _ _).trans_lt ht)) (le_max_right _ _) hA hu)
    (hA.gaugeTransform hu) (max_lt hR h0) h0
  have h1 (t : ℝ) (y : e.toEnd.Slice) (ht : r ≤ e.toEnd.sign * t) :
      D (t, y) - pathForm (fun _ => B.1) (t, y) =
        F.gaugeTransform u A (e.toEnd.map (t, y)) - A₀ (e.toEnd.map (t, y)) := by
    rw [(hDA (t, y) ht).eq_of_nhds, hB t y (hR₀.trans_le ht)]
    rfl
  refine ⟨u, hu, D, B, hBx, ⟨hD, e.toEnd.sign_mul_self, B.2.1, hn.exists_norm_le.imp
    fun C hC t y ht => ?_, ?_⟩, hDA⟩
  · rw [h1 t y ht]
    exact hC _
  · have h2 : IntegrableOn (fun p => ‖D p - pathForm (fun _ => B.1) p‖ ^ 2)
        ({t | r ≤ e.toEnd.sign * t} ×ˢ univ) e.toEnd.frame.cylinder.volume := by
      refine ((e.isIdentification.memLp_indicator_comp hn.memLp_two).integrable_norm_pow
        two_ne_zero).integrableOn.congr_fun (fun p hp => ?_)
          ((isClosed_le continuous_const (continuous_const.mul continuous_id)).measurableSet.prod
            .univ)
      beta_reduce
      rw [indicator_of_mem ((e.toEnd.mem_source_map p).2 (h0.trans_le hp.1)), h1 p.1 p.2 hp.1,
        Function.comp_apply]
    rw [IntegrableOn, MetricFrame.volume_cylinder, ← Measure.prod_restrict, Measure.restrict_univ]
      at h2
    exact h2.integral_prod_left

/-- **Solutions with a limit at an end have finite energy there.** -/
theorem IsSolutionAfter.lintegral_lt_top (h : e.IsSolutionAfter A R) (hA : F.IsConnection A)
    (hn : F.InClass A₀ A) (hx : e.IsConstantAfter A₀ x R₀) (hR : R < r) (hR₀ : R₀ < r)
    (h0 : 0 < r) : ∫⁻ p in {t | r ≤ e.toEnd.sign * t} ×ˢ univ,
      ENNReal.ofReal (∑ i : Fin 3, ‖F.curvature A 0 i.succ (e.toEnd.map p)‖ ^ 2)
        ∂e.toEnd.frame.cylinder.volume < ⊤ := by
  obtain ⟨u, hu, D, B, -, hD, hDA⟩ := h.exists_hasLimit hA hn hx hR hR₀ h0
  refine (setLIntegral_congr_fun ((isClosed_le continuous_const
    (continuous_const.mul continuous_id)).measurableSet.prod .univ) fun p hp => ?_).trans_lt
      (hD.isConnection.lintegral_lt_top hD.integrableOn_sliceEnergy)
  simp only [curvature_congr (hDA p hp.1), curvature_comp (F' := e.bundle.cylinder)
    e.isIdentification ((e.toEnd.mem_source_map p).2 (h0.trans_le hp.1))
      ((hA.gaugeTransform hu).1.isDiffAt _), norm_curvature_gaugeTransform (hA.1.isDiffAt _)
        (hu.1.isSmoothAt _) (ne_zero_of_mem_gaugeGroup hu _)]

end QuaternionBundle.End

/-- The density of the energy on the ends is measurable. -/
theorem QuaternionBundle.measurable_endDensity [MeasurableSpace M] [BorelSpace M]
    [BoundarylessManifold I M] (hA : F.IsConnection A) {τ : M → ℝ}
    (hτ : Measurable τ) : Measurable (F.endDensity τ A) := by
  have h1 (i : Fin 3) : Measurable fun x => ‖F.curvature A 0 i.succ x‖ ^ 2 :=
    (((PiLp.continuous_apply 2 _ i.succ).comp_stronglyMeasurable
      ((PiLp.continuous_apply 2 _ 0).comp_stronglyMeasurable
        (isSmooth_curvatureForm hA.1).stronglyMeasurable)).norm.measurable).pow_const 2
  exact ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_lt measurable_const hτ)
    (Finset.measurable_sum _ fun i _ => h1 i) (continuous_energyDensity hA).measurable)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [J.Boundaryless] {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {x : ∀ k, (N k).CriticalClass}

/-- **Solutions with given limits have finite energy.** -/
theorem QuaternionBundle.Ends.lintegral_endDensity_lt_top (hA : F.IsConnection A)
    (hx : A ∈ W.withLimits x) (h : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A R) :
    ∫⁻ p, F.endDensity W.time A p ∂T.volume < ⊤ := by
  have := Fintype.ofFinite κ
  obtain ⟨A₀, R₀, -, hn, hx⟩ := hx
  choose R hR using h
  obtain ⟨r, hr⟩ := (finite_range R).bddAbove
  set s := max (max r R₀) 0 + 1
  have hs := le_max_left (max r R₀) 0
  have hτ := W.isEndSystem.contMDiff.continuous
  have hf := measurable_endDensity hA hτ.measurable
  rw [← lintegral_add_compl _ (measurableSet_le hτ.measurable (measurable_const (a := s)))]
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · refine (lintegral_mono fun p => (F.isEnergyPart_endDensity W.time).le A p).trans_lt ?_
    exact ((continuous_energyDensity hA).continuousOn.integrableOn_compact
      (W.isEndSystem.isCompact_le s)).lintegral_lt_top
  · have hm : MeasurableSet {p | W.time p ≤ s}ᶜ :=
      (measurableSet_le hτ.measurable measurable_const).compl
    have h1 : {p | W.time p ≤ s}ᶜ ⊆ ⋃ k, {p | W.time p ≤ s}ᶜ ∩ (W.toEnd k).toEnd.map.target :=
      fun p hp => by
        have h0 : 0 < W.time p := by
          linarith [not_le.1 (show ¬W.time p ≤ s from hp), le_max_right (max r R₀) 0]
        obtain ⟨k, q, hq, rfl⟩ := W.isEndSystem.exists_map_eq h0
        exact mem_iUnion.2 ⟨k, hp, (W.toEnd k).toEnd.map.map_source hq⟩
    refine ((lintegral_mono_set h1).trans (lintegral_iUnion_le _ _)).trans_lt ?_
    rw [tsum_fintype]
    refine ENNReal.sum_lt_top.2 fun k _ => ?_
    set e := W.toEnd k
    have h2 := (hR k).lintegral_lt_top (r := s) hA hn (hx k)
      (by linarith [hr (mem_range_self k), le_max_left r R₀]) (by linarith [le_max_right r R₀])
      (by linarith [le_max_right (max r R₀) 0])
    rw [← setLIntegral_indicator hm, ← e.toEnd.isIdentification.lintegral_comp
      (hf.indicator hm).aemeasurable]
    refine lt_of_le_of_lt ?_ h2
    rw [← lintegral_indicator e.toEnd.map.open_source.measurableSet, ← lintegral_indicator]
    · refine lintegral_mono fun p => indicator_apply_le' (fun hp => ?_) fun _ => zero_le
      refine indicator_apply_le' (fun hp' => ?_) fun _ => zero_le
      have h3 : W.time (e.toEnd.map p) = e.toEnd.sign * p.1 := W.isEndSystem.apply_map k p hp
      have h4 : s < e.toEnd.sign * p.1 := h3 ▸ not_le.1 hp'
      rw [indicator_of_mem (show p ∈ {t | s ≤ e.toEnd.sign * t} ×ˢ univ from ⟨h4.le, mem_univ _⟩),
        endDensity, if_pos (h3 ▸ by linarith [le_max_right (max r R₀) 0])]
    · exact (isClosed_le continuous_const
        (continuous_const.mul continuous_id)).measurableSet.prod .univ

/-- The energy of solutions with given limits between two times is bounded. -/
theorem QuaternionBundle.Ends.hasBoundedEnergy (hA : F.IsConnection A) (hx : A ∈ W.withLimits x)
    (h : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A R) : F.HasBoundedEnergy W.time A := by
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_volume_Icc_le
  have hE := (lintegral_endDensity_lt_top hA hx h).ne
  choose R hR using h
  obtain ⟨r, hr⟩ := (finite_range R).bddAbove
  obtain ⟨b, hb⟩ := (finite_range fun k => (N k).term.bound).bddAbove
  have key (x : M) (h0 : 0 < W.time x) (hx : r < W.time x) :
      ENNReal.ofReal (∑ i, ‖F.selfDualCurvature A i x‖ ^ 2) ≤ (b : ℝ≥0∞) ^ 2 := by
    obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq h0
    rw [W.isEndSystem.apply_map k _ hp] at hx
    have h1 (i : Fin 3) : ‖F.selfDualCurvature A i ((W.toEnd k).toEnd.map (t, y))‖ =
        ‖(N k).term.toFun ((W.toEnd k).slice A t) y i‖ := by
      rw [eq_neg_of_add_eq_zero_left (hR k t y ((hr (mem_range_self k)).trans_lt hx) i), norm_neg]
      rfl
    have h2 := (N k).term.enorm_le y ((W.toEnd k).isConnection_slice hA
      (((W.toEnd k).toEnd.mem_source_map _).1 hp))
    change ENNReal.ofReal (∑ i, ‖F.selfDualCurvature A i ((W.toEnd k).toEnd.map (t, y))‖ ^ 2) ≤ _
    rw [Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (h1 i), ← PiLp.norm_sq_eq_of_L2,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact pow_le_pow_left' (h2.trans (ENNReal.coe_le_coe.2 (hb (mem_range_self k)))) 2
  set K : ℝ≥0∞ := 3 * ∫⁻ x, F.endDensity W.time A x ∂T.volume + 2 * (b ^ 2 * C)
  have hK : K ≠ ⊤ := by finiteness
  refine ⟨K.toReal, ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max r 0)
  filter_upwards [eventually_ge_atTop m] with n hn
  have hn' (x : M) (hx : W.time x ∈ Icc (n : ℝ) (n + 1)) : 0 < W.time x ∧ r < W.time x := by
    have h1 := hm.trans_le ((Nat.cast_le.2 hn).trans hx.1)
    exact ⟨(le_max_right _ _).trans_lt h1, (le_max_left _ _).trans_lt h1⟩
  have hS : MeasurableSet {x | W.time x ∈ Icc (n : ℝ) (n + 1)} :=
    W.isEndSystem.contMDiff.continuous.measurable measurableSet_Icc
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (F.energyDensity_nonneg A))
    (continuous_energyDensity hA).aestronglyMeasurable]
  refine ENNReal.toReal_mono hK ((setLIntegral_mono' (g := fun x => 3 * F.endDensity W.time A x +
    2 * (b : ℝ≥0∞) ^ 2) hS fun x hx => (F.energyDensity_le W.time A x).trans ?_).trans ?_)
  · gcongr
    exact key x (hn' x hx).1 (hn' x hx).2
  · rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by finiteness),
      setLIntegral_const, mul_assoc]
    refine add_le_add (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _))
      (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_))
    refine (measure_mono fun x hx => ?_).trans ((hC n (n + 1)).trans_eq (by simp))
    exact ⟨(hn' x hx).1, hx⟩

end FurtherProofs.InstantonKnot
