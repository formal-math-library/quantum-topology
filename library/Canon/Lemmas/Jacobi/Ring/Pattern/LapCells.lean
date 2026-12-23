/-
The integral of a clustered pattern over increasing parameters, lap by lap.
-/
import Canon.Lemmas.Jacobi.Ring.Pattern.LapChart

/-!
# The cells of the laps

Over increasing parameters the limit domain of a pattern is, up to a null set, the disjoint union of
the cells of the laps that fit it: the parameters of the anchors on given laps and the legs in
their order.  In the coordinates on the lines a cell is given by parameters in one period and the
order of the laps, parameters and heights, so the integral of a clustered pattern is the sum over
the laps of the integrals of the form on the lines.

## Main definitions

* `Jacobi.ThinRing.Pattern.lapCell`, `Jacobi.ThinRing.Pattern.lineDomain`

## Main results

* `Jacobi.ThinRing.Pattern.setIntegral_lapCell`
* `Jacobi.ThinRing.Pattern.setIntegral_sorted_eq_sum`
* `Jacobi.ThinRing.Pattern.integrableOn_lineDensity`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace Jacobi.ThinRing.Pattern

open Convergence (Config)

variable {R : RingData} {t s : ℕ} (P : Pattern t s R.laps) (col : Fin s → Fin R.laps)

/-- The coordinates with increasing parameters and the anchors on given laps. -/
def lapCell : Set (Config t s) :=
  {y | (∀ a b, a < b → P.LimitBefore y a b) ∧ ∀ a, P.IsAnchor (Sum.inr a) →
    y.1 a ∈ Ioo (2 * Real.pi * (col a : ℕ) / R.laps) (2 * Real.pi * ((col a : ℕ) + 1) / R.laps)}

/-- The coordinates on the lines of a cell: the anchors in one period and the legs in the order of
laps, parameters and heights. -/
def lineDomain : Set (Config t s) :=
  {z | (∀ a, P.IsAnchor (Sum.inr a) → z.1 a ∈ Ioo 0 (2 * Real.pi)) ∧
    ∀ a b, a < b → col a < col b ∨ col a = col b ∧ (P.anchorParam z a < P.anchorParam z b ∨
      P.anchorParam z a = P.anchorParam z b ∧ P.offset z a < P.offset z b)}

/-- The coordinates on the lines from those of the pattern. -/
def lapChartInv (y : Config t s) : Config t s :=
  (fun l => if P.IsAnchor (Sum.inr l) then y.1 l * R.laps - 2 * Real.pi * (col l : ℕ)
    else y.1 l * R.laps,
  fun i => if P.IsAnchor (Sum.inl i) then y.2 i
    else y.2 i + P.anchorLine col
      (fun l => y.1 l * R.laps - 2 * Real.pi * (col l : ℕ), y.2) (Sum.inl i))

variable {P col}

theorem lapChart_lapChartInv (hP : P.Valid) (y : Config t s) :
    P.lapChart col (P.lapChartInv col y) = y := by
  have hn : (R.laps : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.laps_pos.ne'
  refine Prod.ext (funext fun l => ?_) (funext fun i => ?_)
  · by_cases h : P.IsAnchor (Sum.inr l) <;> simp [lapChart, lapChartInv, h, hn]
  · by_cases h : P.IsAnchor (Sum.inl i)
    · simp [lapChart, lapChartInv, h]
    · simp only [lapChart, lapChartInv, if_neg h, anchorLine]
      have ha := isAnchor_anchor hP (Sum.inl i)
      cases hv : P.anchor (Sum.inl i) with
      | inl j => simp
      | inr a => rw [hv] at ha; simp [ha]

theorem lapChartInv_lapChart (hP : P.Valid) (z : Config t s) :
    P.lapChartInv col (P.lapChart col z) = z := by
  have hn : (R.laps : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.laps_pos.ne'
  refine Prod.ext (funext fun l => ?_) (funext fun i => ?_)
  · by_cases h : P.IsAnchor (Sum.inr l) <;> simp [lapChart, lapChartInv, h, hn]
  · by_cases h : P.IsAnchor (Sum.inl i)
    · simp [lapChart, lapChartInv, h]
    · simp only [lapChart, lapChartInv, if_neg h, anchorLine]
      have ha := isAnchor_anchor hP (Sum.inl i)
      cases hv : P.anchor (Sum.inl i) with
      | inl j => simp
      | inr a => rw [hv] at ha; simp [ha, hn]

/-- The parameter of a leg at distance zero. -/
theorem param_lapChart (hP : P.Valid) (hcol : P.Fits col) (z : Config t s) (l : Fin s) :
    P.param 0 (P.lapChart col z) l =
      (P.anchorParam z l + 2 * Real.pi * (col l : ℕ)) / R.laps := by
  have hn : (R.laps : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.laps_pos.ne'
  obtain ⟨a, ha⟩ := exists_anchor_leg hP l
  rw [param_eq hP, anchorParam_lapChart hP z ha, hcol l a ha,
    show P.anchorParam z l = z.1 a by simp [anchorParam, ha]]
  push_cast
  field_simp
  ring

theorem offset_lapChart (z : Config t s) (l : Fin s) :
    P.offset (P.lapChart col z) l = P.offset z l / R.laps := by
  unfold offset lapChart
  split_ifs with h <;> simp [h]

theorem lapChart_mem_lapCell_iff (hP : P.Valid) (hcol : P.Fits col) (z : Config t s) :
    P.lapChart col z ∈ P.lapCell col ↔ z ∈ P.lineDomain col := by
  have hn : (0 : ℝ) < R.laps := Nat.cast_pos.2 R.laps_pos
  have hπ := Real.pi_pos
  have hanchor : ∀ a, P.IsAnchor (Sum.inr a) →
      ((P.lapChart col z).1 a ∈
        Ioo (2 * Real.pi * (col a : ℕ) / R.laps) (2 * Real.pi * ((col a : ℕ) + 1) / R.laps) ↔
          z.1 a ∈ Ioo 0 (2 * Real.pi)) := fun a ha => by
    simp only [lapChart, if_pos ha, mem_Ioo, div_lt_div_iff_of_pos_right hn]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp only [lapCell, lineDomain, mem_ofPred_eq]
  rw [and_comm, forall₂_congr hanchor, and_congr_right_iff]
  intro hI
  have hu : ∀ l, P.anchorParam z l ∈ Ioo 0 (2 * Real.pi) := fun l => by
    obtain ⟨a, ha⟩ := exists_anchor_leg hP l
    simpa [anchorParam, ha] using hI a (ha ▸ hP.idem _)
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun _ => ?_
  simp only [LimitBefore, param_lapChart hP hcol, offset_lapChart,
    div_lt_div_iff_of_pos_right hn, div_left_inj' hn.ne']
  have ha := hu a
  have hb := hu b
  have hlt : ∀ {i j : Fin R.laps}, i < j → ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := fun h => by
    exact_mod_cast Fin.lt_def.1 h
  rcases lt_trichotomy (col a) (col b) with h | h | h
  · have := hlt h
    exact iff_of_true (Or.inl (by nlinarith [ha.1, ha.2, hb.1, hb.2])) (Or.inl h)
  · simp [h]
  · have := hlt h
    refine iff_of_false ?_ ?_
    · rintro (h' | ⟨h', -⟩) <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
    · rintro (h' | ⟨h', -⟩)
      exacts [h.not_gt h', h.ne' h']

/-- A coordinate with a given value is a null set. -/
theorem volume_coord_eq (a : Fin s) (c : ℝ) : volume {y : Config t s | y.1 a = c} = 0 :=
  volume_eq_zero_of_line (isClosed_eq (differentiable_fst_apply a).continuous continuous_const)
    (legDirection a) fun y => Subsingleton.countable fun r hr r' hr' => by
      simp [legDirection] at hr hr'
      linarith

/-- Almost all coordinates have the anchors at different points and off the ends of the laps, and
the vertices of a cluster at different points. -/
theorem ae_distinct (hP : P.Valid) : ∀ᵐ y : Config t s,
    (∀ v w, v ≠ w → if P.anchor v = P.anchor w then P.shape 0 y v ≠ P.shape 0 y w
      else basePoint R 0 y (P.anchor v) ≠ basePoint R 0 y (P.anchor w)) ∧
    ∀ (a : Fin s) (k : ℕ), y.1 a ≠ 2 * Real.pi * k / R.laps := by
  refine (ae_all_iff.2 fun v => ae_all_iff.2 fun w => ?_).and
    (ae_all_iff.2 fun a => ae_all_iff.2 fun k => ?_)
  · by_cases hvw : v = w
    · exact ae_of_all _ fun y h => absurd hvw h
    · by_cases e : P.anchor v = P.anchor w
      · simp only [if_pos e]
        rw [ae_iff]
        simpa [hvw] using volume_shape_eq hP hvw e
      · simp only [if_neg e]
        rw [ae_iff]
        simpa [hvw] using volume_basePoint_eq (R := R) e
  · rw [ae_iff]
    simpa using volume_coord_eq (t := t) a (2 * Real.pi * k / R.laps)

theorem measurableSet_lineDomain : MeasurableSet (P.lineDomain col) := by
  have hu : ∀ l, Measurable fun z : Config t s => P.anchorParam z l := fun l =>
    ((contDiff_anchorParam P l).continuous.comp
      ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)).measurable
  have ho : ∀ l, Measurable fun z : Config t s => P.offset z l := fun l => by
    unfold offset
    split_ifs
    · exact measurable_const
    · exact (measurable_pi_apply l).comp measurable_fst
  refine MeasurableSet.inter ?_ ?_
  · show MeasurableSet {z : Config t s | ∀ a, P.IsAnchor (Sum.inr a) →
      z.1 a ∈ Ioo 0 (2 * Real.pi)}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ =>
      ((measurable_pi_apply a).comp measurable_fst) measurableSet_Ioo
  · show MeasurableSet {z : Config t s | ∀ a b, a < b → col a < col b ∨ col a = col b ∧
      (P.anchorParam z a < P.anchorParam z b ∨
        P.anchorParam z a = P.anchorParam z b ∧ P.offset z a < P.offset z b)}
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      MeasurableSet.iInter fun _ => ?_
    rw [ofPred_or, ofPred_and, ofPred_or, ofPred_and]
    exact (MeasurableSet.const _).union ((MeasurableSet.const _).inter
      ((measurableSet_lt (hu a) (hu b)).union
        ((measurableSet_eq_fun (hu a) (hu b)).inter (measurableSet_lt (ho a) (ho b)))))

theorem lapChart_image_lineDomain (hP : P.Valid) (hcol : P.Fits col) :
    P.lapChart col '' P.lineDomain col = P.lapCell col := by
  ext y
  refine ⟨?_, fun hy => ⟨P.lapChartInv col y, ?_, lapChart_lapChartInv hP y⟩⟩
  · rintro ⟨z, hz, rfl⟩
    exact (lapChart_mem_lapCell_iff hP hcol z).2 hz
  · rw [← lapChart_mem_lapCell_iff hP hcol, lapChart_lapChartInv hP]
    exact hy

/-- **The integral over a cell.** -/
theorem setIntegral_lapCell (hP : P.Valid) (hcol : P.Fits col) {D : Diagram (Fin t) (Fin s)}
    (hD : D.IsLoopFree) (hA : P.Clustered D) :
    ∫ y in P.lapCell col, P.density D 0 y = ∫ z in P.lineDomain col, P.lineDensity col D z := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Config t s)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [← lapChart_image_lineDomain hP hcol, integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_lineDomain
    (fun z _ => (differentiable_lapChart (P := P) (col := col) z).hasFDerivAt.hasFDerivWithinAt)
    (fun z _ z' _ h => by rw [← lapChartInv_lapChart hP z, h, lapChartInv_lapChart hP z'])]
  refine setIntegral_congr_fun measurableSet_lineDomain fun z _ => ?_
  simp only [smul_eq_mul, det_fderiv_lapChart hP z, ← density_lapChart hP hcol hD hA z]
  rw [abs_of_nonneg (by positivity)]

/-- A cell is in the limit domain up to a null set. -/
theorem lapCell_ae_le (hP : P.Valid) (hcol : P.Fits col) :
    P.lapCell col ≤ᵐ[volume] (P.limitDomain ∩
      {y | (List.finRange s).Pairwise (P.LimitBefore y)} : Set (Config t s)) := by
  filter_upwards [ae_distinct hP] with y hy hc
  have hz : P.lapChartInv col y ∈ P.lineDomain col := by
    rw [← lapChart_mem_lapCell_iff hP hcol, lapChart_lapChartInv hP]
    exact hc
  have hord : (List.finRange s).Pairwise (P.LimitBefore y) :=
    (List.pairwise_lt_finRange s).imp fun h => hc.1 _ _ h
  refine ⟨⟨fun l => ?_, ⟨_, List.IsRotated.refl _, hord⟩, hy.1⟩, hord⟩
  have hu : P.anchorParam (P.lapChartInv col y) l ∈ Ioo 0 (2 * Real.pi) := by
    obtain ⟨a, ha⟩ := exists_anchor_leg hP l
    simpa [anchorParam, ha] using hz.1 a (ha ▸ hP.idem _)
  have hn : (0 : ℝ) < R.laps := Nat.cast_pos.2 R.laps_pos
  have hk : ((col l : ℕ) : ℝ) + 1 ≤ R.laps := by exact_mod_cast (col l).isLt
  rw [← lapChart_lapChartInv (col := col) hP y, param_lapChart hP hcol, mem_Ioo,
    lt_div_iff₀ hn, div_lt_iff₀ hn, zero_mul]
  have hk0 : (0 : ℝ) ≤ 2 * Real.pi * (col l : ℕ) := by positivity
  constructor <;> nlinarith [hu.1, hu.2, Real.pi_pos]

open Classical in
/-- **The sum over the laps.**  Over increasing parameters the integral of a clustered pattern is
the sum over the laps that fit it of the integrals on the lines. -/
theorem setIntegral_sorted_eq_sum (hP : P.Valid) {D : Diagram (Fin t) (Fin s)}
    (hD : D.IsLoopFree) (hA : P.Clustered D) :
    ∫ y in P.limitDomain ∩ {y | (List.finRange s).Pairwise (P.LimitBefore y)}, P.density D 0 y =
      ∑ k ∈ Finset.univ.filter fun k : Fin s → Fin R.laps => P.Fits k,
        ∫ z in P.lineDomain k, P.lineDensity k D z := by
  set S := P.limitDomain ∩ {y | (List.finRange s).Pairwise (P.LimitBefore y)}
  set U := ⋃ k ∈ Finset.univ.filter (fun k : Fin s → Fin R.laps => P.Fits k), P.lapCell k with hU
  have hn : (0 : ℝ) < R.laps := Nat.cast_pos.2 R.laps_pos
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hm : ∀ k : Fin s → Fin R.laps, P.Fits k → MeasurableSet (P.lapCell k) := fun k hk => by
    have e : P.lapCell k = P.lapChartInv k ⁻¹' P.lineDomain k := ext fun y => by
      rw [mem_preimage, ← lapChart_mem_lapCell_iff hP hk, lapChart_lapChartInv hP]
    have hc : Measurable (P.lapChartInv k) := by
      have hfst : ∀ l, Continuous fun y : Config t s => y.1 l := fun l =>
        (differentiable_fst_apply l).continuous
      refine (Continuous.prodMk (continuous_pi fun l => ?_) (continuous_pi fun i => ?_)).measurable
      · split_ifs
        · exact ((hfst l).mul continuous_const).sub continuous_const
        · exact (hfst l).mul continuous_const
      · split_ifs
        · exact (differentiable_snd_apply i).continuous
        · refine (differentiable_snd_apply i).continuous.add
            ((differentiable_anchorLine (Sum.inl i)).continuous.comp
              (Continuous.prodMk (continuous_pi fun l => ?_) continuous_snd))
          exact ((hfst l).mul continuous_const).sub continuous_const
    rw [e]
    exact hc measurableSet_lineDomain
  have hSU : S =ᵐ[volume] U := by
    refine EventuallyLE.antisymm ?_ ?_
    · filter_upwards [ae_distinct hP] with y hy hyS
      have hlap : ∀ l, ∃ k : Fin R.laps, P.param 0 y l * R.laps ∈
          Ico (2 * Real.pi * (k : ℕ)) (2 * Real.pi * ((k : ℕ) + 1)) := fun l => by
        have h := hyS.1.1 l
        set x := P.param 0 y l * R.laps / (2 * Real.pi) with hx
        have hx0 : 0 ≤ x := div_nonneg (mul_nonneg h.1.le hn.le) hπ.le
        have hxn : x < R.laps := by
          rw [hx, div_lt_iff₀ hπ, mul_comm (R.laps : ℝ)]
          exact mul_lt_mul_of_pos_right h.2 hn
        have e : 2 * Real.pi * x = P.param 0 y l * R.laps := mul_div_cancel₀ _ hπ.ne'
        refine ⟨⟨⌊x⌋₊, (Nat.floor_lt hx0).2 hxn⟩, ?_, ?_⟩
        · rw [← e]; exact mul_le_mul_of_nonneg_left (Nat.floor_le hx0) hπ.le
        · rw [← e]; exact mul_lt_mul_of_pos_left (Nat.lt_floor_add_one x) hπ
      choose k hk using hlap
      have hanch : ∀ a, P.IsAnchor (Sum.inr a) →
          y.1 a * R.laps ∈ Ioo (2 * Real.pi * (k a : ℕ)) (2 * Real.pi * ((k a : ℕ) + 1)) :=
        fun a ha => by
          have h := hk a
          rw [param, if_pos ha] at h
          refine ⟨lt_of_le_of_ne h.1 fun e => hy.2 a (k a) ?_, h.2⟩
          rw [eq_div_iff hn.ne', e]
      have hfit : P.Fits k := fun l a hla => by
        have ha : P.IsAnchor (Sum.inr a) := hla ▸ hP.idem _
        have h := hk l
        rw [param_eq hP, zero_mul, add_zero,
          show P.anchorParam y l = y.1 a by simp [anchorParam, hla]] at h
        have e : (y.1 a + (P.winding l : ℝ) * (2 * Real.pi / R.laps)) * R.laps =
            y.1 a * R.laps + 2 * Real.pi * P.winding l := by field_simp
        rw [e] at h
        obtain ⟨h1, h2⟩ := hanch a ha
        have h3 : ((k a : ℕ) : ℝ) + P.winding l < (k l : ℕ) + 1 :=
          lt_of_mul_lt_mul_left (by linarith [h.2] :
            2 * Real.pi * (((k a : ℕ) : ℝ) + P.winding l) < 2 * Real.pi * ((k l : ℕ) + 1)) hπ.le
        have h4 : ((k l : ℕ) : ℝ) < (k a : ℕ) + P.winding l + 1 :=
          lt_of_mul_lt_mul_left (by linarith [h.1] :
            2 * Real.pi * ((k l : ℕ) : ℝ) < 2 * Real.pi * ((k a : ℕ) + P.winding l + 1)) hπ.le
        have h3' : ((k a : ℕ) : ℤ) + P.winding l < (k l : ℕ) + 1 := by exact_mod_cast h3
        have h4' : ((k l : ℕ) : ℤ) < (k a : ℕ) + P.winding l + 1 := by exact_mod_cast h4
        omega
      refine mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hfit⟩, fun a b hab => ?_,
        fun a ha => ?_⟩
      · exact List.pairwise_iff_getElem.1 hyS.2 a b (by simp) (by simp) hab |> fun h => by
          simpa using h
      · rw [mem_Ioo, div_lt_iff₀ hn, lt_div_iff₀ hn]
        exact hanch a ha
    · rw [hU]
      filter_upwards [(ae_all_iff (ι := Fin s → Fin R.laps)).2 fun k => show
        ∀ᵐ y : Config t s, P.Fits k → y ∈ P.lapCell k → y ∈ S from
          if hk : P.Fits k then (lapCell_ae_le hP hk).mono fun y h _ => h
          else ae_of_all _ fun y h => absurd h hk] with y hy hyU
      obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hyU
      exact hy k (Finset.mem_filter.1 hk).2 hyk
  have hint : IntegrableOn (P.density D 0) U :=
    (((tendsto_knotConfigurationIntegral R D hD).1 P hP).mono_set inter_subset_left).congr_set_ae
      hSU.symm
  rw [setIntegral_congr_set hSU, hU, integral_biUnion_finset _
    (fun k hk => hm k (Finset.mem_filter.1 hk).2) ?_
    (fun k hk => hint.mono_set (subset_biUnion_of_mem (u := P.lapCell) hk))]
  · exact Finset.sum_congr rfl fun k hk =>
      setIntegral_lapCell hP (Finset.mem_filter.1 hk).2 hD hA
  intro k hk k' hk' hne
  rw [Function.onFun, disjoint_left]
  intro y hy hy'
  refine hne (funext fun l => ?_)
  obtain ⟨a, hla⟩ := exists_anchor_leg hP l
  have ha : P.IsAnchor (Sum.inr a) := hla ▸ hP.idem _
  have h1 := hy.2 a ha
  have h2 := hy'.2 a ha
  rw [mem_Ioo, div_lt_iff₀ hn, lt_div_iff₀ hn] at h1 h2
  have e1 : ((k a : ℕ) : ℝ) < (k' a : ℕ) + 1 :=
    lt_of_mul_lt_mul_left (h1.1.trans h2.2) hπ.le
  have e2 : ((k' a : ℕ) : ℝ) < (k a : ℕ) + 1 :=
    lt_of_mul_lt_mul_left (h2.1.trans h1.2) hπ.le
  have e1' : (k a : ℕ) < (k' a : ℕ) + 1 := by exact_mod_cast e1
  have e2' : (k' a : ℕ) < (k a : ℕ) + 1 := by exact_mod_cast e2
  have f1 := (Finset.mem_filter.1 hk).2 l a hla
  have f2 := (Finset.mem_filter.1 hk').2 l a hla
  exact Fin.ext (by omega)

/-- The form on the lines is integrable over a cell. -/
theorem integrableOn_lineDensity (hP : P.Valid) (hcol : P.Fits col) {D : Diagram (Fin t) (Fin s)}
    (hD : D.IsLoopFree) (hA : P.Clustered D) :
    IntegrableOn (P.lineDensity col D) (P.lineDomain col) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Config t s)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hint : IntegrableOn (P.density D 0) (P.lapCell col) :=
    ((tendsto_knotConfigurationIntegral R D hD).1 P hP).mono_set_ae
      ((lapCell_ae_le hP hcol).trans (Eventually.of_forall fun y h => h.1))
  rw [← lapChart_image_lineDomain hP hcol, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    volume measurableSet_lineDomain
    (fun z _ => (differentiable_lapChart (P := P) (col := col) z).hasFDerivAt.hasFDerivWithinAt)
    (fun z _ z' _ h => by rw [← lapChartInv_lapChart hP z, h, lapChartInv_lapChart hP z'])] at hint
  refine hint.congr_fun (fun z _ => ?_) measurableSet_lineDomain
  simp only [smul_eq_mul, det_fderiv_lapChart hP z, ← density_lapChart hP hcol hD hA z]
  rw [abs_of_nonneg (by positivity)]

end Jacobi.ThinRing.Pattern

end
