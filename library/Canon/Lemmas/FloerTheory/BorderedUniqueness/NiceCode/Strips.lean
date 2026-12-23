/-
Strips beside the edges of the bordered code.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.CodeCharts

/-!
# Strips

A strip beside an outer edge of the auxiliary pair becomes one beside the edge of the code: near
a β-crossing it is narrowed, and at a point of the rim it is continued by segments down to the
puncture in the sector it lies in.

## Main results

* `FloerTheory.BorderedUniqueness.NiceCode.exists_codeStrip`: the strips of the code.
-/

open Set Filter Topology Metric HeegaardFloer BorderedFloer BorderedFloer.AnalyticDiagramTest
  BorderedFloer.Gluing
open FloerAnalysis FloerAnalysis.Cells
open scoped Real ComplexConjugate Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.NiceCode

variable (H : AnalyticBorderedDiagram torusCircle)

/-- A strip of the diagram: the inside of its bottom is on the curves and no crossing of the code,
the rest is off the curves. -/
structure IsSideStrip (h : ℝ → ℝ → H.Surface) : Prop where
  continuousOn : ContinuousOn (Function.uncurry h) (Icc 0 1 ×ˢ Icc 0 1)
  bottom : ∀ t ∈ Ioo (0 : ℝ) 1,
    h t 0 ∈ H.alphaSet ∪ H.betaSet ∧ h t 0 ∉ range (codePoint H)
  off : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1, h t s ∉ H.alphaSet ∪ H.betaSet

theorem IsSideStrip.reverse {h : ℝ → ℝ → H.Surface} (hh : IsSideStrip H h) :
    IsSideStrip H fun t s => h (1 - t) s :=
  ⟨hh.continuousOn.comp (f := fun p : ℝ × ℝ => (1 - p.1, p.2)) (by fun_prop)
      fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩,
    fun t ht => hh.bottom _ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    fun t ht => hh.off _ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩

theorem IsSideStrip.narrow {h : ℝ → ℝ → H.Surface} (hh : IsSideStrip H h) {η : ℝ}
    (hη : η ∈ Ioc (0 : ℝ) 1) : IsSideStrip H fun t s => h t (η * s) :=
  ⟨hh.continuousOn.comp (f := fun p : ℝ × ℝ => (p.1, η * p.2)) (by fun_prop)
      fun p hp => ⟨hp.1, mul_nonneg hη.1.le hp.2.1, mul_le_one₀ hη.2 hp.2.1 hp.2.2⟩,
    fun t ht => by simpa using hh.bottom t ht,
    fun t ht s hs => hh.off t ht _ ⟨mul_pos hη.1 hs.1, mul_le_one₀ hη.2 hs.1.le hs.2⟩⟩

/-- A sector beside the ray in the direction `j` lies in the corner on that side. -/
theorem exists_rayWedge (j : ZMod 4) (v : Bool) : ∃ K > (0 : ℝ), ∀ z : ℂ, ‖z‖ < 1 →
    0 < sgn v * (conj (ray H j) * z).im →
    sgn v * (conj (ray H j) * z).im < K * (conj (ray H j) * z).re →
    H.endChart.symm z ∈ (punctureChart H).symm '' sector (if v then j else j - 1) := by
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective j
  obtain ⟨K, hK, h⟩ := exists_wedge H i v
  refine ⟨K, hK, fun z hz h1 h2 => ?_⟩
  rw [ray, ← polar_angleMap] at h1 h2
  have h3 := h z hz h1 h2
  cases v <;> simpa using h3

variable {H} {d : ℕ} {P : CurvePair H.Surface d} (hP : IsAuxPair H P)

include hP

/-- The strip is fixed at its start: it begins at the crossing of `c.1`, runs along the half axis
`c.2` there and lies in the corner of the side `v`. -/
def StartsAt (c : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4) (v : Bool)
    (h : ℝ → ℝ → H.Surface) : Prop :=
  h 0 0 = codePoint H c.1 ∧
    (∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
      h t 0 = (codeChart hP c.1).symm ((r : ℂ) * dir c.2)) ∧
    ∀ s ∈ Ioc (0 : ℝ) 1, h 0 s ∈ codeCorner hP (besideDart c v)

/-- The strip starts along the edge of the outer dart of `c`, beside it on the side `v`. -/
def StartsBeside (c : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4) (v : Bool)
    (h : ℝ → ℝ → H.Surface) : Prop :=
  (∃ l > (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), h t 0 = P.edgePath (codeDart hP c) (l * t)) ∧
    h 0 0 = ((codeDart hP c).1 : H.Surface) ∧
    ∀ s ∈ Ioc (0 : ℝ) 1, h 0 s ∈ P.quarter (besideDart (codeDart hP c) v : P.Dart)

/-- The changed strip agrees with the old one at the end, up to the speeds. -/
def SameEnd (h h' : ℝ → ℝ → H.Surface) : Prop :=
  ∃ l > (0 : ℝ), ∃ η ∈ Ioc (0 : ℝ) 1, (∀ s, h' 1 s = h 1 (η * s)) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), h' (1 - t) 0 = h (1 - l * t) 0

omit hP in
/-- A strip is continuous at its first corner. -/
theorem continuousOn_start {h : ℝ → ℝ → H.Surface} (hh : IsSideStrip H h) :
    Tendsto (fun s => h 0 s) (𝓝[>] 0) (𝓝 (h 0 0)) := by
  have hc : ContinuousOn (fun s : ℝ => h 0 s) (Icc 0 1) :=
    hh.continuousOn.comp (f := fun s : ℝ => ((0 : ℝ), s)) (by fun_prop)
      fun s hs => ⟨left_mem_Icc.2 zero_le_one, hs⟩
  exact (hc 0 (left_mem_Icc.2 zero_le_one)).tendsto.mono_left
    (by rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one]; exact nhdsWithin_mono _ Ioi_subset_Ici_self)

omit hP in
/-- An eventual property near zero holds on some interval. -/
theorem exists_Ioc_forall {p : ℝ → Prop} (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), p s) :
    ∃ η ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) η, p s := by
  obtain ⟨η, hη, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  exact ⟨min η 1, ⟨lt_min hη one_pos, min_le_right _ _⟩,
    fun s h' => hs ⟨h'.1, h'.2.trans (min_le_left _ _)⟩⟩

/-- The strip is fixed at a β-crossing by narrowing it. -/
theorem exists_startsAt_some {x : ↥(H.alphaSet ∩ H.betaSet)} {j : ZMod 4} {v : Bool}
    {h : ℝ → ℝ → H.Surface} (hh : IsSideStrip H h) (hs : StartsBeside hP (some x, j) v h) :
    ∃ h', IsSideStrip H h' ∧ StartsAt hP (some x, j) v h' ∧ SameEnd h h' := by
  obtain ⟨⟨l, hl, hgerm⟩, h00, hq⟩ := hs
  obtain ⟨η, hη, hηs⟩ := exists_Ioc_forall (eventually_mem_codeCorner hP x
    (if v then j else j - 1) ((h00 ▸ continuousOn_start hh :))
    (eventually_of_mem (Ioc_mem_nhdsGT one_pos) hq))
  refine ⟨fun t s => h t (η * s), hh.narrow H hη, ⟨?_, ?_, fun s hs => ?_⟩,
    ⟨1, one_pos, η, hη, fun _ => rfl, Eventually.of_forall fun t => by simp⟩⟩
  · simpa [codeDart, codePoint, betaCrossing] using h00
  · set F := P.frame (betaCrossing hP x)
    set e : P.Dart := (betaCrossing hP x, j)
    have hρ := (codeScale_spec hP x).1
    set a := P.len e * l / (F.radius * codeScale hP x) with ha
    have hapos : 0 < a := div_pos (mul_pos (P.len_spec e).1 hl) (mul_pos F.radius_pos hρ)
    obtain ⟨ε, hε, hεs⟩ := exists_Ioc_forall (hgerm.and
      (Ioo_mem_nhdsGT (inv_pos.2 hapos) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 a⁻¹))
    refine ⟨ε, hε.1, fun t ht => ?_⟩
    obtain ⟨ht1, ht2⟩ := hεs t ⟨ht.1, ht.2.le⟩
    have hr1 : a * t < 1 := by
      have := mul_lt_mul_of_pos_left ht2.2 hapos
      rwa [mul_inv_cancel₀ hapos.ne'] at this
    refine ⟨a * t, ⟨mul_pos hapos ht.1, hr1⟩, ?_⟩
    have hb : ((a * t : ℝ) : ℂ) * dir j ∈ ball (0 : ℂ) 1 := by
      simp [dir, abs_of_pos hapos, abs_of_pos ht.1, hr1]
    have hlt : P.len e * (l * t) < F.radius := by
      calc P.len e * (l * t) = codeScale hP x * (a * t) * F.radius := by
            rw [ha]; field_simp [F.radius_pos.ne', hρ.ne']
        _ < 1 * F.radius := by
            refine mul_lt_mul_of_pos_right ?_ F.radius_pos
            exact (mul_le_of_le_one_left (mul_pos hapos ht.1).le (codeScale_spec hP x).2).trans_lt
              hr1
        _ = F.radius := one_mul _
    show h t (η * 0) = _
    rw [mul_zero, ht1, codeChart_some_symm hP x hb]
    refine (P.edgePath_frameAxis e (mul_pos hl ht.1).le hlt).trans ?_
    show F.chart.symm (((P.len e * (l * t) / F.radius : ℝ) : ℂ) * dir j) = _
    congr 1
    rw [ha, ← mul_assoc ((codeScale hP x : ℝ) : ℂ), ← Complex.ofReal_mul]
    congr 2
    field_simp
  · exact hηs _ ⟨mul_pos hη.1 hs.1, mul_le_of_le_one_right hη.1.le hs.2⟩

/-- The strip is continued from a point of the rim down to the puncture. -/
theorem exists_startsAt_none {j : ZMod 4} {v : Bool} {h : ℝ → ℝ → H.Surface}
    (hh : IsSideStrip H h) (hs : StartsBeside hP (none, j) v h) :
    ∃ h', IsSideStrip H h' ∧ StartsAt hP (none, j) v h' ∧ SameEnd h h' := by
  obtain ⟨-, h00, hq⟩ := hs
  set F := P.frame (rimCrossing hP j)
  set u := ray H j with hu
  have hu1 : conj u * u = 1 := conj_ray_mul_ray H j
  have hun : ‖u‖ = 1 := norm_polar zero_le_one _
  obtain ⟨K, hK, hwedge⟩ := exists_rayWedge H j v
  obtain ⟨hps, hpu⟩ := endChart_rimPoint H j
  have h00' : h 0 0 = rimPoint H j := h00
  have hlim : Tendsto (fun s => h 0 s) (𝓝[>] 0) (𝓝 (rimPoint H j)) :=
    h00' ▸ continuousOn_start hh
  have hFs : (rimPoint H j) ∈ F.chart.source := by
    rw [show rimPoint H j = F.chart.symm 0 from F.symm_zero.symm]
    exact F.chart.map_target (F.target_eq.symm ▸ mem_ball_self one_pos)
  have hF0 : F.chart (rimPoint H j) = 0 := by
    rw [show rimPoint H j = F.chart.symm 0 from F.symm_zero.symm,
      F.chart.right_inv (F.target_eq.symm ▸ mem_ball_self one_pos)]
  have hsign : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < sgn v * (conj u * H.endChart (h 0 s)).im := by
    have hz : Tendsto (fun s => F.chart (h 0 s)) (𝓝[>] 0) (𝓝 0) :=
      hF0 ▸ (F.chart.continuousAt hFs).tendsto.comp hlim
    filter_upwards [hz.eventually ((exists_outerEnd hP j).choose_spec.2 v),
      eventually_of_mem (Ioc_mem_nhdsGT one_pos) hq] with s hs ⟨z, hz, he⟩
    have hzt : z ∈ F.chart.target := F.target_eq.symm ▸ Manifold3.sector_subset_ball _ hz
    have hFz : F.chart (h 0 s) = z := he ▸ F.chart.right_inv hzt
    rw [hFz] at hs
    rw [← he]
    exact hs hz
  have hw : Tendsto (fun s => conj u * H.endChart (h 0 s)) (𝓝[>] 0) (𝓝 ((3 / 4 : ℝ) : ℂ)) := by
    have h1 := ((continuous_const_mul (conj u)).tendsto _).comp
      ((H.endChart.continuousAt hps).tendsto.comp hlim)
    rwa [hpu, mul_left_comm, hu1, mul_one] at h1
  obtain ⟨η, hη, hηs⟩ := exists_Ioc_forall (hsign.and ((hlim.eventually
    (H.endChart.open_source.mem_nhds hps)).and (hw.eventually
      ((show IsOpen {w : ℂ | sgn v * w.im < K * w.re} from isOpen_lt (by fun_prop)
        (by fun_prop)).mem_nhds (by
          show sgn v * (((3 / 4 : ℝ) : ℂ)).im < K * (((3 / 4 : ℝ) : ℂ)).re
          simp [hK])))))
  set c := min (K / 8) (1 / 4) with hc
  have hc0 : 0 < c := lt_min (by linarith) (by norm_num)
  have hcK : c ≤ K / 8 := min_le_left _ _
  set e : ℂ := u * ⟨1 / 4, sgn v * c⟩ with he
  have he1 : conj u * e = ⟨1 / 4, sgn v * c⟩ := by rw [he, ← mul_assoc, hu1, one_mul]
  have hen : ‖e‖ < 1 := by
    rw [he, norm_mul, hun, one_mul]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [abs_mul]
    cases v <;> simp [abs_of_pos hc0] <;> linarith [min_le_right (K / 8) (1 / 4 : ℝ)]
  set w : ℝ → ℂ := fun s => H.endChart (h 0 (η * s))
  have hws : ∀ s ∈ Icc (0 : ℝ) 1, h 0 (η * s) ∈ H.endChart.source := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h0
    · rw [mul_zero, h00']; exact hps
    · exact (hηs _ ⟨mul_pos hη.1 h0, mul_le_of_le_one_right hη.1.le hs.2⟩).2.1
  have hwn : ∀ s ∈ Icc (0 : ℝ) 1, ‖w s‖ < 1 := fun s hs =>
    mem_ball_zero_iff.1 (H.endChart_spec.2.2.1 ▸ H.endChart.map_source (hws s hs))
  set Z : ℝ → ℝ → ℂ := fun t s => (t : ℂ) * w s + (((1 - t) * s : ℝ) : ℂ) * e
  have hZn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖Z t s‖ < 1 := fun t ht s hs => by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 ht.2) hs.1)]
    have h1 := hwn s hs
    have h2 : (1 - t) * s * ‖e‖ ≤ (1 - t) * ‖e‖ :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sub_nonneg.2 ht.2) hs.2) (norm_nonneg _)
    rcases ht.1.eq_or_lt with rfl | h0
    · simp at h2 ⊢; linarith
    · nlinarith [ht.2, norm_nonneg e]
  have hZcorner : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1,
      H.endChart.symm (Z t s) ∈ codeCorner hP (besideDart (none, j) v) := fun t ht s hs => by
    obtain ⟨h1, -, h2⟩ := hηs (η * s) ⟨mul_pos hη.1 hs.1, mul_le_of_le_one_right hη.1.le hs.2⟩
    have hval : conj u * Z t s =
        (t : ℂ) * (conj u * w s) + (((1 - t) * s : ℝ) : ℂ) * ⟨1 / 4, sgn v * c⟩ := by
      simp only [Z, mul_add, mul_left_comm (conj u), he1]
    have hvc : sgn v * (sgn v * c) = c := by rw [← mul_assoc, sgn_mul_self, one_mul]
    refine hwedge _ (hZn t ht s (Ioc_subset_Icc_self hs)) ?_ ?_
    · rw [hval, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, mul_add,
        mul_left_comm (sgn v), mul_left_comm (sgn v) ((1 - t) * s), hvc]
      rcases ht.1.eq_or_lt with rfl | h0
      · simpa using mul_pos hs.1 hc0
      · have := mul_nonneg (mul_nonneg (sub_nonneg.2 ht.2) hs.1.le) hc0.le
        have := mul_pos h0 h1
        linarith
    · rw [hval, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, mul_add,
        mul_left_comm (sgn v), mul_left_comm (sgn v) ((1 - t) * s), hvc, Complex.add_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, mul_add, mul_left_comm K,
        mul_left_comm K ((1 - t) * s)]
      show _ < _ + (1 - t) * s * (K * (1 / 4))
      have hst : 0 ≤ (1 - t) * s := mul_nonneg (sub_nonneg.2 ht.2) hs.1.le
      have h2' : sgn v * (conj u * w s).im < K * (conj u * w s).re := h2
      rcases ht.1.eq_or_lt with rfl | h0
      · simp only [zero_mul, zero_add, sub_zero, one_mul]
        exact mul_lt_mul_of_pos_left (by linarith) hs.1
      · refine add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h2' h0) ?_
        exact mul_le_mul_of_nonneg_left (by linarith) hst
  have hbottom : ∀ t, Z t 0 = ((t * (3 / 4) : ℝ) : ℂ) * u := fun t => by
    simp only [Z, w, mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
    rw [h00', hpu, Complex.ofReal_mul, hu, mul_assoc]
  set C : ℝ → ℝ → H.Surface := fun t s => H.endChart.symm (Z t s)
  have hC : ContinuousOn (Function.uncurry C) (Icc 0 1 ×ˢ Icc 0 1) := by
    have hw' : ContinuousOn w (Icc 0 1) := by
      refine H.endChart.continuousOn.comp ?_ fun s hs => hws s hs
      exact (hh.continuousOn.comp (f := fun s : ℝ => ((0 : ℝ), η * s)) (by fun_prop)
        fun s hs => ⟨left_mem_Icc.2 zero_le_one, mul_nonneg hη.1.le hs.1,
          mul_le_one₀ hη.2 hs.1 hs.2⟩)
    refine H.endChart.continuousOn_symm.comp ?_ fun p hp =>
      mem_endChart_target H (hZn _ hp.1 _ hp.2)
    exact ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
      (hw'.comp continuousOn_snd fun p hp => hp.2)).add
      (by fun_prop : Continuous fun p : ℝ × ℝ => (((1 - p.1) * p.2 : ℝ) : ℂ) * e).continuousOn
  have hC1 : ∀ s ∈ Icc (0 : ℝ) 1, C 1 s = h 0 (η * s) := fun s hs => by
    simp [C, Z, w, H.endChart.left_inv (hws s hs)]
  refine ⟨fun t s => if t ≤ 1 / 2 then C (2 * t) s else h (2 * t - 1) (η * s), ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · have heq : (Function.uncurry fun t s => if t ≤ 1 / 2 then C (2 * t) s else h (2 * t - 1)
        (η * s)) = fun p : ℝ × ℝ =>
          if p.1 ≤ 1 / 2 then C (2 * p.1) p.2 else h (2 * p.1 - 1) (η * p.2) := by
      ext p; simp only [Function.uncurry]
    rw [heq]
    refine ContinuousOn.if (fun p hp => ?_) ?_ ?_
    · have hp' : p.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hp.2
      rw [hp', show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self]
      exact hC1 _ hp.1.2
    · refine hC.comp (f := fun p : ℝ × ℝ => (2 * p.1, p.2)) (by fun_prop) fun p hp => ?_
      have h1 : p.1 ≤ 1 / 2 :=
        (isClosed_le continuous_fst continuous_const).closure_eq.subset hp.2
      exact ⟨⟨by linarith [hp.1.1.1], by linarith⟩, hp.1.2⟩
    · refine hh.continuousOn.comp (f := fun p : ℝ × ℝ => (2 * p.1 - 1, η * p.2)) (by fun_prop)
        fun p hp => ?_
      have h1 : (1 / 2 : ℝ) ≤ p.1 :=
        closure_lt_subset_le continuous_const continuous_fst (by simpa only [not_le] using hp.2)
      exact ⟨⟨by linarith, by linarith [hp.1.1.2]⟩, mul_nonneg hη.1.le hp.1.2.1,
        mul_le_one₀ hη.2 hp.1.2.1 hp.1.2.2⟩
  · intro t ht
    simp only [mul_zero]
    split_ifs with h2
    · set r := 2 * t * (3 / 4) with hr
      have hr0 : 0 < r := by rw [hr]; linarith [ht.1]
      have hr1 : r < 1 := by rw [hr]; linarith
      have hb : (r : ℂ) * dir j ∈ ball (0 : ℂ) 1 := by simp [dir, abs_of_pos hr0, hr1]
      have hval : C (2 * t) 0 = (punctureChart H).symm ((r : ℂ) * dir j) := by
        simp only [C]
        rw [hbottom, punctureChart_symm, endMap_dir H hr0.le]
        simp [hu, ray, polar, hr]
      have hax : ((r : ℂ) * dir j).im = 0 ∨ ((r : ℂ) * dir j).re = 0 := by
        rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
          simp [dir, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
            show (3 : ZMod 4).val = 3 from rfl, pow_succ]
      rw [hval]
      refine ⟨Or.inl ((mem_alphaSet_iff H hb).2 hax), fun hm => ?_⟩
      have hsrc : (punctureChart H).symm ((r : ℂ) * dir j) ∈ H.endChart.source :=
        (punctureChart H).map_target ((punctureChart_target H).symm ▸ hb)
      rcases (mem_range_codePoint H).1 hm with hm | hm
      · rw [← punctureChart_symm_zero H] at hm
        have := (punctureChart H).symm.injOn ((punctureChart_target H).ge hb)
          ((punctureChart_target H).ge (mem_ball_self one_pos)) hm
        simp [dir, hr0.ne'] at this
      · exact notMem_betaSet_of_mem_source H hsrc hm.2
    · exact hh.bottom _ ⟨by linarith, by linarith [ht.2]⟩
  · intro t ht s hs
    split_ifs with h2
    · exact codeCorner_subset hP _ (hZcorner _ ⟨by linarith [ht.1], by linarith⟩ s hs)
    · exact hh.off _ ⟨by linarith, by linarith [ht.2]⟩ _
        ⟨mul_pos hη.1 hs.1, mul_le_one₀ hη.2 hs.1.le hs.2⟩
  · simp only [mul_zero, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, C]
    rw [hbottom, zero_mul, Complex.ofReal_zero, zero_mul, ← H.endChart_spec.2.1,
      H.endChart.left_inv H.endChart_spec.1]
    rfl
  · refine ⟨1 / 2, by norm_num, fun t ht => ⟨2 * t * (3 / 4), ⟨by linarith [ht.1],
      by linarith [ht.2]⟩, ?_⟩⟩
    simp only [show t ≤ 1 / 2 from ht.2.le, ↓reduceIte, C]
    rw [hbottom]
    refine Eq.trans ?_ (punctureChart_symm_dir H (by linarith [ht.1]) j).symm
    simp [rayPoint, hu, ray, polar]
  · intro s hs
    simp only [show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, mul_zero]
    exact hZcorner 0 (left_mem_Icc.2 zero_le_one) s hs
  · refine ⟨2, two_pos, η, hη, fun s => ?_, ?_⟩
    · norm_num
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
      rw [if_neg (by linarith [ht.2]), mul_zero]
      congr 1
      ring

/-- A strip is fixed at its start. -/
theorem exists_startsAt {c : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4} {v : Bool}
    {h : ℝ → ℝ → H.Surface} (hh : IsSideStrip H h) (hs : StartsBeside hP c v h) :
    ∃ h', IsSideStrip H h' ∧ StartsAt hP c v h' ∧ SameEnd h h' := by
  obtain ⟨_ | x, j⟩ := c
  exacts [exists_startsAt_none hP hh hs, exists_startsAt_some hP hh hs]

/-- A narrow strip beside an outer edge is one of the diagram and one of the pair. -/
theorem exists_isSideStrip (c : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4) :
    ∃ h, IsSideStrip H h ∧ StartsBeside hP c true h ∧
      (StartsBeside hP (codeEdge hP c) false fun t s => h (1 - t) s) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, h t 0 = P.edgePath (codeDart hP c) t ∧
        ∀ s ∈ Ioc (0 : ℝ) 1, h t s ∈ P.off := by
  set e := codeDart hP c
  have hout : IsOuter e := isOuter_codeDart hP c
  obtain ⟨h, hcont, hbot, hside⟩ := P.exists_edgeStrip e
  have hpts : ∀ p : P.Crossing, (p : H.Surface) ∉ disc H (1 / 4) := fun p => by
    obtain ⟨-, hb | hr⟩ := (mem_crossings_iff hP).1 p.2
    exacts [notMem_disc_of_mem_betaSet H (by norm_num) hb, notMem_smallDisc_of_mem_rim H hr]
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, h t 0 ∉ disc H (1 / 4) := fun t ht => by
    rw [hbot t ht]
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [P.edgePath_zero]; exact hpts _
    rcases ht.2.eq_or_lt with rfl | h1
    · rw [P.edgePath_one]; exact hpts _
    exact fun hd => hout t ⟨h0, h1⟩ (disc_mono H (by norm_num) hd)
  set g : ℝ → ℝ → H.Surface :=
    fun t s => h (projIcc 0 1 zero_le_one t) (projIcc 0 1 zero_le_one s) with hg
  have hgc : Continuous (Function.uncurry g) :=
    hcont.comp_continuous (f := fun p : ℝ × ℝ =>
      ((projIcc 0 1 zero_le_one p.1 : ℝ), (projIcc 0 1 zero_le_one p.2 : ℝ)))
      (by fun_prop) fun p => ⟨(projIcc 0 1 zero_le_one p.1).2, (projIcc 0 1 zero_le_one p.2).2⟩
  have hgeq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, g t s = h t s := fun t ht s hs => by
    simp [hg, projIcc_of_mem _ ht, projIcc_of_mem _ hs]
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, g t s ∉ disc H (1 / 4) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      (hgc.comp continuous_swap).continuousAt.eventually
        ((isClosed_disc H (by norm_num)).isOpen_compl.mem_nhds (by
          show g t 0 ∉ disc H (1 / 4)
          rw [hgeq t ht 0 (left_mem_Icc.2 zero_le_one)]
          exact hbd t ht))
  obtain ⟨η, hη, hηs⟩ := exists_Ioc_forall (hev.filter_mono nhdsWithin_le_nhds)
  have hmem : ∀ s ∈ Ioc (0 : ℝ) 1, η * s ∈ Ioc (0 : ℝ) 1 := fun s hs =>
    ⟨mul_pos hη.1 hs.1, mul_le_one₀ hη.2 hs.1.le hs.2⟩
  have hnext := P.dartMap_next e
  refine ⟨fun t s => h t (η * s), ⟨hcont.comp (f := fun p : ℝ × ℝ => (p.1, η * p.2)) (by fun_prop)
    fun p hp => ⟨hp.1, mul_nonneg hη.1.le hp.2.1, mul_le_one₀ hη.2 hp.2.1 hp.2.2⟩,
    fun t ht => ?_, fun t ht s hs => ?_⟩, ⟨⟨1, one_pos, ?_⟩, ?_, fun s hs => ?_⟩,
    ⟨⟨1, one_pos, ?_⟩, ?_, fun s hs => ?_⟩,
    fun t ht => ⟨by simpa using hbot t ht, fun s hs => (hside _ (hmem s hs)).2.2 t ht⟩⟩
  · rw [mul_zero, hbot t (Ioo_subset_Icc_self ht)]
    have hd : P.edgePath e t ∉ disc H (1 / 4) := fun hd => hout t ht (disc_mono H (by norm_num) hd)
    refine ⟨?_, fun hm => ?_⟩
    · have h1 := P.edgePath_mem_union e t
      cases hf : P.family e <;> rw [hf] at h1
      · exact Or.inl ((hP.union_false_iff _ hd).1 h1)
      · rw [hP.union_true] at h1
        exact h1.elim Or.inr fun hr => absurd (rim_subset_disc H hr) (hout t ht)
    · rcases (mem_range_codePoint H).1 hm with hm | hm
      · exact hd (hm ▸ puncture_mem_disc H (by norm_num))
      · exact P.edgePath_not_mem_crossings e ht ((mem_crossings_iff hP).2 ⟨hm.1, Or.inl hm.2⟩)
  · have hs' := hmem s hs
    refine notMem_curves_of_mem_off hP ?_ ((hside _ hs').2.2 t ht)
    rw [← hgeq t ht _ (Ioc_subset_Icc_self hs')]
    exact hηs _ ⟨hs'.1, mul_le_of_le_one_right hη.1.le hs.2⟩ t ht
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    rw [mul_zero, one_mul, hbot t (Ioc_subset_Icc_self ht)]
  · show h 0 (η * 0) = _
    rw [mul_zero, hbot 0 (left_mem_Icc.2 zero_le_one), P.edgePath_zero]
  · exact (hside _ (hmem s hs)).1
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    rw [mul_zero, one_mul, hbot (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      codeDart_codeEdge, P.edgePath_flipDart]
  · show h (1 - 0) (η * 0) = _
    rw [sub_zero, mul_zero, hbot 1 (right_mem_Icc.2 zero_le_one), P.edgePath_one,
      codeDart_codeEdge]
  · have h1 := (hside _ (hmem s hs)).2.1
    rw [hnext] at h1
    simpa [besideDart, codeDart_codeEdge] using h1

/-- The end of a strip keeps how it starts backwards. -/
theorem SameEnd.startsBeside {c : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4} {v : Bool}
    {h h' : ℝ → ℝ → H.Surface} (he : SameEnd h h')
    (hs : StartsBeside hP c v fun t s => h (1 - t) s) :
    StartsBeside hP c v fun t s => h' (1 - t) s := by
  obtain ⟨l, hl, η, hη, h1, hgerm⟩ := he
  obtain ⟨⟨l', hl', hl''⟩, h0, hq⟩ := hs
  have hto : Tendsto (fun t : ℝ => l * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const_mul l).tendsto' 0 0 (mul_zero l)),
      eventually_nhdsWithin_of_forall fun t ht => mul_pos hl ht⟩
  refine ⟨⟨l' * l, mul_pos hl' hl, ?_⟩, ?_, fun s hs => ?_⟩
  · filter_upwards [hgerm, hto.eventually hl''] with t ht1 ht2
    rw [ht1, ht2, mul_assoc]
  · simpa [h1] using h0
  · simpa [h1] using hq (η * s) ⟨mul_pos hη.1 hs.1, mul_le_one₀ hη.2 hs.1.le hs.2⟩

/-- The end of a strip keeps where it starts backwards. -/
theorem SameEnd.startsAt {c : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4} {v : Bool}
    {h h' : ℝ → ℝ → H.Surface} (he : SameEnd h h')
    (hs : StartsAt hP c v fun t s => h (1 - t) s) :
    StartsAt hP c v fun t s => h' (1 - t) s := by
  obtain ⟨l, hl, η, hη, h1, hgerm⟩ := he
  obtain ⟨h0, ⟨ε, hε, hεs⟩, hq⟩ := hs
  obtain ⟨δ, hδ, hδs⟩ := exists_Ioc_forall (hgerm.and
    (Ioo_mem_nhdsGT (div_pos hε hl) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (ε / l)))
  refine ⟨by simpa [h1] using h0, ⟨δ, hδ.1, fun t ht => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨ht1, ht2⟩ := hδs t ⟨ht.1, ht.2.le⟩
    have h3 := ht2.2
    rw [lt_div_iff₀ hl, mul_comm] at h3
    show ∃ r ∈ Ioo (0 : ℝ) 1, h' (1 - t) 0 = _
    rw [ht1]
    exact hεs (l * t) ⟨mul_pos hl ht.1, h3⟩
  · simpa [h1] using hq (η * s) ⟨mul_pos hη.1 hs.1, mul_le_one₀ hη.2 hs.1.le hs.2⟩

/-- **The strips of the code.** -/
theorem exists_codeStrip (c : Option ↥(H.alphaSet ∩ H.betaSet) × ZMod 4) :
    ∃ h, IsSideStrip H h ∧ StartsAt hP c true h ∧
      StartsAt hP (codeEdge hP c) false fun t s => h (1 - t) s := by
  obtain ⟨h₀, hh₀, hs₀, he₀, -⟩ := exists_isSideStrip hP c
  obtain ⟨h₁, hh₁, hs₁, hsame⟩ := exists_startsAt hP hh₀ hs₀
  obtain ⟨g, hg, hsg, hsame'⟩ := exists_startsAt hP (hh₁.reverse H) (hsame.startsBeside hP he₀)
  refine ⟨fun t s => g (1 - t) s, hg.reverse H, hsame'.startsAt hP ?_, ?_⟩
  · simpa using hs₁
  · simpa using hsg

end FloerTheory.BorderedUniqueness.NiceCode
