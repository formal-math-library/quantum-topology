/-
Lemmas only: the domains of a thin slide on the pants have index zero.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinTests
import Canon.Lemmas.FloerTheory.Invariance.Slide.Index.ThinPlane
import Canon.Lemmas.FloerAnalysis.HS.SlideBandClasses

/-!
# The null domains of a thin slide on the pants

The kept domain is two crescents of opposite sign.  The slid one is a ring and a crescent of
value one and the crescent of the old disc with value minus one; its mean is one half at the two
crossings of the kept circles and zero at the other crossings.  So both are periodic domains of
index zero at every common point of the tori.

## Main results

* `FloerTheory.Slide.exists_isNullDomain_thinKept`, `FloerTheory.Slide.exists_isNullDomain_thinSlid`.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy AlgebraicTopology
open FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.Slide

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {K : Set S} {B : SlideFrame S d K} {ν η : ℝ} (P : IsThinParam B ν η)
include P

/-- A point of the window is off both families when none of the four forms vanishes there. -/
theorem chart_mem_offCurves_iff {z : ℂ} (hz : z ∈ B.window) :
    B.chart z ∈ offCurves (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) ↔
      thinForm B ν η z ≠ 0 ∧ roundForm B.shape.oldLeft B.shape.oldRight z ≠ 0 ∧
        roundForm B.shape.keptLeft B.shape.keptRight z ≠ 0 ∧
        roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z ≠ 0 := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have := P.η_le; have := P.η_pos
  have hinj := B.isDisc.injOn
  have hzd := B.window_subset hz
  have hround : ∀ {a b : ℝ}, a < b → a ∈ B.shape.axis (8 * B.δ) → b ∈ B.shape.axis (8 * B.δ) →
      (B.chart z ∈ B.chart '' roundCircle a b ↔ roundForm a b z = 0) := fun {a b} hab ha hb =>
    hinj.mem_image_iff (range_roundCurve hab ▸
      (B.range_roundCurve_subset_window hab ha hb).trans B.window_subset) hzd
  have hO := hround B.shape.old_lt (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
    (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
  have hk₀ := hround B.shape.kept_lt (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
    (Or.inr ⟨by linarith, by linarith⟩)
  have hk₁ := hround (show B.shape.keptLeft + η / 2 < B.shape.keptRight + η / 2 by linarith)
    (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩)
  have hT : B.chart z ∈ B.chart '' range (thinCurve B ν η) ↔ thinForm B ν η z = 0 := by
    refine (hinj.mem_image_iff ?_ hzd).trans (mem_range_thinCurve_iff P z)
    rintro _ ⟨u, rfl⟩
    exact B.window_subset (P.range_thinCurve_subset (s := 1) ⟨zero_le_one, le_rfl⟩
      ⟨u, by simp [thinCurve, movingProfile, profileMap]⟩)
  have hother : ∀ l, ¬(l = B.slid ∨ l = B.kept) →
      B.chart z ∉ range (B.coreCurve l) ∧ B.chart z ∉ range (thinFamily B ν η l) := fun l hl => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := (range_subset_pants P (l := l)).2 hl
    exact ⟨fun h => disjoint_left.1 h3 (h1 h) (mem_image_of_mem _ hz),
      fun h => disjoint_left.1 h3 (h2 h) (mem_image_of_mem _ hz)⟩
  have ecS := range_coreCurve_round (B := B).1
  have ecK := range_coreCurve_round (B := B).2
  have etS : range (thinFamily B ν η B.slid) = B.chart '' range (thinCurve B ν η) := by
    rw [thinFamily_slid, range_comp]
  have etK : range (thinFamily B ν η B.kept) =
      B.chart '' roundCircle (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) := by
    rw [thinFamily_kept, range_comp, range_roundCurve (by linarith)]
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, comp_apply, not_or,
    not_exists]
  constructor
  · intro h
    exact ⟨fun e => h.2 B.slid (etS ▸ hT.2 e), fun e => h.1 B.slid (ecS ▸ hO.2 e),
      fun e => h.1 B.kept (ecK ▸ hk₀.2 e), fun e => h.2 B.kept (etK ▸ hk₁.2 e)⟩
  · rintro ⟨a, b, c, e⟩
    refine ⟨fun l hl => ?_, fun l hl => ?_⟩ <;> by_cases hlp : l = B.slid ∨ l = B.kept
    · rcases hlp with rfl | rfl
      exacts [b (hO.1 (ecS ▸ hl)), c (hk₀.1 (ecK ▸ hl))]
    · exact (hother l hlp).1 hl
    · rcases hlp with rfl | rfl
      exacts [a (hT.1 (etS ▸ hl)), e (hk₁.1 (etK ▸ hl))]
    · exact (hother l hlp).2 hl

/-- The closed part of the plane in which the domains live is compact and in the window. -/
theorem isCompact_hull :
    IsCompact {z : ℂ | (thinForm B ν η z ≤ 0 ∨ roundForm B.shape.oldLeft B.shape.oldRight z ≤ 0 ∨
          roundForm B.shape.keptLeft B.shape.keptRight z ≤ 0 ∨
          roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z ≤ 0) ∧
        (0 ≤ roundForm B.shape.oldLeft B.shape.oldRight z ∨ 0 ≤ thinForm B ν η z) ∧
        (0 ≤ roundForm B.shape.keptLeft B.shape.keptRight z ∨
          0 ≤ roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z)} ∧
    {z : ℂ | (thinForm B ν η z ≤ 0 ∨ roundForm B.shape.oldLeft B.shape.oldRight z ≤ 0 ∨
          roundForm B.shape.keptLeft B.shape.keptRight z ≤ 0 ∨
          roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z ≤ 0) ∧
        (0 ≤ roundForm B.shape.oldLeft B.shape.oldRight z ∨ 0 ≤ thinForm B ν η z) ∧
        (0 ≤ roundForm B.shape.keptLeft B.shape.keptRight z ∨
          0 ≤ roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z)} ⊆ B.window := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have := P.η_le; have := P.η_pos
  set H : Set ℂ := {z : ℂ | (thinForm B ν η z ≤ 0 ∨
    roundForm B.shape.oldLeft B.shape.oldRight z ≤ 0 ∨
    roundForm B.shape.keptLeft B.shape.keptRight z ≤ 0 ∨
    roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z ≤ 0) ∧
    (0 ≤ roundForm B.shape.oldLeft B.shape.oldRight z ∨ 0 ≤ thinForm B ν η z) ∧
    (0 ≤ roundForm B.shape.keptLeft B.shape.keptRight z ∨
      0 ≤ roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z)} with hH
  have hcore : ∀ {a b : ℝ} {z : ℂ}, a ≤ b → B.shape.outLeft - 8 * B.δ ≤ a →
      b ≤ B.shape.outRight + 8 * B.δ → roundForm a b z ≤ 0 →
      roundForm (B.shape.outLeft - 8 * B.δ) (B.shape.outRight + 8 * B.δ) z ≤ 0 :=
    fun {a b z} hab ha hb h => by
      rw [roundForm_eq] at h ⊢
      have hI := mem_Icc_of_form_nonpos hab h
      nlinarith [hI.1, hI.2, sq_nonneg z.im]
  have hsub : H ⊆ (B.shape.enlarge B.small).pants := by
    rintro z ⟨h1, h2, h3⟩
    refine ⟨?_, le_of_not_gt fun hn => ?_, le_of_not_gt fun hn => ?_⟩ <;>
      simp only [PantsShape.enlarge] at *
    · rcases h1 with h | h | h | h
      · exact hcore (by linarith) (by linarith) (by linarith) (roundForm_le_of_thinForm P h)
      · exact hcore B.shape.old_lt.le (by linarith) (by linarith) h
      · exact hcore B.shape.kept_lt.le (by linarith) (by linarith) h
      · exact hcore (by linarith) (by linarith) (by linarith) h
    · exact h2.elim (fun h => not_lt.2 h (roundForm_neg_of_subset (by linarith) (by linarith)
        (by linarith) hn)) fun h => not_lt.2 h (thinForm_neg_of_old P hn)
    · exact h3.elim
        (fun h => not_lt.2 h (roundForm_neg_of_subset (by linarith) (by linarith) (by linarith) hn))
        fun h => not_lt.2 h (roundForm_neg_of_subset (by linarith) (by linarith) (by linarith) hn)
  have hTc : Continuous (thinForm B ν η) := by
    unfold thinForm
    exact (((Complex.continuous_re.sub continuous_const).mul
      (Complex.continuous_re.sub continuous_const)).mul
      (P.contDiff_slidProfile.continuous.comp Complex.continuous_re)).add
        (Complex.continuous_im.pow 2)
  have hc : ∀ a b, Continuous (roundForm a b) := fun a b => by unfold roundForm; fun_prop
  refine ⟨(PantsShape.isCompact_pants _).of_isClosed_subset ?_ hsub,
    hsub.trans B.enlarge_subset⟩
  simp only [hH, ofPred_and, ofPred_or]
  exact ((isClosed_le hTc continuous_const).union ((isClosed_le (hc _ _) continuous_const).union
    ((isClosed_le (hc _ _) continuous_const).union (isClosed_le (hc _ _) continuous_const)))).inter
    (((isClosed_le continuous_const (hc _ _)).union (isClosed_le continuous_const hTc)).inter
      ((isClosed_le continuous_const (hc _ _)).union (isClosed_le continuous_const (hc _ _))))

variable (hc : IsCurveFamily (thinFamily B ν η)) (hb : IsCurveFamily B.coreCurve)
include hc hb

omit hc hb in
/-- The regions of the pants. -/
theorem thinRegions :
    (B.chart '' {z : ℂ | thinForm B ν η z < 0 ∧
        0 < roundForm B.shape.oldLeft B.shape.oldRight z ∧
        0 < roundForm B.shape.keptLeft B.shape.keptRight z ∧
        0 < roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z} ∈
          regions (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) ∧
      eulerCharacteristic ↥(B.chart '' {z : ℂ | thinForm B ν η z < 0 ∧
        0 < roundForm B.shape.oldLeft B.shape.oldRight z ∧
        0 < roundForm B.shape.keptLeft B.shape.keptRight z ∧
        0 < roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z}) = 0) ∧
    (B.chart '' {z : ℂ | roundForm B.shape.oldLeft B.shape.oldRight z < 0 ∧
        0 < thinForm B ν η z} ∈ regions (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) ∧
      eulerCharacteristic ↥(B.chart '' {z : ℂ |
        roundForm B.shape.oldLeft B.shape.oldRight z < 0 ∧ 0 < thinForm B ν η z}) = 1) ∧
    ∀ s t : ℝ, s = η / 2 ∧ t = 0 ∨ s = 0 ∧ t = η / 2 →
      B.chart '' {z : ℂ | roundForm (B.shape.keptLeft + s) (B.shape.keptRight + s) z < 0 ∧
        0 < roundForm (B.shape.keptLeft + t) (B.shape.keptRight + t) z} ∈
          regions (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) ∧
      eulerCharacteristic ↥(B.chart '' {z : ℂ |
        roundForm (B.shape.keptLeft + s) (B.shape.keptRight + s) z < 0 ∧
        0 < roundForm (B.shape.keptLeft + t) (B.shape.keptRight + t) z}) = 1 := by
  obtain ⟨hH, hHW⟩ := isCompact_hull P
  have hd := B.isDisc.mono B.isOpen_window B.window_subset
  have hTc : Continuous (thinForm B ν η) := by
    unfold thinForm
    exact (((Complex.continuous_re.sub continuous_const).mul
      (Complex.continuous_re.sub continuous_const)).mul
      (P.contDiff_slidProfile.continuous.comp Complex.continuous_re)).add
        (Complex.continuous_im.pow 2)
  have hf : ∀ a b, Continuous (roundForm a b) := fun a b => by unfold roundForm; fun_prop
  have key : ∀ {R L : Set ℂ}, IsOpen R → R.Nonempty → IsPreconnected R → IsClosed L → R ⊆ L →
      L ⊆ {z : ℂ | (thinForm B ν η z ≤ 0 ∨ roundForm B.shape.oldLeft B.shape.oldRight z ≤ 0 ∨
          roundForm B.shape.keptLeft B.shape.keptRight z ≤ 0 ∨
          roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z ≤ 0) ∧
        (0 ≤ roundForm B.shape.oldLeft B.shape.oldRight z ∨ 0 ≤ thinForm B ν η z) ∧
        (0 ≤ roundForm B.shape.keptLeft B.shape.keptRight z ∨
          0 ≤ roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z)} →
      (∀ z ∈ R, thinForm B ν η z ≠ 0 ∧ roundForm B.shape.oldLeft B.shape.oldRight z ≠ 0 ∧
        roundForm B.shape.keptLeft B.shape.keptRight z ≠ 0 ∧
        roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z ≠ 0) →
      (∀ z ∈ L, thinForm B ν η z ≠ 0 → roundForm B.shape.oldLeft B.shape.oldRight z ≠ 0 →
        roundForm B.shape.keptLeft B.shape.keptRight z ≠ 0 →
        roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z ≠ 0 → z ∈ R) →
      B.chart '' R ∈ regions (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) ∧
        eulerCharacteristic ↥(B.chart '' R) = eulerCharacteristic ↥R := by
    intro R L hR hne hconn hL hRL hLH hoff hbd
    refine mem_regions_image hd.contMDiffOn.continuousOn hd.injOn
      (fun U hU hUw => hd.isOpen_image hU hUw) hR hne hconn (hH.of_isClosed_subset hL hLH) hRL
      (hLH.trans hHW) (fun z hz => (chart_mem_offCurves_iff P (hHW (hLH (hRL hz)))).2 (hoff z hz))
      fun z hz hzR hzo => ?_
    obtain ⟨a, b, c, e⟩ := (chart_mem_offCurves_iff P (hHW (hLH hz))).1 hzo
    exact hzR (hbd z hz a b c e)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := euler_thinRing P
    obtain ⟨hreg, hχ⟩ := key ((isOpen_lt hTc continuous_const).inter
      ((isOpen_lt continuous_const (hf _ _)).inter ((isOpen_lt continuous_const (hf _ _)).inter
        (isOpen_lt continuous_const (hf _ _))))) h2 h1
      (L := {z | thinForm B ν η z ≤ 0 ∧ 0 ≤ roundForm B.shape.oldLeft B.shape.oldRight z ∧
        0 ≤ roundForm B.shape.keptLeft B.shape.keptRight z ∧
        0 ≤ roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z})
      ((isClosed_le hTc continuous_const).inter
        ((isClosed_le continuous_const (hf _ _)).inter
          ((isClosed_le continuous_const (hf _ _)).inter
            (isClosed_le continuous_const (hf _ _)))))
      (fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩)
      (fun z hz => ⟨Or.inl hz.1, Or.inl hz.2.1, Or.inl hz.2.2.1⟩)
      (fun z hz => ⟨hz.1.ne, hz.2.1.ne', hz.2.2.1.ne', hz.2.2.2.ne'⟩)
      fun z hz a b c e => ⟨lt_of_le_of_ne hz.1 a, lt_of_le_of_ne hz.2.1 b.symm,
        lt_of_le_of_ne hz.2.2.1 c.symm, lt_of_le_of_ne hz.2.2.2 e.symm⟩
    exact ⟨hreg, hχ.trans h3⟩
  · obtain ⟨h1, h2, h3⟩ := euler_thinCap P
    have hkept : ∀ z, roundForm B.shape.oldLeft B.shape.oldRight z ≤ 0 → ∀ t, 0 ≤ t → t ≤ η / 2 →
        0 < roundForm (B.shape.keptLeft + t) (B.shape.keptRight + t) z := fun z hz t ht ht' =>
      lt_of_not_ge fun h => hz.not_gt (thinForm_neg_of_roundForm P ht ht' h).2
    have hη := P.η_pos
    obtain ⟨hreg, hχ⟩ := key ((isOpen_lt (hf _ _) continuous_const).inter
        (isOpen_lt continuous_const hTc)) h2 h1
      (L := {z | roundForm B.shape.oldLeft B.shape.oldRight z ≤ 0 ∧ 0 ≤ thinForm B ν η z})
      ((isClosed_le (hf _ _) continuous_const).inter (isClosed_le continuous_const hTc))
      (fun z hz => ⟨hz.1.le, hz.2.le⟩)
      (fun z hz => ⟨Or.inr (Or.inl hz.1), Or.inr hz.2,
        Or.inl (by simpa using (hkept z hz.1 0 le_rfl (by linarith)).le)⟩)
      (fun z hz => ⟨hz.2.ne', hz.1.ne,
        by simpa using (hkept z hz.1.le 0 le_rfl (by linarith)).ne',
        (hkept z hz.1.le (η / 2) (by linarith) le_rfl).ne'⟩)
      fun z hz a b _ _ => ⟨lt_of_le_of_ne hz.1 b, lt_of_le_of_ne hz.2 a.symm⟩
    exact ⟨hreg, hχ.trans h3⟩
  · intro s t hst
    obtain ⟨h1, h2, h3⟩ := euler_keptCrescent P hst
    have hη := P.η_pos
    have hs : 0 ≤ s ∧ s ≤ η / 2 := by
      rcases hst with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> constructor <;> linarith
    obtain ⟨hreg, hχ⟩ := key ((isOpen_lt (hf _ _) continuous_const).inter
        (isOpen_lt continuous_const (hf _ _))) h2 h1
      (L := {z | roundForm (B.shape.keptLeft + s) (B.shape.keptRight + s) z ≤ 0 ∧
        0 ≤ roundForm (B.shape.keptLeft + t) (B.shape.keptRight + t) z})
      ((isClosed_le (hf _ _) continuous_const).inter (isClosed_le continuous_const (hf _ _)))
      (fun z hz => ⟨hz.1.le, hz.2.le⟩)
      (fun z hz => by
        obtain ⟨e1, e2⟩ := thinForm_neg_of_roundForm P hs.1 hs.2 hz.1
        refine ⟨Or.inl e1.le, Or.inl e2.le, ?_⟩
        rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (by simpa using hz.2)
        · exact Or.inr hz.2)
      (fun z hz => by
        obtain ⟨e1, e2⟩ := thinForm_neg_of_roundForm P hs.1 hs.2 hz.1.le
        rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨h1', h2'⟩ := hz
          simp only [mem_ofPred_eq, add_zero] at h1' h2'
          exact ⟨e1.ne, e2.ne', h2'.ne', h1'.ne⟩
        · obtain ⟨h1', h2'⟩ := hz
          simp only [mem_ofPred_eq, add_zero] at h1' h2'
          exact ⟨e1.ne, e2.ne', h1'.ne, h2'.ne'⟩)
      fun z hz _ _ c e => by
        rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨lt_of_le_of_ne hz.1 e, lt_of_le_of_ne hz.2 (by simpa using c.symm)⟩
        · exact ⟨lt_of_le_of_ne hz.1 (by simpa using c), lt_of_le_of_ne hz.2 e.symm⟩
    exact ⟨hreg, hχ.trans h3⟩

/-- A crossing of the two families is a common point of their circles. -/
theorem isCrossing_iff_thin {p : S} :
    IsCrossing (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) p ↔
      p ∈ circleSet B.coreCurve ∩ circleSet (thinFamily B ν η) := by
  constructor
  · rintro ⟨c, -, hp, hax⟩
    have h0 := hax 0 (by simp)
    rw [hp] at h0
    exact ⟨h0.1.2 Complex.zero_im, h0.2.2 Complex.zero_re⟩
  · exact fun h => MOV.exists_isCrossingChart_of_crosses hb hc (crosses_core_thinFamily P) h

omit hc hb in
/-- The common points of the two families are finite. -/
theorem finite_inter_thin : (circleSet B.coreCurve ∩ circleSet (thinFamily B ν η)).Finite := by
  refine (finite_iUnion fun l => (ncard_core_inter_thinFamily_le P l).1).subset ?_
  rintro p ⟨h1, h2⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h1
  obtain ⟨j, hj⟩ := mem_iUnion.1 h2
  obtain rfl := eq_of_mem_thinFamily P hi hj
  exact mem_iUnion.2 ⟨i, hi, hj⟩

omit hc hb in
/-- The kept circle and its translate meet in two points. -/
theorem ncard_kept_inter :
    (range (B.coreCurve B.kept) ∩ range (thinFamily B ν η B.kept)).ncard = 2 := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have := P.η_le; have := P.η_pos
  have hin : ∀ {a b : ℝ}, a < b → a ∈ B.shape.axis (8 * B.δ) → b ∈ B.shape.axis (8 * B.δ) →
      roundCircle a b ⊆ B.domain := fun {a b} hab ha hb => range_roundCurve hab ▸
    (B.range_roundCurve_subset_window hab ha hb).trans B.window_subset
  obtain ⟨u, v, hv, hmeet⟩ := exists_roundForm_meet (x := B.shape.keptLeft)
    (y := B.shape.keptRight) (x' := B.shape.keptLeft + η / 2) (y' := B.shape.keptRight + η / 2)
    (by linarith) (by linarith) (by linarith)
  rw [range_coreCurve_round.2, thinFamily_kept, range_comp, range_roundCurve (by linarith),
    ← B.isDisc.injOn.image_inter
      (hin B.shape.kept_lt (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
        (Or.inr ⟨by linarith, by linarith⟩))
      (hin (by linarith) (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
        (Or.inr ⟨by linarith, by linarith⟩))]
  rw [(B.isDisc.injOn.mono (inter_subset_left.trans
    (hin B.shape.kept_lt (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
      (Or.inr ⟨by linarith, by linarith⟩)))).ncard_image,
    show roundCircle B.shape.keptLeft B.shape.keptRight ∩
      roundCircle (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) =
        {(⟨u, v⟩ : ℂ), ⟨u, -v⟩} from Set.ext fun z => hmeet z]
  exact ncard_pair fun e => by have := congrArg Complex.im e; simp only at this; linarith

omit hc hb in
/-- At a crossing on the kept circle the other two forms have their signs. -/
theorem exists_window_kept {p : S} (hp : p ∈ range (B.coreCurve B.kept)) :
    ∃ z ∈ B.window, B.chart z = p ∧ thinForm B ν η z < 0 ∧
      0 < roundForm B.shape.oldLeft B.shape.oldRight z := by
  obtain ⟨z, hz, rfl⟩ := (range_subset_pants P).1 (Or.inr rfl) |>.1 hp
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have := P.η_pos
  rw [range_coreCurve_round.2] at hp
  have h0 : roundForm B.shape.keptLeft B.shape.keptRight z = 0 :=
    (B.isDisc.injOn.mem_image_iff (range_roundCurve B.shape.kept_lt ▸
      (B.range_roundCurve_subset_window B.shape.kept_lt
        (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
        (Or.inr ⟨by linarith, by linarith⟩)).trans B.window_subset) (B.window_subset hz)).1 hp
  exact ⟨z, hz, rfl, thinForm_neg_of_roundForm P (t := 0) le_rfl (by linarith)
    (by simpa using h0.le)⟩

omit hc hb in
/-- At a crossing on the old circle both kept forms are positive. -/
theorem exists_window_slid {p : S} (hp : p ∈ range (B.coreCurve B.slid)) :
    ∃ z ∈ B.window, B.chart z = p ∧ 0 < roundForm B.shape.keptLeft B.shape.keptRight z ∧
      0 < roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z := by
  obtain ⟨z, hz, rfl⟩ := (range_subset_pants P).1 (Or.inl rfl) |>.1 hp
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have := P.η_pos
  rw [range_coreCurve_round.1] at hp
  have h0 : roundForm B.shape.oldLeft B.shape.oldRight z = 0 :=
    (B.isDisc.injOn.mem_image_iff (range_roundCurve B.shape.old_lt ▸
      (B.range_roundCurve_subset_window B.shape.old_lt
        (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
        (Or.inl (Or.inr ⟨by linarith, by linarith⟩))).trans B.window_subset)
      (B.window_subset hz)).1 hp
  have hpos : ∀ t, 0 ≤ t → t ≤ η / 2 →
      0 < roundForm (B.shape.keptLeft + t) (B.shape.keptRight + t) z := fun t ht ht' =>
    lt_of_not_ge fun h => (thinForm_neg_of_roundForm P ht ht' h).2.ne' h0
  exact ⟨z, hz, rfl, by simpa using hpos 0 le_rfl (by linarith), hpos _ (by linarith) le_rfl⟩

/-- **Recognition.**  A function of the insides on the pants that is known near the crossings and
has regions of total zero is a null domain. -/
theorem exists_isNullDomain_thinPants {l : Fin d} {O : Set S}
    (hO : ∀ y ∈ O, thinDomain B ν η l y = 0) (hlp : l = B.slid ∨ l = B.kept)
    {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (fun k => range (B.coreCurve k)) ∩ torus fun k =>
      range (thinFamily B ν η k))
    {e n m : Fin d → ℤ}
    (hside : ∀ i p, p ∈ range (B.coreCurve i) → p ∈ range (thinFamily B ν η i) →
      IsSideSum B.coreCurve (thinFamily B ν η) (thinDomain B ν η l) i i p (e i) (n i) (m i))
    (hmean : ∀ i, i ≠ B.kept → (e i : ℚ) + ((n i : ℚ) + m i) / 2 = 0)
    {κ : Type} [Fintype κ] {Q : κ → Set ℂ}
    (hR : ∀ s, B.chart '' Q s ∈ regions (range ∘ B.coreCurve) (range ∘ thinFamily B ν η))
    (hQw : ∀ s, Q s ⊆ B.window) (hd : ∀ s t z, z ∈ Q s → z ∈ Q t → s = t)
    {v : κ → ℤ} (hv : ∀ s, ∀ z ∈ Q s, thinDomain B ν η l (B.chart z) = v s)
    (hcover : ∀ z ∈ B.window,
      B.chart z ∈ offCurves (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) →
      thinDomain B ν η l (B.chart z) ≠ 0 → ∃ s, z ∈ Q s)
    (hχ : ∑ s, (v s : ℚ) * eulerCharacteristic ↥(B.chart '' Q s) = 0) :
    ∃ n' m' : Fin d → ℤ, (∀ k, n' k = n k ∨ n' k = -n k) ∧ (∀ k, m' k = m k ∨ m' k = -m k) ∧
      IsNullDomain B.coreCurve (thinFamily B ν η) O x (thinDomain B ν η l) n' m' := by
  classical
  have hab := crosses_core_thinFamily P
  have hconst : ∀ z ∉ (⋃ k, range (B.coreCurve k)) ∪ ⋃ k, range (thinFamily B ν η k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (B.coreCurve k)) ∪
        ⋃ k, range (thinFamily B ν η k))ᶜ z, thinDomain B ν η l w = thinDomain B ν η l z :=
    fun z hz w hw => isPreconnected_connectedComponentIn.constant
      (fun y hy => (continuousWithinAt_const (b := thinDomain B ν η l y)).congr_of_eventuallyEq
        (nhdsWithin_le_nhds
          (eventually_thinDomain_eq P hc hb l (connectedComponentIn_subset _ _ hy))) rfl) hw
      (mem_connectedComponentIn hz)
  set X := (finite_inter_thin P).toFinset with hX
  have hXiff : ∀ p, p ∈ X ↔ IsCrossing (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) p :=
    fun p => by rw [hX, Set.Finite.mem_toFinset, isCrossing_iff_thin P hc hb]
  set q : ℚ := e B.kept + ((n B.kept : ℚ) + m B.kept) / 2 with hq
  have hpm : ∀ i p, p ∈ range (B.coreCurve i) → p ∈ range (thinFamily B ν η i) →
      pointMeasureAt (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) (thinDomain B ν η l) p =
        if i = B.kept then q else 0 := by
    intro i p hi hi'
    rw [(hside i p hi hi').pointMeasureAt_eq hb hc hconst
      ((hXiff p).1 ((finite_inter_thin P).mem_toFinset.2
        ⟨mem_iUnion.2 ⟨i, hi⟩, mem_iUnion.2 ⟨i, hi'⟩⟩))]
    split_ifs with h
    · subst h; rfl
    · exact hmean i h
  have hpoint : pointMeasure (range ∘ B.coreCurve) (range ∘ thinFamily B ν η)
      (thinDomain B ν η l) x = q := by
    obtain ⟨⟨T, hT, hTx⟩, T', hT', hT'x⟩ := hx
    rw [pointMeasure, ← hTx, SymmetricProductSpace.points_mk, ← Fin.univ_val_map,
      Multiset.map_map]
    change ∑ i, _ = q
    rw [Finset.sum_congr rfl fun i _ => ?_, Finset.sum_ite_eq' Finset.univ B.kept fun _ => q,
      if_pos (Finset.mem_univ _)]
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hT'x.trans hTx.symm)
    have hi : T i ∈ range (thinFamily B ν η (σ i)) := by
      have e : T i = T' (σ i) := by simpa using congrFun hσ i
      exact e ▸ hT' (σ i)
    rw [← eq_of_mem_thinFamily P (hT i) hi] at hi
    exact hpm i _ (hT i) hi
  have hsum : ∑ p ∈ X,
      pointMeasureAt (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) (thinDomain B ν η l) p =
        2 * q := by
    have hfin := (ncard_core_inter_thinFamily_le P B.kept).1
    rw [← Finset.sum_subset (s₁ := hfin.toFinset)]
    · rw [Finset.sum_congr rfl fun p hp => by
        rw [hpm B.kept p (hfin.mem_toFinset.1 hp).1 (hfin.mem_toFinset.1 hp).2, if_pos rfl],
        Finset.sum_const, ← Set.ncard_eq_toFinset_card _ hfin, ncard_kept_inter P]
      ring
    · intro p hp
      rw [hX, Set.Finite.mem_toFinset]
      exact ⟨mem_iUnion.2 ⟨_, (hfin.mem_toFinset.1 hp).1⟩,
        mem_iUnion.2 ⟨_, (hfin.mem_toFinset.1 hp).2⟩⟩
    · intro p hp hp'
      rw [hX, Set.Finite.mem_toFinset] at hp
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp.1
      obtain ⟨j, hj⟩ := mem_iUnion.1 hp.2
      obtain rfl := eq_of_mem_thinFamily P hi hj
      rw [hpm i p hi hj, if_neg]
      rintro rfl
      exact hp' (hfin.mem_toFinset.2 ⟨hi, hj⟩)
  refine FloerAnalysis.HS.exists_isNullDomain hb hc hab (crosses_swap hab)
    (fun z hz => eventually_thinDomain_eq P hc hb l hz) hO (n := n) (m := m)
    (fun i j p hi hj => ?_) hx (R := fun s => B.chart '' Q s) hR (fun s t h => ?_)
    (v := v) (fun s y hy => ?_) (fun y hy hne => ?_) hXiff ?_
  · obtain rfl := eq_of_mem_thinFamily P hi hj
    exact ⟨_, hside i p hi hj⟩
  · obtain ⟨_, ⟨z, hz, rfl⟩⟩ : (B.chart '' Q s).Nonempty := by
      obtain ⟨y, hy, he⟩ := hR s
      exact ⟨y, he ▸ mem_connectedComponentIn hy⟩
    obtain ⟨z', hz', hzz⟩ := (Set.ext_iff.1 h (B.chart z)).1 (mem_image_of_mem _ hz)
    rw [B.isDisc.injOn (B.window_subset (hQw t hz')) (B.window_subset (hQw s hz)) hzz] at hz'
    exact hd s t z hz hz'
  · obtain ⟨z, hz, rfl⟩ := hy
    exact hv s z hz
  · obtain ⟨z, hz, rfl⟩ : y ∈ B.chart '' B.window :=
      by_contra fun h => hne ((thinDomain_eq_zero l).1 hlp h)
    exact (hcover z hz hy hne).imp fun s hs => mem_image_of_mem _ hs
  · rw [hχ, hsum, hpoint]
    ring

omit hc hb in
/-- The value of a domain of the pants in the window. -/
theorem thinDomain_chart {z : ℂ} (hz : z ∈ B.window) :
    thinDomain B ν η B.slid (B.chart z) = (if thinForm B ν η z < 0 then 1 else 0) -
        (if roundForm B.shape.oldLeft B.shape.oldRight z < 0 then 1 else 0) -
        (if roundForm B.shape.keptLeft B.shape.keptRight z < 0 then 1 else 0) ∧
    thinDomain B ν η B.kept (B.chart z) =
      (if roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z < 0 then 1 else 0) -
        (if roundForm B.shape.keptLeft B.shape.keptRight z < 0 then 1 else 0) := by
  have hins : ∀ a b, insideIndicator B.chart B.window a b (B.chart z) =
      if roundForm a b z < 0 then 1 else 0 := fun a b =>
    insideIndicator_apply (B.isDisc.injOn.mono B.window_subset) hz
  constructor
  · simp only [thinDomain, ↓reduceIte, thinSide_slid_apply P hz, coreSide, B.kept_ne, hins]
  · simp only [thinDomain, thinSide, coreSide, B.kept_ne, ↓reduceIte, hins, sub_zero]

omit hc hb in
/-- Off the pants a domain of the pants is no side at a crossing. -/
theorem isSideSum_thinPants_band {l : Fin d} (hlp : l = B.slid ∨ l = B.kept) {i : Fin d}
    (hi : ¬(i = B.slid ∨ i = B.kept)) {p : S} (hp : p ∈ range (B.coreCurve i))
    (hp' : p ∈ range (thinFamily B ν η i)) :
    IsSideSum B.coreCurve (thinFamily B ν η) (thinDomain B ν η l) i i p 0 0 0 := by
  have hband := (range_subset_pants P (l := i)).2 hi
  obtain ⟨hg, hh⟩ := isSideIndicator_band P (not_or.1 hi).1 (not_or.1 hi).2
  refine ⟨_, _, _, B.isBandFamily_shell.isBandSystem.isOpen_image i bandStrip
    (isOpen_univ.prod isOpen_Ioo) subset_rfl, hband.1.1 hp, hp, hp', hg, hh, fun y hy _ _ => ?_⟩
  rw [(thinDomain_eq_zero l).1 hlp (disjoint_left.1 hband.2 hy)]
  ring

/-- **The kept domain is null.** -/
theorem exists_isNullDomain_thinKept {O : Set S} (hO : ∀ y ∈ O, thinDomain B ν η B.kept y = 0)
    {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (fun k => range (B.coreCurve k)) ∩ torus fun k =>
      range (thinFamily B ν η k)) :
    ∃ n m : Fin d → ℤ,
      (∀ k, n k = (Pi.single B.kept (-1) : Fin d → ℤ) k ∨
        n k = -(Pi.single B.kept (-1) : Fin d → ℤ) k) ∧
      (∀ k, m k = (Pi.single B.kept 1 : Fin d → ℤ) k ∨
        m k = -(Pi.single B.kept 1 : Fin d → ℤ) k) ∧
      IsNullDomain B.coreCurve (thinFamily B ν η) O x (thinDomain B ν η B.kept) n m := by
  have hη := P.η_pos
  obtain ⟨-, -, hA⟩ := thinRegions P
  obtain ⟨hH, hHW⟩ := isCompact_hull P
  set A : Bool → Set ℂ := fun s =>
    {z | roundForm (B.shape.keptLeft + bif s then η / 2 else 0)
        (B.shape.keptRight + bif s then η / 2 else 0) z < 0 ∧
      0 < roundForm (B.shape.keptLeft + bif s then 0 else η / 2)
        (B.shape.keptRight + bif s then 0 else η / 2) z} with hAdef
  have hAW : ∀ s, A s ⊆ B.window := fun s z hz => hHW (by
    obtain ⟨e1, e2⟩ := thinForm_neg_of_roundForm P (t := bif s then η / 2 else 0)
      (by cases s <;> (simp; try linarith)) (by cases s <;> (simp; try linarith)) hz.1.le
    refine ⟨Or.inl e1.le, Or.inl e2.le, ?_⟩
    cases s
    · exact Or.inr hz.2.le
    · exact Or.inl (by simpa using hz.2.le))
  refine exists_isNullDomain_thinPants P hc hb hO (Or.inr rfl) hx (e := 0)
    (n := Pi.single B.kept (-1)) (m := Pi.single B.kept 1) (fun i p hi hi' => ?_)
    (fun i hi => by simp [hi]) (Q := A) (fun s => ?_) hAW (fun s t z hs ht => ?_)
    (v := fun s => bif s then 1 else -1) (fun s z hz => ?_) (fun z hz hoff hne => ?_) ?_
  · by_cases hip : i = B.slid ∨ i = B.kept
    swap
    · simpa [(not_or.1 hip).2] using isSideSum_thinPants_band P (Or.inr rfl) hip hi hi'
    obtain ⟨hg, hh⟩ := isSideIndicator_pants P hip
    rcases hip with rfl | rfl
    · obtain ⟨z, hz, rfl, h0, h1⟩ := exists_window_slid P hi
      have hU : IsOpen (B.window ∩ ({w | 0 < roundForm B.shape.keptLeft B.shape.keptRight w} ∩
          {w | 0 < roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) w})) :=
        B.isOpen_window.inter ((isOpen_lt continuous_const (by unfold roundForm; fun_prop)).inter
          (isOpen_lt continuous_const (by unfold roundForm; fun_prop)))
      refine ⟨_, _, _, (B.isDisc.isOpen_image B.isOpen_window B.window_subset).inter
          (B.isDisc.isOpen_image hU (inter_subset_left.trans B.window_subset)),
        ⟨mem_image_of_mem _ hz, mem_image_of_mem _ ⟨hz, h0, h1⟩⟩, hi, hi',
        isSideIndicator_inter hg
          (B.isDisc.isOpen_image hU (inter_subset_left.trans B.window_subset)),
        isSideIndicator_inter hh
          (B.isDisc.isOpen_image hU (inter_subset_left.trans B.window_subset)),
        ?_⟩
      rintro _ ⟨-, w, ⟨hw, h0', h1'⟩, rfl⟩ - -
      rw [(thinDomain_chart P hw).2, if_neg (lt_asymm h1'), if_neg (lt_asymm h0')]
      simp [B.kept_ne.symm]
    · refine ⟨_, _, _, B.isDisc.isOpen_image B.isOpen_window B.window_subset,
        (range_subset_pants P).1 (Or.inr rfl) |>.1 hi, hi, hi', hg, hh, fun y _ _ _ => ?_⟩
      simp [thinDomain, B.kept_ne]
      ring
  · cases s
    · simpa [hAdef] using (hA 0 (η / 2) (Or.inr ⟨rfl, rfl⟩)).1
    · simpa [hAdef] using (hA (η / 2) 0 (Or.inl ⟨rfl, rfl⟩)).1
  · cases s <;> cases t <;> first | rfl | exact absurd hs.1 (lt_asymm ht.2)
  · rw [(thinDomain_chart P (hAW s hz)).2]
    cases s <;> simp only [hAdef, mem_ofPred_eq, cond_false, cond_true, add_zero] at hz ⊢
    · rw [if_neg (lt_asymm hz.2), if_pos hz.1]; rfl
    · rw [if_pos hz.1, if_neg (lt_asymm hz.2)]; rfl
  · obtain ⟨-, -, c, e⟩ := (chart_mem_offCurves_iff P hz).1 hoff
    rw [(thinDomain_chart P hz).2] at hne
    rcases c.lt_or_gt with c | c <;> rcases e.lt_or_gt with e | e
    · simp [c, e] at hne
    · exact ⟨false, by simpa [hAdef] using And.intro c e⟩
    · exact ⟨true, by simpa [hAdef] using And.intro e c⟩
    · simp [lt_asymm c, lt_asymm e] at hne
  · have e1 := (hA (η / 2) 0 (Or.inl ⟨rfl, rfl⟩)).2
    have e2 := (hA 0 (η / 2) (Or.inr ⟨rfl, rfl⟩)).2
    rw [Fintype.sum_bool]
    simp only [cond_true, cond_false]
    erw [e1, e2]
    norm_num

/-- **The slid domain is null.** -/
theorem exists_isNullDomain_thinSlid {O : Set S} (hO : ∀ y ∈ O, thinDomain B ν η B.slid y = 0)
    {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (fun k => range (B.coreCurve k)) ∩ torus fun k =>
      range (thinFamily B ν η k)) :
    ∃ n m : Fin d → ℤ,
      (∀ k, n k = (Pi.single B.kept (-1) + Pi.single B.slid (-1) : Fin d → ℤ) k ∨
        n k = -(Pi.single B.kept (-1) + Pi.single B.slid (-1) : Fin d → ℤ) k) ∧
      (∀ k, m k = (Pi.single B.slid 1 : Fin d → ℤ) k ∨
        m k = -(Pi.single B.slid 1 : Fin d → ℤ) k) ∧
      IsNullDomain B.coreCurve (thinFamily B ν η) O x (thinDomain B ν η B.slid) n m := by
  have hη := P.η_pos
  obtain ⟨⟨rR, xR⟩, ⟨rB, xB⟩, hA⟩ := thinRegions P
  obtain ⟨rA, xA⟩ := hA (η / 2) 0 (Or.inl ⟨rfl, rfl⟩)
  rw [add_zero, add_zero] at rA xA
  obtain ⟨hH, hHW⟩ := isCompact_hull P
  have hkept : ∀ {z}, roundForm B.shape.oldLeft B.shape.oldRight z < 0 →
      0 < roundForm B.shape.keptLeft B.shape.keptRight z := fun {z} hz =>
    lt_of_not_ge fun h => lt_asymm hz
      (thinForm_neg_of_roundForm P (t := 0) le_rfl (by linarith) (by simpa using h)).2
  have hk₁ : ∀ {z}, roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z < 0 →
      thinForm B ν η z < 0 ∧ 0 < roundForm B.shape.oldLeft B.shape.oldRight z := fun hz =>
    thinForm_neg_of_roundForm P (by linarith) le_rfl hz.le
  set Q : Fin 3 → Set ℂ := ![{z : ℂ | thinForm B ν η z < 0 ∧
      0 < roundForm B.shape.oldLeft B.shape.oldRight z ∧
      0 < roundForm B.shape.keptLeft B.shape.keptRight z ∧
      0 < roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z},
    {z : ℂ | roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z < 0 ∧
      0 < roundForm B.shape.keptLeft B.shape.keptRight z},
    {z : ℂ | roundForm B.shape.oldLeft B.shape.oldRight z < 0 ∧ 0 < thinForm B ν η z}] with hQ
  have hQW : ∀ s, Q s ⊆ B.window := fun s z hz => hHW (by
    fin_cases s
    · exact ⟨Or.inl hz.1.le, Or.inl hz.2.1.le, Or.inl hz.2.2.1.le⟩
    · exact ⟨Or.inl (hk₁ hz.1).1.le, Or.inl (hk₁ hz.1).2.le, Or.inl hz.2.le⟩
    · exact ⟨Or.inr (Or.inl hz.1.le), Or.inr hz.2.le, Or.inl (hkept hz.1).le⟩)
  refine exists_isNullDomain_thinPants P hc hb hO (Or.inl rfl) hx (e := Pi.single B.kept 1)
    (n := Pi.single B.kept (-1) + Pi.single B.slid (-1)) (m := Pi.single B.slid 1)
    (fun i p hi hi' => ?_) (fun i hi => ?_) (Q := Q) (fun s => ?_) hQW (fun s t z hs ht => ?_)
    (v := ![1, 1, -1]) (fun s z hz => ?_) (fun z hz hoff hne => ?_) ?_
  · by_cases hip : i = B.slid ∨ i = B.kept
    swap
    · simpa [(not_or.1 hip).1, (not_or.1 hip).2] using
        isSideSum_thinPants_band P (Or.inl rfl) hip hi hi'
    obtain ⟨hg, hh⟩ := isSideIndicator_pants P hip
    rcases hip with rfl | rfl
    · obtain ⟨z, hz, rfl, h0, -⟩ := exists_window_slid P hi
      have hU : IsOpen (B.window ∩ {w | 0 < roundForm B.shape.keptLeft B.shape.keptRight w}) :=
        B.isOpen_window.inter (isOpen_lt continuous_const (by unfold roundForm; fun_prop))
      have hUi := B.isDisc.isOpen_image hU (inter_subset_left.trans B.window_subset)
      refine ⟨_, _, _, (B.isDisc.isOpen_image B.isOpen_window B.window_subset).inter hUi,
        ⟨mem_image_of_mem _ hz, mem_image_of_mem _ ⟨hz, h0⟩⟩, hi, hi',
        isSideIndicator_inter hg hUi, isSideIndicator_inter hh hUi, ?_⟩
      rintro _ ⟨-, w, ⟨hw, h0'⟩, rfl⟩ - -
      have hz0 : coreSide B B.kept (B.chart w) = 0 := by
        rw [coreSide, if_neg B.kept_ne, if_pos rfl,
          insideIndicator_apply (B.isDisc.injOn.mono B.window_subset) hw, if_neg (lt_asymm h0')]
      simp [thinDomain, hz0, B.kept_ne.symm]
      ring
    · obtain ⟨z, hz, rfl, h0, h1⟩ := exists_window_kept P hi
      have hU : IsOpen (B.window ∩ ({w | thinForm B ν η w < 0} ∩
          {w | 0 < roundForm B.shape.oldLeft B.shape.oldRight w})) := by
        refine B.isOpen_window.inter ((isOpen_lt ?_ continuous_const).inter
          (isOpen_lt continuous_const (by unfold roundForm; fun_prop)))
        unfold thinForm
        exact (((Complex.continuous_re.sub continuous_const).mul
          (Complex.continuous_re.sub continuous_const)).mul
          (P.contDiff_slidProfile.continuous.comp Complex.continuous_re)).add
            (Complex.continuous_im.pow 2)
      have hUi := B.isDisc.isOpen_image hU (inter_subset_left.trans B.window_subset)
      refine ⟨_, _, _, (B.isDisc.isOpen_image B.isOpen_window B.window_subset).inter hUi,
        ⟨mem_image_of_mem _ hz, mem_image_of_mem _ ⟨hz, h0, h1⟩⟩, hi, hi',
        isSideIndicator_inter hg hUi, isSideIndicator_inter hh hUi, ?_⟩
      rintro _ ⟨-, w, ⟨hw, h0', h1'⟩, rfl⟩ - -
      have hz0 : coreSide B B.kept (B.chart w) =
          if roundForm B.shape.keptLeft B.shape.keptRight w < 0 then 1 else 0 := by
        rw [coreSide, if_neg B.kept_ne, if_pos rfl,
          insideIndicator_apply (B.isDisc.injOn.mono B.window_subset) hw]
      simp only [mem_ofPred_eq] at h0' h1'
      rw [(thinDomain_chart P hw).1, if_pos h0', if_neg (lt_asymm h1'), ← hz0]
      simp [B.kept_ne]
      ring
  · by_cases h : i = B.slid
    · subst h; simp [B.kept_ne.symm]
    · simp [hi, h]
  · fin_cases s
    exacts [rR, rA, rB]
  · fin_cases s <;> fin_cases t
    exacts [rfl, absurd ht.1 (lt_asymm hs.2.2.2), absurd ht.1 (lt_asymm hs.2.1),
      absurd hs.1 (lt_asymm ht.2.2.2), rfl, absurd ht.1 (lt_asymm (hk₁ hs.1).2),
      absurd hs.1 (lt_asymm ht.2.1), absurd hs.1 (lt_asymm (hk₁ ht.1).2), rfl]
  · rw [(thinDomain_chart P (hQW s hz)).1]
    fin_cases s
    · rw [if_pos hz.1, if_neg (lt_asymm hz.2.1), if_neg (lt_asymm hz.2.2.1)]; rfl
    · rw [if_pos (hk₁ hz.1).1, if_neg (lt_asymm (hk₁ hz.1).2), if_neg (lt_asymm hz.2)]; rfl
    · rw [if_neg (lt_asymm hz.2), if_pos hz.1, if_neg (lt_asymm (hkept hz.1))]; rfl
  · obtain ⟨a, b, c, e⟩ := (chart_mem_offCurves_iff P hz).1 hoff
    rw [(thinDomain_chart P hz).1] at hne
    rcases c.lt_or_gt with c | c
    · obtain ⟨h1, h2⟩ := thinForm_neg_of_roundForm P (t := 0) le_rfl (by linarith)
        (z := z) (by simpa using c.le)
      simp [c, h1, lt_asymm h2] at hne
    rcases b.lt_or_gt with b | b <;> rcases a.lt_or_gt with a | a
    · simp [a, b, lt_asymm c] at hne
    · exact ⟨2, b, a⟩
    · rcases e.lt_or_gt with e | e
      exacts [⟨1, e, c⟩, ⟨0, a, b, c, e⟩]
    · simp [lt_asymm a, lt_asymm b, lt_asymm c] at hne
  · rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val]
    erw [xR, xA, xB]
    norm_num

end FloerTheory.Slide

end
