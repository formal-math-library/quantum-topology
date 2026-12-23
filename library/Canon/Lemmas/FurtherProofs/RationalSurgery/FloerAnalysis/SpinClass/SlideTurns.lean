/-
The turns of lifts pass from the cores of a slide model to the slid family.
-/
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings
import Canon.Lemmas.FloerAnalysis.HS.SlideTopCorners
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.PlaneHoles
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.RoundTurns
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.TriangleClassOfCoordinates

/-!
# Turns along the slid family

The slid family of a model is given by graphs in the bands about the cores off the pants and by
two round circles on them.  On the pants less small discs about the two top corners the normal
coordinate of a lift with the turns along the sides of the kept and old circles turns twice the
other way round each of those holes and twice round each corner.  The moved kept circle holds the
first hole and its corner on the outer side only, the slid one both holes and the kept corner, so
the lift has the turns along their sides as well.

## Main definitions

* `FloerAnalysis.HS.SlideBase.CornerPoints`: two points of the plane over the corners on the pants.
* `FloerAnalysis.HS.SlideBase.slidBand`, `slidWave`: coordinates for the slid family.
* `FloerAnalysis.HS.SlideBase.turnRegion`: a compact set with all the lines beside the circles.

## Main results

* `FloerAnalysis.HS.SlideBase.graphCoordinates_shell`, `graphCoordinates_slidBand`
* `FloerAnalysis.HS.SlideBase.carriesTurns`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function PoleDegree EulerVect FloerAnalysis.Isotopy FloerAnalysis.SpinClass
  FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.HS

open _root_.FloerAnalysis _root_.FloerAnalysis.HS
open FurtherProofs.RationalSurgery

/-- The distance of two points of the axis. -/
theorem dist_ofReal_ofReal (a b : ℝ) : dist (a : ℂ) b = |a - b| := by
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- The radius at a small height. -/
theorem roundRadius_bounds {R δ e : ℝ} (hR : 0 < R) (hδ : 0 < δ) (he : 0 ≤ e) (h : δ * e ≤ R) :
    (R + δ * e ≤ roundRadius R δ e ∧ roundRadius R δ e ≤ R + 2 * (δ * e)) ∧
      R - δ * e ≤ roundRadius R δ (-e) ∧ roundRadius R δ (-e) ≤ R - δ * e / 2 := by
  have h0 : 0 ≤ δ * e := mul_nonneg hδ.le he
  have h1 : R ≤ Real.sqrt (R ^ 2 + (δ * e) ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h2 : Real.sqrt (R ^ 2 + (δ * e) ^ 2) ≤ R + δ * e / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  simp only [roundRadius, mul_neg, neg_sq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Two circles apart on the axis, narrowed, and small discs about points on them are apart. -/
theorem four_discs {zk zo : ℂ} {a b A A' η ε : ℝ} (hA : 0 < A) (hA' : 0 < A') (hzk : dist zk (a :
    ℂ) = A)
    (hzo : dist zo (b : ℂ) = A') (hε0 : 0 ≤ ε) (hε : ε < η) (hgap : A + A' + 2 * η ≤ a - b) {i m :
        Fin 4}
    (hne : i ≠ m) :
    ![A - η, A' - η, ε, ε] i + ![A - η, A' - η, ε, ε] m <
      dist (![(a : ℂ), b, zk, zo] i) (![(a : ℂ), b, zk, zo] m) := by
  have e0 : dist (a : ℂ) b = a - b := by rw [dist_ofReal_ofReal]; exact abs_of_nonneg (by linarith)
  have e1 := dist_triangle (a : ℂ) zo b
  have e2 := dist_triangle (a : ℂ) zk b
  have e3 := dist_triangle (a : ℂ) zk zo
  have e4 := dist_triangle (a : ℂ) zo b
  rw [hzo, e0] at e1
  rw [dist_comm (a : ℂ) zk, hzk, e0] at e2
  rw [dist_comm (a : ℂ) zk, hzk] at e3
  fin_cases i <;> fin_cases m <;> first
    | exact absurd rfl hne
    | (simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceFinMk, dist_comm (a : ℂ) zk, dist_comm (b : ℂ) zo, dist_comm (b
            : ℂ) zk,
        dist_comm (b : ℂ) (a : ℂ), dist_comm zo (a : ℂ), dist_comm zo zk, e0, hzk, hzo]
       linarith)

namespace SlideBase

open _root_.FloerAnalysis.HS.SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- Coordinates about the slid family: round bands on the pants, the bands elsewhere. -/
def slidBand (l : Fin D.d) : ℝ × ℝ → D.Surface :=
  if l = B.kept ∨ l = B.slid then
    roundBand B.chart ((B.movingLeft 1 l + B.movingRight 1 l) / 2)
      ((B.movingRight 1 l - B.movingLeft 1 l) / 2) (B.δ / 100)
  else B.shell l

/-- The heights of the slid family in these coordinates. -/
def slidWave (l : Fin D.d) : ℝ → ℝ :=
  if l = B.kept ∨ l = B.slid then fun _ => 0 else wave (1 / 8, 0)

/-- The pants narrowed by half a unit at the holes. -/
def pantsRegion : Set ℂ :=
  closedBall (((B.shape.outLeft + B.shape.outRight) / 2 : ℝ) : ℂ)
      ((B.shape.outRight - B.shape.outLeft) / 2) \
    (ball (((B.shape.keptLeft + B.shape.keptRight) / 2 : ℝ) : ℂ)
        ((B.shape.keptRight - B.shape.keptLeft) / 2 - B.δ / 2) ∪
      ball (((B.shape.oldLeft + B.shape.oldRight) / 2 : ℝ) : ℂ)
        ((B.shape.oldRight - B.shape.oldLeft) / 2 - B.δ / 2))

/-- The centres of the four holes of the pants less the corners. -/
def holeCentre (zk zo : ℂ) : Fin 4 → ℂ :=
  ![(((B.shape.keptLeft + B.shape.keptRight) / 2 : ℝ) : ℂ),
    (((B.shape.oldLeft + B.shape.oldRight) / 2 : ℝ) : ℂ), zk, zo]

/-- The radii of the four holes. -/
def holeRadius (ε : ℝ) : Fin 4 → ℝ :=
  ![(B.shape.keptRight - B.shape.keptLeft) / 2 - B.δ / 2,
    (B.shape.oldRight - B.shape.oldLeft) / 2 - B.δ / 2, ε, ε]

/-- The pants and the wide bands. -/
def turnRegion : Set D.Surface :=
  B.chart '' B.pantsRegion ∪ ⋃ l, B.shell l '' (univ ×ˢ Icc (-(3 / 4)) (3 / 4))

/-- The ends of the moved circles. -/
theorem moving_one :
    B.movingLeft 1 B.kept = B.shape.keptLeft + B.δ / 8 ∧
      B.movingRight 1 B.kept = B.shape.keptRight + B.δ / 8 ∧
      B.movingLeft 1 B.slid = B.shape.oldLeft + B.δ / 8 ∧
      B.movingRight 1 B.slid = B.shape.outRight - B.δ / 8 := by
  simp [movingLeft, movingRight, B.kept_ne.symm]

/-- Near the circles on the pants the coordinates are in the window. -/
theorem roundPoint_mem_window {l : Fin D.d} (t : ℝ) {y : ℝ} (hy : |y| ≤ 2) :
    roundPoint ((B.movingLeft 1 l + B.movingRight 1 l) / 2)
      ((B.movingRight 1 l - B.movingLeft 1 l) / 2) (B.δ / 100) (t, y) ∈ B.window := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  set a := B.movingLeft 1 l with ha
  set b := B.movingRight 1 l with hb
  have hab : a < b := (B.movingLeft_spec 1 l).1
  have hR : 0 < (b - a) / 2 := by linarith
  have hρ := roundRadius_pos (δ := B.δ / 100) hR y
  obtain ⟨hlo, hhi⟩ := abs_le.1 (abs_roundRadius_sub_le hR (by linarith : 0 < B.δ / 100) hy)
  refine B.range_roundCurve_subset_window (a := (a + b) / 2 - roundRadius ((b - a) / 2) (B.δ / 100)
      y)
    (b := (a + b) / 2 + roundRadius ((b - a) / 2) (B.δ / 100) y) (by linarith) ?_ ?_ ?_
  · obtain rfl | hl := eq_or_ne l B.kept
    · simp only [ha, hb, B.moving_one] at *
      exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    · simp only [ha, hb, movingLeft, movingRight, if_neg hl, Real.smoothTransition.one, sub_self,
        zero_mul, one_mul, zero_add] at *
      exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
  · obtain rfl | hl := eq_or_ne l B.kept
    · simp only [ha, hb, B.moving_one] at *
      exact Or.inr ⟨by linarith, by linarith⟩
    · simp only [ha, hb, movingLeft, movingRight, if_neg hl, Real.smoothTransition.one, sub_self,
        zero_mul, one_mul, zero_add] at *
      exact Or.inr ⟨by linarith, by linarith⟩
  · rw [range_roundCurve (by linarith)]
    simp only [roundCircle, mem_ofPred_eq, roundForm_eq_norm]
    rw [show ((a + b) / 2 - roundRadius ((b - a) / 2) (B.δ / 100) y +
        ((a + b) / 2 + roundRadius ((b - a) / 2) (B.δ / 100) y)) / 2 = (a + b) / 2 by ring,
      norm_roundPoint_sub hR]
    ring

/-- The narrowed pants are in the window. -/
theorem pantsRegion_subset : B.pantsRegion ⊆ B.window := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  rintro z ⟨hz, hz'⟩
  simp only [mem_union, not_or, mem_ball, not_lt, mem_closedBall, dist_eq_norm] at hz hz'
  refine B.enlarge_subset ?_
  simp only [PantsShape.pants, PantsShape.enlarge, roundPants, mem_ofPred_eq, roundForm_eq_norm]
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_nonpos, show (B.shape.outLeft - 8 * B.δ + (B.shape.outRight + 8 * B.δ)) / 2 =
      (B.shape.outLeft + B.shape.outRight) / 2 by ring]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  · rw [sub_nonneg, show (B.shape.oldLeft + 8 * B.δ + (B.shape.oldRight - 8 * B.δ)) / 2 =
      (B.shape.oldLeft + B.shape.oldRight) / 2 by ring]
    exact pow_le_pow_left₀ (by linarith) (by linarith [hz'.2]) 2
  · rw [sub_nonneg, show (B.shape.keptLeft + 8 * B.δ + (B.shape.keptRight - 8 * B.δ)) / 2 =
      (B.shape.keptLeft + B.shape.keptRight) / 2 by ring]
    exact pow_le_pow_left₀ (by linarith) (by linarith [hz'.1]) 2

/-- The region is compact. -/
theorem isCompact_turnRegion : IsCompact B.turnRegion :=
  (((isCompact_closedBall _ _).diff (isOpen_ball.union isOpen_ball)).image_of_continuousOn
    (B.isDisc.contMDiffOn.continuousOn.mono (B.pantsRegion_subset.trans B.window_subset))).union
    (isCompact_iUnion fun l => isCompact_image_band (B.isBandFamily_shell.isBand l) _)

/-- The region avoids the avoided set. -/
theorem notMem_turnRegion {p : D.Surface} (hp : p ∈ K) : p ∉ B.turnRegion := by
  rintro (⟨z, hz, rfl⟩ | h)
  · exact disjoint_left.1 B.disjoint_avoid (mem_image_of_mem _ (B.pantsRegion_subset hz)) hp
  · obtain ⟨l, q, hq, rfl⟩ := mem_iUnion.1 h
    exact B.isBandFamily_shell.notMem l q ((abs_le.2 hq.2).trans_lt (by norm_num)) hp

/-- The wide bands are in the region. -/
theorem shell_mem_turnRegion (l : Fin D.d) (p : ℝ × ℝ) (hp : |p.2| ≤ 1 / 2) :
    B.shell l p ∈ B.turnRegion :=
  Or.inr (mem_iUnion.2 ⟨l, p, ⟨mem_univ _, abs_le.1 (hp.trans (by norm_num))⟩, rfl⟩)

/-- A point near a circle on the pants is in their narrowing. -/
theorem roundPoint_mem_pantsRegion {l : Fin D.d} (hl : l = B.kept ∨ l = B.slid) (t : ℝ) {y : ℝ}
    (hy : |y| ≤ 2) : roundPoint ((B.movingLeft 1 l + B.movingRight 1 l) / 2)
      ((B.movingRight 1 l - B.movingLeft 1 l) / 2) (B.δ / 100) (t, y) ∈ B.pantsRegion := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  have hab := (B.movingLeft_spec 1 l).1
  have hR : 0 < (B.movingRight 1 l - B.movingLeft 1 l) / 2 := by linarith
  obtain ⟨hlo, hhi⟩ := abs_le.1 (abs_roundRadius_sub_le hR (by linarith : 0 < B.δ / 100) hy)
  have hd := norm_roundPoint_sub (k := (B.movingLeft 1 l + B.movingRight 1 l) / 2)
    (δ := B.δ / 100) hR (t, y)
  rw [← dist_eq_norm] at hd
  set z := roundPoint ((B.movingLeft 1 l + B.movingRight 1 l) / 2)
      ((B.movingRight 1 l - B.movingLeft 1 l) / 2) (B.δ / 100) (t, y)
  set m := (B.movingLeft 1 l + B.movingRight 1 l) / 2 with hm
  have htri : ∀ c : ℝ, dist z (c : ℂ) ≤ dist z (m : ℂ) + |m - c| ∧
      dist z (m : ℂ) ≤ dist z (c : ℂ) + |m - c| ∧ |m - c| ≤ dist z (m : ℂ) + dist z (c : ℂ) :=
    fun c => ⟨(dist_ofReal_ofReal m c) ▸ dist_triangle z _ _,
      (dist_ofReal_ofReal c m ▸ dist_triangle z (c : ℂ) m).trans_eq (by rw [abs_sub_comm]),
      dist_ofReal_ofReal m c ▸ dist_triangle_left _ _ _⟩
  refine ⟨mem_closedBall.2 ((htri _).1.trans ?_), ?_⟩
  · rw [← le_sub_iff_add_le', abs_le, hd]
    rcases hl with rfl | rfl <;> simp only [hm, B.moving_one] at hlo hhi ⊢ <;> constructor <;>
      linarith
  rintro (h | h) <;> rw [mem_ball] at h
  · obtain ⟨-, ha, hb⟩ := htri ((B.shape.keptLeft + B.shape.keptRight) / 2)
    rw [hd] at ha hb
    rcases hl with rfl | rfl <;> simp only [hm, B.moving_one] at hlo hhi ha hb <;>
      rcases le_total 0 ((B.movingLeft 1 B.slid + B.movingRight 1 B.slid) / 2 -
        (B.shape.keptLeft + B.shape.keptRight) / 2) with e | e <;>
      simp only [B.moving_one] at e <;>
      first
        | (rw [abs_of_nonneg (by linarith)] at ha hb; linarith)
        | (rw [abs_of_nonpos (by linarith)] at ha hb; linarith)
  · obtain ⟨-, ha, hb⟩ := htri ((B.shape.oldLeft + B.shape.oldRight) / 2)
    rw [hd] at ha hb
    rcases hl with rfl | rfl <;> simp only [hm, B.moving_one] at hlo hhi ha hb <;>
      rw [abs_of_nonneg (by linarith)] at ha hb <;> linarith

/-- The wide coordinates of the slid family are in the region. -/
theorem slidBand_mem_turnRegion (l : Fin D.d) (p : ℝ × ℝ) (hp : |p.2| ≤ 1 / 2) :
    B.slidBand l p ∈ B.turnRegion := by
  unfold slidBand
  split_ifs with hl
  · refine Or.inl ⟨_, B.roundPoint_mem_pantsRegion hl p.1
      (abs_heightClamp_le p.2), rfl⟩
  · exact B.shell_mem_turnRegion l p hp

/-- The cores are graphs of zero in the bands about the circles. -/
theorem graphCoordinates_shell :
    GraphCoordinates B.shell (fun _ _ => 0) (bandCurve B.shell 0) :=
  ⟨B.isBandFamily_shell.isBand, B.isBandFamily_shell.isCurveFamily_bandCurve (by simp),
    fun _ => differentiable_const _, fun _ _ => rfl, fun _ _ => by norm_num, fun i t => by
      rw [B.isBandFamily_shell.bandCurve_exp (by simp)]; simp [wave]⟩

/-- These curves have the ranges of the cores. -/
theorem range_bandCurve_shell (l : Fin D.d) :
    range (bandCurve B.shell 0 l) = range (B.coreCurve l) :=
  (B.isBandFamily_shell.range_bandCurve_zero l).trans (B.range_coreCurve l).symm

/-- The slid family consists of graphs in its coordinates. -/
theorem graphCoordinates_slidBand (h : CurveFamily.IsCurveFamily B.slidFamily) :
    GraphCoordinates B.slidBand B.slidWave B.slidFamily := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have hδ := B.δ_pos
  refine ⟨fun l => ?_, h, fun l => ?_, fun l => ?_, fun l t => ?_, fun l t => ?_⟩
  · unfold slidBand
    split_ifs with hl
    · exact isBand_roundBand B.isDisc (by linarith [(B.movingLeft_spec 1 l).1]) (by linarith)
        fun θ y hy => B.window_subset (B.roundPoint_mem_window θ hy)
    · exact B.isBandFamily_shell.isBand l
  all_goals unfold slidWave
  · split_ifs
    exacts [differentiable_const _, by unfold wave; fun_prop]
  · split_ifs
    exacts [fun _ => rfl, periodic_wave _]
  · split_ifs
    exacts [by norm_num, (abs_wave_le _ t).trans (by norm_num)]
  · unfold slidBand slidFamily movingFamily
    split_ifs with hl
    · simp [roundBand, roundPoint, roundCurve, heightClamp_of_abs_le, roundRadius,
        Real.sqrt_sq (by linarith [(B.movingLeft_spec 1 l).1] :
          (0 : ℝ) ≤ (B.movingRight 1 l - B.movingLeft 1 l) / 2), Circle.coe_exp]
    · rw [Real.smoothTransition.one, one_mul,
        B.isBandFamily.bandCurve_exp (by norm_num), B.band_of_ne (not_or.1 hl).2]

/-- Points of the plane in the window on the kept circle and its move, and on the old circle and
the slid one. -/
structure CornerPoints (zk zo : ℂ) : Prop where
  kept_mem : zk ∈ B.window
  old_mem : zo ∈ B.window
  dist_kept : dist zk ((((B.shape.keptLeft + B.shape.keptRight) / 2) : ℝ) : ℂ) =
      ((B.shape.keptRight - B.shape.keptLeft) / 2)
  dist_moved : dist zk (((B.movingLeft 1 B.kept + B.movingRight 1 B.kept) / 2 : ℝ) : ℂ) =
    (B.movingRight 1 B.kept - B.movingLeft 1 B.kept) / 2
  dist_old : dist zo ((((B.shape.oldLeft + B.shape.oldRight) / 2) : ℝ) : ℂ) = ((B.shape.oldRight -
      B.shape.oldLeft) / 2)
  dist_slid : dist zo (((B.movingLeft 1 B.slid + B.movingRight 1 B.slid) / 2 : ℝ) : ℂ) =
    (B.movingRight 1 B.slid - B.movingLeft 1 B.slid) / 2

/-- The top corners on the pants. -/
theorem exists_cornerPoints {top : Fin D.d → D.Surface} (htop : B.IsTopCorners top) :
    ∃ zk zo, B.CornerPoints zk zo ∧ top B.kept = B.chart zk ∧ top B.slid = B.chart zo := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  obtain ⟨zk, hzkW, hzk, -⟩ := (htop B.kept).2.2 (Or.inl rfl)
  obtain ⟨zo, hzoW, hzo, -⟩ := (htop B.slid).2.2 (Or.inr rfl)
  have hcirc : ∀ (w : ℂ) (a b : ℝ), w ∈ B.window → a < b → a ∈ B.shape.axis (8 * B.δ) →
      b ∈ B.shape.axis (8 * B.δ) → B.chart w ∈ B.chart '' roundCircle a b →
      dist w (((a + b) / 2 : ℝ) : ℂ) = (b - a) / 2 := by
    rintro w a b hw hab ha hb ⟨u, hu, e⟩
    have huW : u ∈ B.window :=
      B.range_roundCurve_subset_window hab ha hb (range_roundCurve hab ▸ hu)
    rw [B.isDisc.injOn (B.window_subset huW) (B.window_subset hw) e] at hu
    exact mem_sphere.1 ((roundForm_eq_zero_iff hab.le w).1 hu)
  refine ⟨zk, zo, ⟨hzkW, hzoW, ?_, ?_, ?_, ?_⟩, hzk, hzo⟩
  · refine hcirc zk _ _ hzkW B.shape.kept_lt (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
      (Or.inr ⟨by linarith, by linarith⟩) ?_
    rw [← range_roundBand_core B.chart B.shape.kept_lt hδ, ← B.shell_kept, ← B.range_coreCurve,
      ← hzk]
    exact (htop B.kept).1.1
  · refine hcirc zk _ _ hzkW (B.movingLeft_spec 1 B.kept).1 (B.movingLeft_spec 1 B.kept).2.1
      (B.movingLeft_spec 1 B.kept).2.2 ?_
    rw [← B.slidFamily_eq (Or.inl rfl), ← hzk]
    exact (htop B.kept).1.2
  · refine hcirc zo _ _ hzoW B.shape.old_lt (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
      (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) ?_
    rw [← range_roundBand_core B.chart B.shape.old_lt hδ, ← B.shell_slid, ← B.range_coreCurve,
      ← hzo]
    exact (htop B.slid).1.1
  · refine hcirc zo _ _ hzoW (B.movingLeft_spec 1 B.slid).1 (B.movingLeft_spec 1 B.slid).2.1
      (B.movingLeft_spec 1 B.slid).2.2 ?_
    rw [← B.slidFamily_eq (Or.inr rfl), ← hzo]
    exact (htop B.slid).1.2

variable {B} {zk zo : ℂ}

/-- The distances of the corners from the points of the axis. -/
theorem CornerPoints.abs_dist_sub_le (h : B.CornerPoints zk zo) (c : ℝ) :
    |dist zk (c : ℂ) - (|c - ((B.shape.keptLeft + B.shape.keptRight) / 2)|)| ≤ ((B.shape.keptRight
        - B.shape.keptLeft) / 2) ∧
      |dist zo (c : ℂ) - (|c - ((B.shape.oldLeft + B.shape.oldRight) / 2)|)| ≤ ((B.shape.oldRight -
          B.shape.oldLeft) / 2) := by
  have key : ∀ (z : ℂ) (a R : ℝ), dist z (a : ℂ) = R → |dist z (c : ℂ) - (|c - a|)| ≤ R := by
    intro z a R hz
    have e1 := dist_triangle z (a : ℂ) (c : ℂ)
    have e2 := dist_triangle_left (c : ℂ) (a : ℂ) z
    rw [dist_ofReal_ofReal, hz] at e1 e2
    rw [abs_sub_comm c] at e2 ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact ⟨key _ _ _ h.dist_kept, key _ _ _ h.dist_old⟩

/-- Near the kept or the old circle a point is far from the corner on the other one. -/
theorem CornerPoints.far (h : B.CornerPoints zk zo) (u : ℂ) :
    (|dist u ((((B.shape.keptLeft + B.shape.keptRight) / 2) : ℝ) : ℂ) - ((B.shape.keptRight -
        B.shape.keptLeft) / 2)| ≤ B.δ / 2 → 2 * B.δ < dist u zo) ∧
      (|dist u ((((B.shape.oldLeft + B.shape.oldRight) / 2) : ℝ) : ℂ) - ((B.shape.oldRight -
          B.shape.oldLeft) / 2)| ≤ B.δ / 2 → 2 * B.δ < dist u zk) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  obtain ⟨a1, -⟩ := h.abs_dist_sub_le ((B.shape.oldLeft + B.shape.oldRight) / 2)
  obtain ⟨-, b2⟩ := h.abs_dist_sub_le ((B.shape.keptLeft + B.shape.keptRight) / 2)
  rw [abs_sub_comm ((B.shape.oldLeft + B.shape.oldRight) / 2),
    abs_of_nonneg (by linarith : 0 ≤ ((B.shape.keptLeft + B.shape.keptRight) / 2) -
        ((B.shape.oldLeft + B.shape.oldRight) / 2))] at a1
  rw [abs_of_nonneg (by linarith : 0 ≤ ((B.shape.keptLeft + B.shape.keptRight) / 2) -
      ((B.shape.oldLeft + B.shape.oldRight) / 2))] at b2
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · have e1 := dist_triangle_left zo ((((B.shape.keptLeft + B.shape.keptRight) / 2) : ℝ) : ℂ) u
    linarith [(abs_le.1 b2).1, (abs_le.1 hu).2]
  · have e1 := dist_triangle_left zk ((((B.shape.oldLeft + B.shape.oldRight) / 2) : ℝ) : ℂ) u
    linarith [(abs_le.1 a1).1, (abs_le.1 hu).2]

variable (B)

/-- The radii at the small heights on the two sides, for widths between a hundredth of the unit
and the unit. -/
theorem roundRadius_side {R δ₀ d : ℝ} (hd : 0 < d) (hlo : B.δ / 100 ≤ δ₀) (hhi : δ₀ ≤ B.δ)
    (hR : B.δ ≤ R) {e : ℝ} (he : e ∈ Icc d (1 / 4)) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    |roundRadius R δ₀ (s * e) - R| ≤ B.δ / 2 ∧
      B.δ * d / 200 ≤ |roundRadius R δ₀ (s * e) - R| ∧
      (s = 1 → R + B.δ * d / 200 ≤ roundRadius R δ₀ (s * e)) ∧
      (s = -1 → roundRadius R δ₀ (s * e) ≤ R - B.δ * d / 200) := by
  have hδ := B.δ_pos
  have he0 : 0 ≤ e := hd.le.trans he.1
  have h0 : δ₀ * e ≤ B.δ / 4 := (mul_le_mul hhi he.2 he0 hδ.le).trans_eq (by ring)
  have h4 : B.δ * d / 100 ≤ δ₀ * e :=
    (le_of_eq (by ring)).trans (mul_le_mul hlo he.1 hd.le (by linarith))
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ :=
    roundRadius_bounds (R := R) (δ := δ₀) (by linarith) (by linarith) he0 (by linarith)
  have hpos : 0 < B.δ * d := mul_pos hδ hd
  rcases hs with rfl | rfl
  · simp only [Int.cast_one, one_mul]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, le_abs.2 (Or.inl (by linarith)),
      fun _ => by linarith, fun h => absurd h (by norm_num)⟩
  · simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, le_abs.2 (Or.inr (by linarith)),
      fun h => absurd h (by norm_num), fun _ => by linarith⟩

/-- A point by a circle through `z` is off a small disc about `z`. -/
theorem notMem_ball_of_circle {c R ε : ℝ} {u z : ℂ} (hz : dist z (c : ℂ) = R)
    (hu : ε ≤ |dist u (c : ℂ) - R|) : u ∉ ball z ε := fun h => by
  rw [mem_ball] at h
  have e1 := _root_.abs_dist_sub_le u z (c : ℂ)
  rw [hz] at e1
  linarith

/-- Near the kept and the old circle one is on the narrowed pants. -/
theorem mem_pantsRegion_of_near {c R : ℝ}
    (hcR : c = ((B.shape.keptLeft + B.shape.keptRight) / 2) ∧ R = ((B.shape.keptRight -
        B.shape.keptLeft) / 2) ∨ c = ((B.shape.oldLeft + B.shape.oldRight) / 2) ∧ R =
            ((B.shape.oldRight - B.shape.oldLeft) / 2)) {u : ℂ} (a : R - B.δ / 2 ≤ dist u (c : ℂ))
    (b : dist u (c : ℂ) ≤ R + B.δ / 2) : u ∈ B.pantsRegion := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  have e1 := dist_triangle u (c : ℂ) (((B.shape.outLeft + B.shape.outRight) / 2 : ℝ) : ℂ)
  have e2 := dist_triangle_left ((((B.shape.keptLeft + B.shape.keptRight) / 2) : ℝ) : ℂ)
      ((((B.shape.oldLeft + B.shape.oldRight) / 2) : ℝ) : ℂ) u
  rw [dist_ofReal_ofReal] at e1 e2
  rw [abs_of_nonneg (by linarith : 0 ≤ ((B.shape.keptLeft + B.shape.keptRight) / 2) -
      ((B.shape.oldLeft + B.shape.oldRight) / 2))] at e2
  refine ⟨mem_closedBall.2 (e1.trans ?_), ?_⟩
  · rw [← le_sub_iff_add_le', abs_le]
    rcases hcR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
  · rintro (h | h) <;> rw [mem_ball] at h <;> rcases hcR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

/-- **A set about the corners** off the lines beside the circles: off two small discs it misses
the window. -/
theorem exists_offSet {top : Fin D.d → D.Surface} (htop : B.IsTopCorners top)
    (h : B.CornerPoints zk zo) (hk : top B.kept = B.chart zk) (ho : top B.slid = B.chart zo)
    {d : ℝ} (hd : 0 < d) (hd4 : d ≤ 1 / 4) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ B.δ * d / 400) :
    ∃ U : Set D.Surface, IsOpen U ∧ range top ⊆ U ∧
      (∀ i (t e : ℝ) (s : ℤ), e ∈ Icc d (1 / 4) → s = 1 ∨ s = -1 → B.shell i (t, s * e) ∉ U) ∧
      (∀ i (t l e : ℝ) (s : ℤ), l ∈ Icc (0 : ℝ) 1 → e ∈ Icc d (1 / 4) → s = 1 ∨ s = -1 →
        B.slidBand i (t, l * B.slidWave i t + s * e) ∉ U) ∧
      ∀ u ∈ B.window, u ∉ ball zk ε → u ∉ ball zo ε → B.chart u ∉ U := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  have hεδ : ε ≤ B.δ / 100 := hε.trans (by nlinarith)
  set Oq : Set (ℝ × ℝ) := {p | |p.2| < d / 2 ∧ |wave (1 / 8, 0) p.1| < d / 2}
  have hOq : IsOpen Oq := (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).inter
    (isOpen_lt (continuous_abs.comp ((by unfold wave; fun_prop : Continuous (wave (1 / 8, 0))).comp
      continuous_fst)) continuous_const)
  have hOqs : ∀ p ∈ Oq, |p.2| < 1 := fun p hp => hp.1.trans (by linarith)
  set U : Set D.Surface := B.chart '' (ball zk ε ∪ ball zo ε) ∪
    ⋃ (l : Fin D.d) (_ : l ≠ B.kept ∧ l ≠ B.slid), B.shell l '' Oq
  have hballW : ball zk ε ∪ ball zo ε ⊆ B.window := by
    intro u hu
    rcases hu with hu | hu <;> rw [mem_ball] at hu
    · refine B.mem_window_of_near (Or.inl ⟨rfl, rfl⟩) ?_
      rw [← dist_eq_norm]
      have e := _root_.abs_dist_sub_le u zk ((((B.shape.keptLeft + B.shape.keptRight) / 2) : ℝ) : ℂ)
      rw [h.dist_kept] at e
      exact e.trans (by linarith)
    · refine B.mem_window_of_near (Or.inr ⟨rfl, rfl⟩) ?_
      rw [← dist_eq_norm]
      have e := _root_.abs_dist_sub_le u zo ((((B.shape.oldLeft + B.shape.oldRight) / 2) : ℝ) : ℂ)
      rw [h.dist_old] at e
      exact e.trans (by linarith)
  have hoffW : ∀ u ∈ B.window, u ∉ ball zk ε → u ∉ ball zo ε → B.chart u ∉ U := by
    rintro u hu huk huo (⟨v, hv, e⟩ | hm)
    · rw [B.isDisc.injOn (B.window_subset (hballW hv)) (B.window_subset hu) e] at hv
      exact hv.elim huk huo
    · obtain ⟨l, hl, p, hp, e⟩ := mem_iUnion₂.1 hm
      exact B.shell_window l hl.1 hl.2 p (hOqs p hp) ⟨u, hu, e.symm⟩
  have hoffB : ∀ l, l ≠ B.kept → l ≠ B.slid → ∀ p : ℝ × ℝ, |p.2| < 1 →
      (∀ k : ℤ, (p.1 + k * (2 * π), p.2) ∉ Oq) → B.shell l p ∉ U := by
    rintro l hlk hls p hp hk' (⟨v, hv, e⟩ | hm)
    · exact B.shell_window l hlk hls p hp ⟨v, hballW hv, e⟩
    · obtain ⟨m, -, hm⟩ := mem_iUnion₂.1 hm
      exact notMem_image_band injective_id B.isBandFamily_shell hOqs hp hk'
        ((image_id (⋃ j, B.shell j '' Oq)).symm ▸ mem_iUnion.2 ⟨m, hm⟩)
  refine ⟨U, (B.isDisc.isOpen_image (isOpen_ball.union isOpen_ball)
    (hballW.trans B.window_subset)).union (isOpen_iUnion fun l => isOpen_iUnion fun _ =>
      B.isBandFamily_shell.isBandSystem.isOpen_image l Oq hOq
        fun p hp => ⟨mem_univ _, abs_lt.1 (hOqs p hp)⟩), ?_, ?_, ?_, hoffW⟩
  · rintro _ ⟨l, rfl⟩
    by_cases hl : l = B.kept ∨ l = B.slid
    · rcases hl with rfl | rfl
      · exact Or.inl ⟨zk, Or.inl (mem_ball_self hε0), hk.symm⟩
      · exact Or.inl ⟨zo, Or.inr (mem_ball_self hε0), ho.symm⟩
    obtain ⟨hlk, hls⟩ := not_or.1 hl
    obtain ⟨⟨hc, hs⟩, -⟩ := htop l
    rw [B.range_coreCurve] at hc
    obtain ⟨t, ht⟩ := hc
    rw [slidFamily, movingFamily, if_neg hl, B.isBandFamily.range_bandCurve,
      Real.smoothTransition.one, one_mul, B.band_of_ne hls] at hs
    obtain ⟨t', ht'⟩ := hs
    have hlt : |wave (1 / 8, 0) t'| < 1 := (abs_wave_le _ t').trans_lt (by norm_num)
    obtain ⟨e, k, hk'⟩ := (B.isBandFamily_shell.isBand l).injective (t', wave (1 / 8, 0) t') (t, 0)
      hlt (by simp) (ht'.trans ht.symm)
    simp only at e hk'
    refine Or.inr (mem_iUnion₂.2 ⟨l, ⟨hlk, hls⟩, (t, 0), ⟨by simpa using hd, ?_⟩, ht⟩)
    show |wave (1 / 8, 0) t| < d / 2
    rw [show t' = t + k * (2 * π) by linarith, (periodic_wave _).int_mul k t] at e
    rw [e, abs_zero]
    linarith
  · intro l t e s he hs
    have habs : |(s : ℝ) * e| = e := by
      rcases hs with rfl | rfl <;> simp [abs_of_pos (hd.trans_le he.1)]
    by_cases hlk : l = B.kept
    · subst hlk
      rw [B.shell_kept, roundBand, heightClamp_of_abs_le (by rw [habs]; linarith [he.2])]
      obtain ⟨hb, hρ, -⟩ := B.roundRadius_side (R := ((B.shape.keptRight - B.shape.keptLeft) / 2))
          (δ₀ := B.δ) hd
        (by linarith) le_rfl (by linarith) he hs
      have hu : dist (roundPoint ((B.shape.keptLeft + B.shape.keptRight) / 2) ((B.shape.keptRight -
          B.shape.keptLeft) / 2) B.δ (t, s * e)) ((((B.shape.keptLeft + B.shape.keptRight) / 2) :
              ℝ) : ℂ) =
          roundRadius ((B.shape.keptRight - B.shape.keptLeft) / 2) B.δ (s * e) := by
        rw [dist_eq_norm, norm_roundPoint_sub (by linarith)]
      refine hoffW _ (B.mem_window_of_near (Or.inl ⟨rfl, rfl⟩) ?_)
        (notMem_ball_of_circle h.dist_kept ?_) fun hm => ?_
      · rw [← dist_eq_norm, hu]; exact hb.trans (by linarith)
      · rw [hu]; linarith
      · rw [mem_ball] at hm
        linarith [(h.far _).1 (hu ▸ hb)]
    by_cases hls : l = B.slid
    · subst hls
      rw [B.shell_slid, roundBand, heightClamp_of_abs_le (by rw [habs]; linarith [he.2])]
      obtain ⟨hb, hρ, -⟩ := B.roundRadius_side (R := ((B.shape.oldRight - B.shape.oldLeft) / 2))
          (δ₀ := B.δ) hd
        (by linarith) le_rfl (by linarith) he hs
      have hu : dist (roundPoint ((B.shape.oldLeft + B.shape.oldRight) / 2) ((B.shape.oldRight -
          B.shape.oldLeft) / 2) B.δ (t, s * e)) ((((B.shape.oldLeft + B.shape.oldRight) / 2) : ℝ) :
              ℂ) =
          roundRadius ((B.shape.oldRight - B.shape.oldLeft) / 2) B.δ (s * e) := by
        rw [dist_eq_norm, norm_roundPoint_sub (by linarith)]
      refine hoffW _ (B.mem_window_of_near (Or.inr ⟨rfl, rfl⟩) ?_) (fun hm => ?_)
        (notMem_ball_of_circle h.dist_old ?_)
      · rw [← dist_eq_norm, hu]; exact hb.trans (by linarith)
      · rw [mem_ball] at hm
        linarith [(h.far _).2 (hu ▸ hb)]
      · rw [hu]; linarith
    refine hoffB l hlk hls _ (by dsimp only; rw [habs]; linarith [he.2]) fun k hk' => ?_
    have hk1 : |(s : ℝ) * e| < d / 2 := hk'.1
    linarith [he.1]
  · intro l t k e s hk' he hs
    have habs : |(s : ℝ) * e| = e := by
      rcases hs with rfl | rfl <;> simp [abs_of_pos (hd.trans_le he.1)]
    by_cases hl : l = B.kept ∨ l = B.slid
    · unfold slidBand slidWave
      rw [if_pos hl, if_pos hl, mul_zero, zero_add, roundBand,
        heightClamp_of_abs_le (by rw [habs]; linarith [he.2])]
      have hR : B.δ ≤ (B.movingRight 1 l - B.movingLeft 1 l) / 2 := by
        rcases hl with rfl | rfl <;> simp only [B.moving_one] <;> linarith
      obtain ⟨hb, hρ, -⟩ :=
        B.roundRadius_side (δ₀ := B.δ / 100) hd le_rfl (by linarith) hR he hs
      have hu : dist (roundPoint ((B.movingLeft 1 l + B.movingRight 1 l) / 2)
          ((B.movingRight 1 l - B.movingLeft 1 l) / 2) (B.δ / 100) (t, s * e))
          (((B.movingLeft 1 l + B.movingRight 1 l) / 2 : ℝ) : ℂ) =
          roundRadius ((B.movingRight 1 l - B.movingLeft 1 l) / 2) (B.δ / 100) (s * e) := by
        rw [dist_eq_norm, norm_roundPoint_sub (by linarith)]
      refine hoffW _ (B.roundPoint_mem_window t (by rw [habs]; linarith [he.2])) ?_ ?_
      · rcases hl with rfl | rfl
        · exact notMem_ball_of_circle h.dist_moved (by rw [hu]; linarith)
        · intro hm
          rw [mem_ball] at hm
          obtain ⟨a1, -⟩ := h.abs_dist_sub_le ((B.movingLeft 1 B.slid + B.movingRight 1 B.slid) / 2)
          have e1 := dist_triangle (roundPoint ((B.movingLeft 1 B.slid + B.movingRight 1 B.slid) /
              2)
            ((B.movingRight 1 B.slid - B.movingLeft 1 B.slid) / 2) (B.δ / 100) (t, s * e)) zk
            (((B.movingLeft 1 B.slid + B.movingRight 1 B.slid) / 2 : ℝ) : ℂ)
          rw [hu] at e1
          simp only [B.moving_one] at a1 e1 hb hm
          rcases le_total 0 ((B.shape.oldLeft + B.δ / 8 + (B.shape.outRight - B.δ / 8)) / 2 -
            ((B.shape.keptLeft + B.shape.keptRight) / 2)) with h0 | h0
          · rw [abs_of_nonneg h0] at a1
            linarith [(abs_le.1 a1).2, (abs_le.1 hb).1]
          · rw [abs_of_nonpos h0] at a1
            linarith [(abs_le.1 a1).2, (abs_le.1 hb).1]
      · rcases hl with rfl | rfl
        · intro hm
          rw [mem_ball] at hm
          obtain ⟨-, a2⟩ := h.abs_dist_sub_le ((B.movingLeft 1 B.kept + B.movingRight 1 B.kept) / 2)
          have e1 := dist_triangle_left zo (((B.movingLeft 1 B.kept + B.movingRight 1 B.kept) / 2 :
              ℝ) : ℂ)
            (roundPoint ((B.movingLeft 1 B.kept + B.movingRight 1 B.kept) / 2)
              ((B.movingRight 1 B.kept - B.movingLeft 1 B.kept) / 2) (B.δ / 100) (t, s * e))
          rw [hu] at e1
          simp only [B.moving_one] at a2 e1 hb hm
          rw [abs_of_nonneg (show (0 : ℝ) ≤ (B.shape.keptLeft + B.δ / 8 +
            (B.shape.keptRight + B.δ / 8)) / 2 - ((B.shape.oldLeft + B.shape.oldRight) / 2) by
                linarith)] at a2
          linarith [(abs_le.1 a2).1, (abs_le.1 hb).2]
        · exact notMem_ball_of_circle h.dist_slid (by rw [hu]; linarith)
    obtain ⟨hlk, hls⟩ := not_or.1 hl
    unfold slidBand slidWave
    rw [if_neg hl, if_neg hl]
    have hwave : |k * wave (1 / 8, 0) t| ≤ |wave (1 / 8, 0) t| := by
      rw [abs_mul, abs_of_nonneg hk'.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hk'.2
    have h8 : |wave (1 / 8, 0) t| ≤ 1 / 8 := (abs_wave_le _ t).trans (by norm_num)
    have htri := abs_add_le (k * wave (1 / 8, 0) t) (s * e)
    refine hoffB l hlk hls _ (by dsimp only; linarith [he.2]) fun m hm => ?_
    obtain ⟨hm1, hm2⟩ := hm
    simp only at hm1 hm2
    rw [(periodic_wave _).int_mul m t] at hm2
    have := abs_sub (k * wave (1 / 8, 0) t + s * e) (k * wave (1 / 8, 0) t)
    rw [add_sub_cancel_left] at this
    linarith [he.1]

variable {B} {zk zo : ℂ}

/-- The four holes are apart, inside the outer circle. -/
theorem CornerPoints.holes (h : B.CornerPoints zk zo) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ B.δ / 100) :
    (∀ i, 0 < B.holeRadius ε i) ∧
    (∀ i, dist (B.holeCentre zk zo i) (((B.shape.outLeft + B.shape.outRight) / 2 : ℝ) : ℂ) +
      B.holeRadius ε i ≤ (B.shape.outRight - B.shape.outLeft) / 2) ∧
    ∀ i m, i ≠ m → B.holeRadius ε i + B.holeRadius ε m <
      dist (B.holeCentre zk zo i) (B.holeCentre zk zo m) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  refine ⟨fun i => ?_, fun i => ?_, fun i m hne => four_discs (by linarith) (by linarith)
    h.dist_kept h.dist_old hε0.le (by linarith) (by linarith) hne⟩
  · fin_cases i <;> simp only [holeRadius, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk] <;> linarith
  obtain ⟨ak, ao⟩ := h.abs_dist_sub_le ((B.shape.outLeft + B.shape.outRight) / 2)
  rw [abs_le] at ak ao
  have hk : |(B.shape.outLeft + B.shape.outRight) / 2 -
      (B.shape.keptLeft + B.shape.keptRight) / 2| + (B.shape.keptRight - B.shape.keptLeft) / 2 +
        B.δ ≤ (B.shape.outRight - B.shape.outLeft) / 2 := by
    rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, abs_le]
    constructor <;> linarith
  have ho : |(B.shape.outLeft + B.shape.outRight) / 2 -
      (B.shape.oldLeft + B.shape.oldRight) / 2| + (B.shape.oldRight - B.shape.oldLeft) / 2 +
        B.δ ≤ (B.shape.outRight - B.shape.outLeft) / 2 := by
    rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, abs_le]
    constructor <;> linarith
  fin_cases i <;> simp only [holeCentre, holeRadius, Fin.zero_eta, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk] <;>
    first
      | linarith
      | (rw [dist_ofReal_ofReal, abs_sub_comm]; linarith)

/-- Which holes a circle beside a moved one surrounds: the sum of their turns. -/
theorem CornerPoints.holes_side (h : B.CornerPoints zk zo) {d : ℝ} (hd : 0 < d) (hd4 : d ≤ 1 / 4)
    {ε : ℝ} (hε : ε ≤ B.δ * d / 400) {l : Fin D.d} (hl : l = B.kept ∨ l = B.slid) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (τ : ℤ) :
    ∃ ρ, ρ = roundRadius ((B.movingRight 1 l - B.movingLeft 1 l) / 2) (B.δ / 100) (s * d) ∧
    0 < ρ ∧ dist (((B.movingLeft 1 l + B.movingRight 1 l) / 2 : ℝ) : ℂ)
      (((B.shape.outLeft + B.shape.outRight) / 2 : ℝ) : ℂ) + ρ ≤
        (B.shape.outRight - B.shape.outLeft) / 2 ∧
    ∃ k : Fin 4 → ℤ,
      (∀ i, (k i = 1 ∧ dist (B.holeCentre zk zo i)
          (((B.movingLeft 1 l + B.movingRight 1 l) / 2 : ℝ) : ℂ) + B.holeRadius ε i ≤ ρ) ∨
        (k i = 0 ∧ ρ + B.holeRadius ε i ≤ dist (B.holeCentre zk zo i)
          (((B.movingLeft 1 l + B.movingRight 1 l) / 2 : ℝ) : ℂ))) ∧
      ∑ i, ![-2 * τ, -2 * τ, 2 * τ, 2 * τ] i * k i = (s - 1) * τ := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  have hεδ : ε ≤ B.δ / 100 := hε.trans (by nlinarith)
  have hpos : 0 < B.δ * d := mul_pos hδ hd
  have hR : B.δ ≤ (B.movingRight 1 l - B.movingLeft 1 l) / 2 := by
    rcases hl with rfl | rfl <;> simp only [B.moving_one] <;> linarith
  obtain ⟨-, -, g1, g2⟩ :=
    B.roundRadius_side (δ₀ := B.δ / 100) hd le_rfl (by linarith) hR (left_mem_Icc.2 hd4) hs
  have e0 : |(s : ℝ) * d| ≤ 2 := by
    rcases hs with rfl | rfl <;> simp [abs_of_pos hd] <;> linarith
  have hb := abs_le.1 (abs_roundRadius_sub_le
    (R := (B.movingRight 1 l - B.movingLeft 1 l) / 2) (δ := B.δ / 100) (by linarith) (by linarith)
        e0)
  obtain ⟨m, hm⟩ : ∃ m, m = (B.movingLeft 1 l + B.movingRight 1 l) / 2 := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨ρ, hρ⟩ :
      ∃ ρ, ρ = roundRadius ((B.movingRight 1 l - B.movingLeft 1 l) / 2) (B.δ / 100) (s * d) :=
    ⟨_, rfl⟩
  rw [← hρ] at hb g1 g2
  refine ⟨ρ, hρ, by linarith, ?_, ?_⟩
  · rw [dist_ofReal_ofReal, ← le_sub_iff_add_le, abs_le, hm]
    rcases hl with rfl | rfl <;> simp only [B.moving_one] at hb ⊢ <;> constructor <;> linarith
  obtain ⟨am, aom⟩ := h.abs_dist_sub_le m
  rw [abs_le] at am aom
  have hdk := h.dist_moved
  have hds := h.dist_slid
  rcases hl with rfl | rfl
  · rw [← hm] at hdk
    simp only [B.moving_one] at hm hb g1 g2 hdk
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ m - (B.shape.oldLeft + B.shape.oldRight) / 2)] at aom
    have e7 : dist (((B.shape.keptLeft + B.shape.keptRight) / 2 : ℝ) : ℂ) (m : ℂ) = B.δ / 8 := by
      rw [dist_ofReal_ofReal, abs_of_nonpos (by linarith)]; linarith
    have e8 : dist (((B.shape.oldLeft + B.shape.oldRight) / 2 : ℝ) : ℂ) (m : ℂ) =
        m - (B.shape.oldLeft + B.shape.oldRight) / 2 := by
      rw [dist_ofReal_ofReal, abs_of_nonpos (by linarith)]; ring
    rcases hs with rfl | rfl
    · refine ⟨![1, 0, 1, 0], fun i => ?_, by simp [Fin.sum_univ_four]⟩
      have g1 := g1 rfl
      fin_cases i <;> simp only [holeCentre, holeRadius, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk, e7, e8, hdk,
            one_ne_zero, zero_ne_one, false_and, or_false,
        false_or, true_and] <;> linarith
    · refine ⟨![1, 0, 0, 0], fun i => ?_, by simp [Fin.sum_univ_four]⟩
      have g2 := g2 rfl
      fin_cases i <;> simp only [holeCentre, holeRadius, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk, e7, e8, hdk,
            one_ne_zero, zero_ne_one, false_and, or_false,
        false_or, true_and] <;> linarith
  · rw [← hm] at hds
    simp only [B.moving_one] at hm hb g1 g2 hds
    have e4 : |m - (B.shape.keptLeft + B.shape.keptRight) / 2| +
        (B.shape.keptRight - B.shape.keptLeft) / 2 ≤
          (B.shape.outRight - B.δ / 8 - (B.shape.oldLeft + B.δ / 8)) / 2 - B.δ := by
      rw [← le_sub_iff_add_le, abs_le]
      constructor <;> linarith
    have e5 : |m - (B.shape.oldLeft + B.shape.oldRight) / 2| +
        (B.shape.oldRight - B.shape.oldLeft) / 2 ≤
          (B.shape.outRight - B.δ / 8 - (B.shape.oldLeft + B.δ / 8)) / 2 + B.δ / 8 := by
      rw [← le_sub_iff_add_le, abs_le]
      constructor <;> linarith
    have e7 : dist (((B.shape.keptLeft + B.shape.keptRight) / 2 : ℝ) : ℂ) (m : ℂ) =
        |m - (B.shape.keptLeft + B.shape.keptRight) / 2| := by
      rw [dist_ofReal_ofReal, abs_sub_comm]
    have e8 : dist (((B.shape.oldLeft + B.shape.oldRight) / 2 : ℝ) : ℂ) (m : ℂ) =
        |m - (B.shape.oldLeft + B.shape.oldRight) / 2| := by
      rw [dist_ofReal_ofReal, abs_sub_comm]
    rcases hs with rfl | rfl
    · refine ⟨![1, 1, 1, 1], fun i => ?_, by simp [Fin.sum_univ_four]⟩
      have g1 := g1 rfl
      fin_cases i <;> simp only [holeCentre, holeRadius, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk, e7, e8, hds,
        one_ne_zero, false_and, or_false, true_and] <;> linarith
    · refine ⟨![1, 1, 1, 0], fun i => ?_, by simp [Fin.sum_univ_four]⟩
      have g2 := g2 rfl
      fin_cases i <;> simp only [holeCentre, holeRadius, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk, e7, e8, hds,
            one_ne_zero, zero_ne_one, false_and, or_false,
        false_or, true_and] <;> linarith

variable (B)

/-- **Turns on the pants.**  A function without zeros on the pants less two small discs about the
corners which turns as a lift on the two sides of the kept and of the old circle does so on those
of the slid ones. -/
theorem winds_slid (h : B.CornerPoints zk zo) {d : ℝ} (hd : 0 < d) (hd4 : d ≤ 1 / 4) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ B.δ * d / 400) {f : ℂ → ℂ}
    (hf : ContinuousOn f (B.pantsRegion \ (ball zk ε ∪ ball zo ε)))
    (hf0 : ∀ u ∈ B.pantsRegion \ (ball zk ε ∪ ball zo ε), f u ≠ 0) {τ : ℤ}
    (hk : ∀ s : ℤ, s = 1 ∨ s = -1 → Winds (fun θ =>
      f ((((B.shape.keptLeft + B.shape.keptRight) / 2 : ℝ) : ℂ) + roundRadius
        ((B.shape.keptRight - B.shape.keptLeft) / 2) B.δ (s * d) * rim θ)) ((s - 1) * τ))
    (ho : ∀ s : ℤ, s = 1 ∨ s = -1 → Winds (fun θ =>
      f ((((B.shape.oldLeft + B.shape.oldRight) / 2 : ℝ) : ℂ) + roundRadius
        ((B.shape.oldRight - B.shape.oldLeft) / 2) B.δ (s * d) * rim θ)) ((s - 1) * τ))
    {l : Fin D.d} (hl : l = B.kept ∨ l = B.slid) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (∀ θ, (((B.movingLeft 1 l + B.movingRight 1 l) / 2 : ℝ) : ℂ) + roundRadius
        ((B.movingRight 1 l - B.movingLeft 1 l) / 2) (B.δ / 100) (s * d) * rim θ ∈
      B.pantsRegion \ (ball zk ε ∪ ball zo ε)) ∧
    Winds (fun θ => f ((((B.movingLeft 1 l + B.movingRight 1 l) / 2 : ℝ) : ℂ) + roundRadius
      ((B.movingRight 1 l - B.movingLeft 1 l) / 2) (B.δ / 100) (s * d) * rim θ)) ((s - 1) * τ) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  have hεd : 2 * ε ≤ B.δ * d / 200 := by linarith
  have hεδ : ε ≤ B.δ / 100 := hε.trans (by nlinarith)
  -- the turns about the four holes
  obtain ⟨pk1, -, pk3, -⟩ := B.roundRadius_side (R := (B.shape.keptRight - B.shape.keptLeft) / 2)
    (δ₀ := B.δ) hd (by linarith) le_rfl (by linarith) (left_mem_Icc.2 hd4)
    (Or.inl (rfl : (1 : ℤ) = 1))
  obtain ⟨mk1, -, -, mk4⟩ := B.roundRadius_side (R := (B.shape.keptRight - B.shape.keptLeft) / 2)
    (δ₀ := B.δ) hd (by linarith) le_rfl (by linarith) (left_mem_Icc.2 hd4)
    (Or.inr (rfl : (-1 : ℤ) = -1))
  obtain ⟨po1, -, po3, -⟩ := B.roundRadius_side (R := (B.shape.oldRight - B.shape.oldLeft) / 2)
    (δ₀ := B.δ) hd (by linarith) le_rfl (by linarith) (left_mem_Icc.2 hd4)
    (Or.inl (rfl : (1 : ℤ) = 1))
  obtain ⟨mo1, -, -, mo4⟩ := B.roundRadius_side (R := (B.shape.oldRight - B.shape.oldLeft) / 2)
    (δ₀ := B.δ) hd (by linarith) le_rfl (by linarith) (left_mem_Icc.2 hd4)
    (Or.inr (rfl : (-1 : ℤ) = -1))
  have pk3 := pk3 rfl; have mk4 := mk4 rfl; have po3 := po3 rfl; have mo4 := mo4 rfl
  rw [abs_le] at pk1 mk1 po1 mo1
  obtain ⟨hmHk, hmQk⟩ := winds_ring hf hf0
    (r := (B.shape.keptRight - B.shape.keptLeft) / 2 - B.δ / 2) h.dist_kept (by linarith)
    hε0 (by linarith) (by linarith) (by linarith) (fun u a b hu => ⟨B.mem_pantsRegion_of_near
      (Or.inl ⟨rfl, rfl⟩) a (by linarith), fun hm => hm.elim hu fun hm => by
        rw [mem_ball] at hm
        linarith [(h.far u).1 (abs_le.2 ⟨by linarith, by linarith⟩)]⟩)
    (hk (-1) (Or.inr rfl)) (hk 1 (Or.inl rfl))
  obtain ⟨hmHo, hmQo⟩ := winds_ring hf hf0
    (r := (B.shape.oldRight - B.shape.oldLeft) / 2 - B.δ / 2) h.dist_old (by linarith)
    hε0 (by linarith) (by linarith) (by linarith) (fun u a b hu => ⟨B.mem_pantsRegion_of_near
      (Or.inr ⟨rfl, rfl⟩) a (by linarith), fun hm => hm.elim (fun hm => by
        rw [mem_ball] at hm
        linarith [(h.far u).2 (abs_le.2 ⟨by linarith, by linarith⟩)]) hu⟩)
    (ho (-1) (Or.inr rfl)) (ho 1 (Or.inl rfl))
  have hwm : ∀ i, Winds (fun θ => f (B.holeCentre zk zo i + B.holeRadius ε i * rim θ))
      (![-2 * τ, -2 * τ, 2 * τ, 2 * τ] i) := by
    intro i
    fin_cases i
    exacts [by simpa [holeCentre, holeRadius] using hmHk,
      by simpa [holeCentre, holeRadius] using hmHo, by simpa [holeCentre, holeRadius] using hmQk,
      by simpa [holeCentre, holeRadius] using hmQo]
  obtain ⟨hrad0, hsub, hdisj⟩ := h.holes hε0 hεδ
  obtain ⟨ρ, hρ, hρ0, hO, k, hk, hsum⟩ := h.holes_side hd hd4 hε hl hs τ
  rw [← hρ]
  have hCG : closedBall (((B.shape.outLeft + B.shape.outRight) / 2 : ℝ) : ℂ)
      ((B.shape.outRight - B.shape.outLeft) / 2) \
        ⋃ i, ball (B.holeCentre zk zo i) (B.holeRadius ε i) ⊆
      B.pantsRegion \ (ball zk ε ∪ ball zo ε) := fun u hu =>
    ⟨⟨hu.1, fun h => hu.2 (mem_iUnion.2 (h.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩))⟩,
      fun h => hu.2 (mem_iUnion.2 (h.elim (fun h => ⟨2, h⟩) fun h => ⟨3, h⟩))⟩
  refine ⟨fun θ => hCG ?_, hsum ▸ winds_round_of_holes hrad0 hsub hdisj hρ0.le hO
    hk (hf.mono hCG) (fun u hu => hf0 u (hCG hu)) hwm⟩
  set m : ℂ := (((B.movingLeft 1 l + B.movingRight 1 l) / 2 : ℝ) : ℂ)
  have hon : dist (m + ρ * rim θ) m = ρ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_rim, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ0.le]
  refine ⟨mem_closedBall.2 ((dist_triangle _ m _).trans (by rw [hon]; linarith)), fun hi => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hi
  rw [mem_ball] at hi
  have e2 := dist_triangle (B.holeCentre zk zo i) (m + ρ * rim θ) m
  have e3 := dist_triangle (m + ρ * rim θ) (B.holeCentre zk zo i) m
  rw [hon] at e2 e3
  rcases hk i with ⟨-, h⟩ | ⟨-, h⟩ <;>
    linarith [dist_comm (B.holeCentre zk zo i) (m + ρ * rim θ)]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {ι : D.Surface → M}

/-- **Turns pass from the cores to the slid family.** -/
theorem carriesTurns (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) {top : Fin D.d → D.Surface}
    (htop : B.IsTopCorners top) :
    CarriesTurns ι B.shell B.slidBand B.slidWave B.turnRegion top := by
  intro L V τ hLc hτ hsign ξ ξ' hξ1 hξ'1 hξ hξ'
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  obtain ⟨zk, zo, h, hk, ho⟩ := B.exists_cornerPoints htop
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with d hd
  set ε : ℝ := B.δ * d / 400 with hε
  have hε0 : 0 < ε := div_pos (mul_pos hδ hd.1) (by norm_num)
  obtain ⟨U, hU, htopU, hcore, hslid, hoff⟩ :=
    B.exists_offSet htop h hk ho hd.1 hd.2 hε0 le_rfl
  refine ⟨U, hU, htopU, hcore, hslid, fun r hr hrp hturn j => ?_⟩
  by_cases hj : j = B.kept ∨ j = B.slid
  swap
  · have hΓj : B.slidBand j = B.shell j := if_neg hj
    have hξj : ξ' j = ξ j := by
      have e1 := hξ j (0, 0) (by simp)
      have e2 := hξ' j (0, 0) (by simp)
      rw [hΓj] at e2
      rcases hξ1 j with e | e <;> rcases hξ'1 j with e' | e' <;> rw [e, e'] <;>
        rw [e] at e1 <;> rw [e'] at e2 <;> push_cast at e1 e2 <;> linarith
    rw [hΓj, hξj]
    exact hturn j
  set G : Set ℂ := B.pantsRegion \ (ball zk ε ∪ ball zo ε)
  have hGW : G ⊆ B.window := sdiff_subset.trans B.pantsRegion_subset
  have hGP : ∀ u ∈ G, ι (B.chart u) ∈ ι '' (B.turnRegion \ U) := fun u hu =>
    mem_image_of_mem _ ⟨Or.inl (mem_image_of_mem _ hu.1),
      hoff u (hGW hu) (fun h => hu.2 (Or.inl h)) fun h => hu.2 (Or.inr h)⟩
  set f : ℂ → ℂ := fun u => normal (r (ι (B.chart u))) (discVel ι L B.chart u 1)
  have hfc : ContinuousOn f G := by
    have h1 : ContinuousOn (fun u => r (ι (B.chart u))) G := hr.comp (g := r)
      (f := fun u => ι (B.chart u)) (hι.continuous.comp_continuousOn
        (B.isDisc.contMDiffOn.continuousOn.mono (hGW.trans B.window_subset))) hGP
    have h2 : ContinuousOn (fun u => discVel ι L B.chart u 1) G :=
      (continuousOn_discVel hι hLc B.isDisc 1).mono (hGW.trans B.window_subset)
    exact continuous_normal.comp_continuousOn
      (f := fun u => (r (ι (B.chart u)), discVel ι L B.chart u 1)) (h1.prodMk h2)
  have hf0 : ∀ u ∈ G, f u ≠ 0 := fun u hu => by
    have hw := discVel_sign hι B.isDisc hsign (B.window_subset (hGW hu)) (w := V)
    refine normal_ne_zero (fun e => ?_) (hrp _ (hGP u hu)).1 (hrp _ (hGP u hu)).2
      (ne_smul_of_triple_ne_zero (Y := discVel ι L B.chart u Complex.I) fun e => ?_)
    · change L (ι (B.chart u)) (V (ι (B.chart u))) = 0 at e
      rw [e] at hw
      simp [triple] at hw
    · change triple (L (ι (B.chart u)) (V (ι (B.chart u)))) _ _ = 0 at e
      rw [e, mul_zero] at hw
      exact lt_irrefl _ hw
  have hd1 : |d| < 1 := by rw [abs_of_pos hd.1]; linarith [hd.2]
  have hside : ∀ (l : Fin D.d) (c R : ℝ),
      (c = ((B.shape.keptLeft + B.shape.keptRight) / 2) ∧ R = ((B.shape.keptRight -
          B.shape.keptLeft) / 2) ∨ c = ((B.shape.oldLeft + B.shape.oldRight) / 2) ∧ R =
              ((B.shape.oldRight - B.shape.oldLeft) / 2)) →
      B.shell l = roundBand B.chart c R B.δ → ∀ s : ℤ, s = 1 ∨ s = -1 →
        Winds (fun θ => f ((c : ℂ) + roundRadius R B.δ (s * d) * rim θ)) ((s - 1) * τ) := by
    intro l c R hcR he
    have hR : B.δ ≤ R := by rcases hcR with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> linarith
    have hW : ∀ θ y, |y| ≤ 2 → roundPoint c R B.δ (θ, y) ∈ B.domain := fun θ y hy => by
      refine B.window_subset ?_
      rcases hcR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine B.mem_window_of_near (Or.inl ⟨rfl, rfl⟩) ?_
        rw [norm_roundPoint_sub (by linarith)]
        exact abs_roundRadius_sub_le (by linarith) hδ hy
      · refine B.mem_window_of_near (Or.inr ⟨rfl, rfl⟩) ?_
        rw [norm_roundPoint_sub (by linarith)]
        exact abs_roundRadius_sub_le (by linarith) hδ hy
    refine (hasSideTurns_roundBand_iff hι hLc B.isDisc hτ hsign (by linarith) hδ hW (hξ1 l)
      (fun p hp => he ▸ hξ l p hp) hd1 hr hrp fun t s hs => hGP _ ?_).1 (he ▸ hturn l)
    obtain ⟨b, g', -⟩ := B.roundRadius_side (R := R) (δ₀ := B.δ) hd.1 (by linarith) le_rfl hR
      (left_mem_Icc.2 hd.2) hs
    have hu : dist (roundPoint c R B.δ (t, s * d)) (c : ℂ) = roundRadius R B.δ (s * d) := by
      rw [dist_eq_norm, norm_roundPoint_sub (by linarith)]
    rw [abs_le] at b
    have hεd : 2 * ε = B.δ * d / 200 := by simp only [hε]; ring
    have hεδ : ε ≤ B.δ / 100 := by simp only [hε]; nlinarith [hd.2]
    refine ⟨B.mem_pantsRegion_of_near hcR (by linarith) (by linarith), ?_⟩
    rintro (hm | hm)
    · rcases hcR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact notMem_ball_of_circle h.dist_kept (by rw [hu]; linarith) hm
      · rw [mem_ball] at hm
        linarith [(h.far _).2 (hu.symm ▸ abs_le.2 ⟨b.1, b.2⟩)]
    · rcases hcR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [mem_ball] at hm
        linarith [(h.far _).1 (hu.symm ▸ abs_le.2 ⟨b.1, b.2⟩)]
      · exact notMem_ball_of_circle h.dist_old (by rw [hu]; linarith) hm
  have hall := fun (s : ℤ) (hs : s = 1 ∨ s = -1) => B.winds_slid h hd.1 hd.2 hε0 le_rfl hfc hf0
    (hside B.kept _ _ (Or.inl ⟨rfl, rfl⟩) B.shell_kept)
    (hside B.slid _ _ (Or.inr ⟨rfl, rfl⟩) B.shell_slid) hj hs
  have hband : B.slidBand j = roundBand B.chart ((B.movingLeft 1 j + B.movingRight 1 j) / 2)
      ((B.movingRight 1 j - B.movingLeft 1 j) / 2) (B.δ / 100) := if_pos hj
  rw [hband]
  exact (hasSideTurns_roundBand_iff hι hLc B.isDisc hτ hsign
    (by linarith [(B.movingLeft_spec 1 j).1]) (by linarith)
    (fun θ y hy => B.window_subset (B.roundPoint_mem_window θ hy)) (hξ'1 j)
    (fun p hp => hband ▸ hξ' j p hp) hd1 hr hrp fun t s hs => hGP _ ((hall s hs).1 t)).2
    fun s hs => (hall s hs).2

end SlideBase

end FurtherProofs.RationalSurgery.FloerAnalysis.HS
