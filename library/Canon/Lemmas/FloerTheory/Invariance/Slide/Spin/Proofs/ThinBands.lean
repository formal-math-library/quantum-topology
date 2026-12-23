/-
Band coordinates for the thin family and a set about common points with the cores that they avoid.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCore
import Canon.Lemmas.FloerTheory.Invariance.Slide.Spin.Proofs.PantsTurns

/-!
# Coordinates about a thin slide

The thin family consists of graphs in band coordinates: waves in the bands off the pants, the core
of a round band for the kept circle, and for the slid one the core of a round band in the disc
composed with the scaling by its profile.  For a thin width these bands lie on the enlarged
pants, and at every height some open set about common points with the cores, one on each number,
misses the lines beside both families.

## Main definitions

* `FloerTheory.Slide.thinBand`, `thinWave`: the coordinates and the heights in them.

## Main results

* `FloerTheory.Slide.exists_cornerPoints`: the common points on the pants in the plane.
* `FloerTheory.Slide.exists_thinWidth`: a width for the bands.
* `FloerTheory.Slide.graphCoordinates_thinBand`: the family consists of graphs.
* `FloerTheory.Slide.exists_offSet`: the set about the common points.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function HeegaardFloer HeegaardFloer.CurveFamily PoleDegree EulerVect
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy FloerAnalysis.SpinClass FarFloer.Signs

noncomputable section

namespace FloerTheory.Slide

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {K : Set S} (B : SlideFrame S d K)

/-- Coordinates about the thin family, of width `δ'` on the pants. -/
def thinBand (ν η δ' : ℝ) (l : Fin d) : ℝ × ℝ → S :=
  if l = B.slid then roundBand (B.chart ∘ profileMap (slidProfile B ν η))
      ((B.shape.oldLeft + η + (B.shape.keptRight + η)) / 2)
      ((B.shape.keptRight + η - (B.shape.oldLeft + η)) / 2) δ'
  else if l = B.kept then roundBand B.chart ((B.shape.keptLeft + B.shape.keptRight) / 2 + η / 2)
      ((B.shape.keptRight - B.shape.keptLeft) / 2) δ'
  else B.shell l

/-- The heights of the thin family in these coordinates. -/
def thinWave (η : ℝ) (l : Fin d) : ℝ → ℝ :=
  if l = B.slid ∨ l = B.kept then fun _ => 0 else wave (η, 0)

variable {B} [CompactSpace S] {ν η : ℝ} (P : IsThinParam B ν η)
include P

/-- **Common points on the pants**, in the plane. -/
theorem exists_cornerPoints {top : Fin d → S}
    (htop : ∀ l, top l ∈ range (B.coreCurve l) ∩ range (thinFamily B ν η l)) :
    ∃ zk zo, top B.kept = B.chart zk ∧ top B.slid = B.chart zo ∧
      dist zk (((B.shape.keptLeft + B.shape.keptRight) / 2 : ℝ) : ℂ) =
        (B.shape.keptRight - B.shape.keptLeft) / 2 ∧
      dist zk (((B.shape.keptLeft + B.shape.keptRight) / 2 + η / 2 : ℝ) : ℂ) =
        (B.shape.keptRight - B.shape.keptLeft) / 2 ∧
      thinForm B ν η zk < 0 ∧
      dist zo (((B.shape.oldLeft + B.shape.oldRight) / 2 : ℝ) : ℂ) =
        (B.shape.oldRight - B.shape.oldLeft) / 2 ∧
      thinForm B ν η zo = 0 := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have hη := P.η_pos; have := P.η_le
  have hdom : ∀ {a b : ℝ}, a < b → a ∈ B.shape.axis (8 * B.δ) → b ∈ B.shape.axis (8 * B.δ) →
      roundCircle a b ⊆ B.domain := fun hab ha hb =>
    range_roundCurve hab ▸ (B.range_roundCurve_subset_window hab ha hb).trans B.window_subset
  have hold := hdom B.shape.old_lt (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
    (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
  have hkept := hdom B.shape.kept_lt (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
    (Or.inr ⟨by linarith, by linarith⟩)
  have hkept' := hdom (show B.shape.keptLeft + η / 2 < B.shape.keptRight + η / 2 by linarith)
    (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩)
  obtain ⟨zk, hzk, ek⟩ := (range_coreCurve_round (B := B)).2.subset (htop B.kept).1
  obtain ⟨zk', hzk', ek'⟩ : top B.kept ∈
      B.chart '' roundCircle (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) := by
    rw [← range_roundCurve (by linarith), ← range_comp, ← thinFamily_kept]
    exact (htop B.kept).2
  obtain rfl := B.isDisc.injOn (hkept hzk) (hkept' hzk') (ek.trans ek'.symm)
  obtain ⟨zo, hzo, eo⟩ := (range_coreCurve_round (B := B)).1.subset (htop B.slid).1
  obtain ⟨u, hu⟩ := (htop B.slid).2
  rw [thinFamily_slid] at hu
  have eu := B.isDisc.injOn (B.window_subset (P.range_thinCurve_subset (s := 1)
    ⟨zero_le_one, le_rfl⟩ ⟨u, by simp [thinCurve, movingProfile, profileMap]⟩)) (hold hzo)
    (hu.trans eo.symm)
  refine ⟨zk, zo, ek.symm, eo.symm, mem_sphere.1 ((roundForm_eq_zero_iff (by linarith) zk).1 hzk),
    ?_, (thinForm_neg_of_roundForm P le_rfl (by linarith) (by simpa using le_of_eq hzk)).1,
    mem_sphere.1 ((roundForm_eq_zero_iff (by linarith) zo).1 hzo),
    (mem_range_thinCurve_iff P zo).1 ⟨u, eu⟩⟩
  convert mem_sphere.1 ((roundForm_eq_zero_iff (by linarith) zk).1 hzk') using 2
  · congr 2; ring
  · ring

/-- **A width of the bands**: the bands about the thin slid circle lie strictly on the enlarged
pants, outside the preimage of a point inside it. -/
theorem exists_thinWidth {zk : ℂ} (hzk : thinForm B ν η zk < 0) :
    ∃ δ', 0 < δ' ∧ δ' ≤ B.δ ∧ ∀ θ y : ℝ, |y| ≤ 2 →
      profileMap (slidProfile B ν η)
        (roundPoint ((B.shape.oldLeft + η + (B.shape.keptRight + η)) / 2)
          ((B.shape.keptRight + η - (B.shape.oldLeft + η)) / 2) δ' (θ, y)) ∈
        {u : ℂ | dist u (((B.shape.outLeft + B.shape.outRight) / 2 : ℝ) : ℂ) <
            (B.shape.outRight - B.shape.outLeft) / 2 + 8 * B.δ ∧
          (B.shape.keptRight - B.shape.keptLeft) / 2 - 8 * B.δ <
            dist u (((B.shape.keptLeft + B.shape.keptRight) / 2 : ℝ) : ℂ) ∧
          (B.shape.oldRight - B.shape.oldLeft) / 2 - 8 * B.δ <
            dist u (((B.shape.oldLeft + B.shape.oldRight) / 2 : ℝ) : ℂ)} ∧
      dist (profileMap (fun x => (slidProfile B ν η x)⁻¹) zk)
          (((B.shape.oldLeft + η + (B.shape.keptRight + η)) / 2 : ℝ) : ℂ) <
        roundRadius ((B.shape.keptRight + η - (B.shape.oldLeft + η)) / 2) δ' y := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have := P.η_pos
  refine exists_bandWidth P.contDiff_slidProfile.continuous ?_ (by linarith) hδ
    ((dist_preimage_iff P zk).1.2 hzk) fun θ => thinForm_eq_zero_dist P ?_
  · simp only [ofPred_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt continuous_const (by fun_prop)).inter
        (isOpen_lt continuous_const (by fun_prop)))
  · rw [← (dist_preimage_iff P _).2, (profileMap_inv P.slidProfile_pos _).1, dist_eq_norm,
      add_sub_cancel_left, norm_mul, norm_rim, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]

variable {δ' : ℝ} (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ B.δ)
include hδ'0 hδ'1

/-- The round bands about the cores and the thin kept circle lie on the enlarged pants. -/
theorem roundPoint_mem_pants (θ : ℝ) {y : ℝ} (hy : |y| ≤ 2) :
    roundPoint ((B.shape.keptLeft + B.shape.keptRight) / 2)
        ((B.shape.keptRight - B.shape.keptLeft) / 2) B.δ (θ, y) ∈
      (B.shape.enlarge B.small).pants ∧
    roundPoint ((B.shape.oldLeft + B.shape.oldRight) / 2)
        ((B.shape.oldRight - B.shape.oldLeft) / 2) B.δ (θ, y) ∈
      (B.shape.enlarge B.small).pants ∧
    roundPoint ((B.shape.keptLeft + B.shape.keptRight) / 2 + η / 2)
        ((B.shape.keptRight - B.shape.keptLeft) / 2) δ' (θ, y) ∈
      (B.shape.enlarge B.small).pants := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have := P.η_pos; have := P.η_le
  have key : ∀ (c R w : ℝ), 0 < R → 0 < w → w ≤ B.δ →
      |dist (roundPoint c R w (θ, y)) (c : ℂ) - R| ≤ 4 * B.δ := fun c R w hR hw hwδ => by
    rw [dist_eq_norm, norm_roundPoint_sub hR]
    exact (abs_roundRadius_sub_le hR hw hy).trans (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 (key ((B.shape.keptLeft + B.shape.keptRight) / 2)
      ((B.shape.keptRight - B.shape.keptLeft) / 2) B.δ (by linarith) hδ le_rfl)
    set z := roundPoint ((B.shape.keptLeft + B.shape.keptRight) / 2)
      ((B.shape.keptRight - B.shape.keptLeft) / 2) B.δ (θ, y)
    obtain ⟨e1, e2⟩ := (pants_dist B z).1 (by linarith)
    exact mem_enlarge_of_dist B e1.le (by linarith) (by linarith)
  · obtain ⟨h1, h2⟩ := abs_le.1 (key ((B.shape.oldLeft + B.shape.oldRight) / 2)
      ((B.shape.oldRight - B.shape.oldLeft) / 2) B.δ (by linarith) hδ le_rfl)
    set z := roundPoint ((B.shape.oldLeft + B.shape.oldRight) / 2)
      ((B.shape.oldRight - B.shape.oldLeft) / 2) B.δ (θ, y)
    obtain ⟨e1, e2⟩ := (pants_dist B z).2 (by linarith)
    exact mem_enlarge_of_dist B e1.le (by linarith) (by linarith)
  · obtain ⟨h1, h2⟩ := abs_le.1 (key ((B.shape.keptLeft + B.shape.keptRight) / 2 + η / 2)
      ((B.shape.keptRight - B.shape.keptLeft) / 2) δ' (by linarith) hδ'0 hδ'1)
    set z := roundPoint ((B.shape.keptLeft + B.shape.keptRight) / 2 + η / 2)
      ((B.shape.keptRight - B.shape.keptLeft) / 2) δ' (θ, y)
    have e : dist (((B.shape.keptLeft + B.shape.keptRight) / 2 + η / 2 : ℝ) : ℂ)
        (((B.shape.keptLeft + B.shape.keptRight) / 2 : ℝ) : ℂ) = η / 2 := by
      rw [dist_ofReal_ofReal, abs_of_nonneg (by linarith)]; ring
    have e3 := dist_triangle z
      (((B.shape.keptLeft + B.shape.keptRight) / 2 + η / 2 : ℝ) : ℂ)
      (((B.shape.keptLeft + B.shape.keptRight) / 2 : ℝ) : ℂ)
    have e4 := dist_triangle_right z
      (((B.shape.keptLeft + B.shape.keptRight) / 2 + η / 2 : ℝ) : ℂ)
      (((B.shape.keptLeft + B.shape.keptRight) / 2 : ℝ) : ℂ)
    obtain ⟨e1, e2⟩ := (pants_dist B z).1 (by linarith)
    exact mem_enlarge_of_dist B e1.le (by linarith) (by linarith)

variable (hband : ∀ θ y : ℝ, |y| ≤ 2 → profileMap (slidProfile B ν η)
  (roundPoint ((B.shape.oldLeft + η + (B.shape.keptRight + η)) / 2)
    ((B.shape.keptRight + η - (B.shape.oldLeft + η)) / 2) δ' (θ, y)) ∈
      (B.shape.enlarge B.small).pants)
include hband

/-- **The thin family consists of graphs** in its coordinates. -/
theorem graphCoordinates_thinBand (hη4 : η ≤ 1 / 4) :
    GraphCoordinates (thinBand B ν η δ') (thinWave B η) (thinFamily B ν η) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have hη := P.η_pos
  have hspec := thinFamilyAt_spec P (s := 1) ⟨zero_le_one, le_rfl⟩
  have hw : |((η, (0 : ℝ))).1| + |((η, (0 : ℝ))).2| = η := by simp [abs_of_pos hη]
  refine ⟨fun l => ?_, Diag.isCurveFamily_of_isSmoothEmbedding (fun l => (hspec.1 l).1) hspec.2,
    fun l => ?_, fun l => ?_, fun l t => ?_, fun l t => ?_⟩
  · unfold thinBand
    split_ifs with hs hk
    · exact isBand_roundBand (isDisc_thinChart P) (by linarith) hδ'0
        fun θ y hy => B.enlarge_subset (hband θ y hy)
    · exact isBand_roundBand B.isDisc (by linarith) hδ'0 fun θ y hy =>
        B.window_subset (B.enlarge_subset (roundPoint_mem_pants P hδ'0 hδ'1 θ hy).2.2)
    · exact B.isBandFamily_shell.isBand l
  all_goals unfold thinWave
  · split_ifs
    exacts [differentiable_const _, by unfold wave; fun_prop]
  · split_ifs
    exacts [fun _ => rfl, periodic_wave _]
  · split_ifs
    exacts [by norm_num, (abs_wave_le _ t).trans (hw.le.trans hη4)]
  · unfold thinBand
    by_cases hs : l = B.slid
    · subst hs
      simp [thinFamily_slid, thinCurve, roundBand, roundPoint, roundCurve, heightClamp_of_abs_le,
        roundRadius, Real.sqrt_sq (show (0 : ℝ) ≤
          (B.shape.keptRight - B.shape.oldLeft) / 2 by linarith), Circle.coe_exp]
    by_cases hk : l = B.kept
    · subst hk
      simp [thinFamily_kept, B.kept_ne, roundBand, roundPoint, roundCurve, heightClamp_of_abs_le,
        roundRadius, Real.sqrt_sq (show (0 : ℝ) ≤
          (B.shape.keptRight - B.shape.keptLeft) / 2 by linarith), Circle.coe_exp]
      congr 1
      ring
    · rw [thinFamily_other B ν η hs hk, if_neg hs, if_neg hk, if_neg (not_or.2 ⟨hs, hk⟩),
        B.isBandFamily_shell.bandCurve_exp (by rw [hw]; linarith)]

/-- **A set about the common points** off the lines at heights from `e₀` on beside both families;
off two small discs it misses the window. -/
theorem exists_offSet (hη4 : η ≤ 1 / 4) {top : Fin d → S}
    (htop : ∀ l, top l ∈ range (B.coreCurve l) ∩ range (thinFamily B ν η l)) {zk zo : ℂ}
    (hk : top B.kept = B.chart zk) (ho : top B.slid = B.chart zo)
    {c R ck Rk co Ro : ℝ} (hc : c = (B.shape.oldLeft + η + (B.shape.keptRight + η)) / 2)
    (hR : R = (B.shape.keptRight + η - (B.shape.oldLeft + η)) / 2)
    (hck : ck = (B.shape.keptLeft + B.shape.keptRight) / 2)
    (hRk : Rk = (B.shape.keptRight - B.shape.keptLeft) / 2)
    (hco : co = (B.shape.oldLeft + B.shape.oldRight) / 2)
    (hRo : Ro = (B.shape.oldRight - B.shape.oldLeft) / 2)
    (hk₀ : dist zk (ck : ℂ) = Rk) (hk₁ : dist zk ((ck + η / 2 : ℝ) : ℂ) = Rk)
    (ho₀ : dist zo (co : ℂ) = Ro) (ho₁ : thinForm B ν η zo = 0)
    (hin : ∀ y : ℝ, |y| ≤ 2 → dist (profileMap (fun x => (slidProfile B ν η x)⁻¹) zk) (c : ℂ) <
      roundRadius R δ' y)
    {e₀ : ℝ} (he0 : 0 < e₀) (he4 : e₀ ≤ 1 / 4) :
    ∃ (ε : ℝ) (U : Set S), 0 < ε ∧ ε ≤ B.δ ∧
      (roundRadius Rk B.δ (-e₀) + ε < Rk ∧ Rk + ε ≤ roundRadius Rk B.δ e₀) ∧
      (roundRadius Ro B.δ (-e₀) + ε < Ro ∧ Ro + ε ≤ roundRadius Ro B.δ e₀) ∧
      (∀ u : ℂ, (∃ (t : ℝ) (s : ℤ), (s = 1 ∨ s = -1) ∧
          (u = roundPoint ck Rk B.δ (t, s * e₀) ∨ u = roundPoint co Ro B.δ (t, s * e₀) ∨
            u = roundPoint (ck + η / 2) Rk δ' (t, s * e₀) ∨
            u = profileMap (slidProfile B ν η) (roundPoint c R δ' (t, s * e₀)))) →
        ε ≤ dist u zk ∧ ε ≤ dist u zo) ∧
      IsOpen U ∧ range top ⊆ U ∧
      (∀ i (t e : ℝ) (s : ℤ), e ∈ Icc e₀ (1 / 4) → s = 1 ∨ s = -1 → B.shell i (t, s * e) ∉ U) ∧
      (∀ i (t l e : ℝ) (s : ℤ), l ∈ Icc (0 : ℝ) 1 → e ∈ Icc e₀ (1 / 4) → s = 1 ∨ s = -1 →
        thinBand B ν η δ' i (t, l * thinWave B η i t + s * e) ∉ U) ∧
      ∀ u ∈ B.window, ε ≤ dist u zk → ε ≤ dist u zo → B.chart u ∉ U := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have hη := P.η_pos; have := P.η_le
  have hkd := fun z => (pants_dist B z).1
  have hod := fun z => (pants_dist B z).2
  simp only [← hck, ← hRk, ← hco, ← hRo] at hkd hod
  have hRk0 : 0 < Rk := by linarith
  have hRo0 : 0 < Ro := by linarith
  have hR0 : 0 < R := by linarith
  have hk0 := P.slidProfile_pos
  set Q : ℂ → ℂ := profileMap fun x => (slidProfile B ν η x)⁻¹ with hQ
  have hQc : Continuous Q := continuous_profileMap
    (P.contDiff_slidProfile.continuous.inv₀ fun x => (hk0 x).ne')
  -- the closed set of the lines
  set J : ℝ → ℝ → Set ℝ := fun r w => Icc (roundRadius r w (-(1 / 4))) (roundRadius r w (-e₀)) ∪
    Icc (roundRadius r w e₀) (roundRadius r w (1 / 4)) with hJ
  have hJc : ∀ r w, IsClosed (J r w) := fun r w => isClosed_Icc.union isClosed_Icc
  have hJlo : ∀ {r w x : ℝ}, 0 < r → 0 < w → x ∈ J r w → roundRadius r w (-(1 / 4)) ≤ x := by
    rintro r w x hr hw (h | h)
    exacts [h.1, ((strictMono_roundRadius hr hw).monotone (by linarith)).trans h.1]
  have hJhi : ∀ {r w x : ℝ}, 0 < r → 0 < w → w ≤ B.δ → x ∈ J r w → x ≤ r + 4 * B.δ := by
    intro r w x hr hw hwδ hx
    have h1 : x ≤ roundRadius r w (1 / 4) := hx.elim
      (fun h => h.2.trans ((strictMono_roundRadius hr hw).monotone (by linarith))) fun h => h.2
    have h2 := abs_le.1 (abs_roundRadius_sub_le hr hw (y := 1 / 4) (by norm_num [abs_of_pos]))
    linarith
  have hJmid : ∀ {r w : ℝ}, 0 < r → 0 < w → r ∉ J r w := by
    intro r w hr hw h
    obtain ⟨-, h1, h2⟩ := roundRadius_sides hr hw he0
    exact h.elim (fun h => by linarith [h.2]) fun h => by linarith [h.1]
  set X : Set ℂ := {u | dist u (ck : ℂ) ∈ J Rk B.δ ∨ dist u (co : ℂ) ∈ J Ro B.δ ∨
    dist u ((ck + η / 2 : ℝ) : ℂ) ∈ J Rk δ' ∨ dist (Q u) (c : ℂ) ∈ J R δ'} with hX
  have hXc : IsClosed X := by
    simp only [hX, ofPred_or]
    exact ((hJc _ _).preimage (by fun_prop)).union (((hJc _ _).preimage (by fun_prop)).union
      (((hJc _ _).preimage (by fun_prop)).union ((hJc _ _).preimage (by fun_prop))))
  have hzkX : zk ∉ X := by
    rintro (h | h | h | h)
    · exact hJmid hRk0 hδ (hk₀ ▸ h)
    · linarith [hJhi hRo0 hδ le_rfl h, (hkd zk (by linarith)).2]
    · exact hJmid hRk0 hδ'0 (hk₁ ▸ h)
    · linarith [hJlo hR0 hδ'0 h, hin (-(1 / 4)) (by norm_num [abs_of_pos])]
  have hzoX : zo ∉ X := by
    rintro (h | h | h | h)
    · linarith [hJhi hRk0 hδ le_rfl h, (hod zo (by linarith)).2]
    · exact hJmid hRo0 hδ (ho₀ ▸ h)
    · have e : dist ((ck + η / 2 : ℝ) : ℂ) (ck : ℂ) = η / 2 := by
        rw [dist_ofReal_ofReal, abs_of_nonneg (by linarith)]; ring
      linarith [hJhi hRk0 hδ'0 hδ'1 h, (hod zo (by linarith)).2,
        dist_triangle zo ((ck + η / 2 : ℝ) : ℂ) (ck : ℂ)]
    · have e : dist (Q zo) (c : ℂ) = R := hc ▸ hR ▸ (dist_preimage_iff P zo).2.2 ho₁
      exact hJmid hR0 hδ'0 (e ▸ h)
  obtain ⟨ε₁, hε₁, hεk⟩ := Metric.isOpen_iff.1 hXc.isOpen_compl zk hzkX
  obtain ⟨ε₂, hε₂, hεo⟩ := Metric.isOpen_iff.1 hXc.isOpen_compl zo hzoX
  obtain ⟨-, a₁, a₂⟩ := roundRadius_sides hRk0 hδ he0
  obtain ⟨-, a₃, a₄⟩ := roundRadius_sides hRo0 hδ he0
  set m := min (min ε₁ ε₂) (min B.δ (min (min (Rk - roundRadius Rk B.δ (-e₀))
    (roundRadius Rk B.δ e₀ - Rk)) (min (Ro - roundRadius Ro B.δ (-e₀))
      (roundRadius Ro B.δ e₀ - Ro)))) with hm
  have hm0 : 0 < m := by simp [hm, hε₁, hε₂, hδ, a₁, a₂, a₃, a₄]
  obtain ⟨⟨m₁, m₂⟩, m₃, ⟨m₄, m₅⟩, m₆, m₇⟩ :
      (m ≤ ε₁ ∧ m ≤ ε₂) ∧ m ≤ B.δ ∧ (m ≤ Rk - roundRadius Rk B.δ (-e₀) ∧
        m ≤ roundRadius Rk B.δ e₀ - Rk) ∧ m ≤ Ro - roundRadius Ro B.δ (-e₀) ∧
          m ≤ roundRadius Ro B.δ e₀ - Ro := by
    have h := le_refl m
    nth_rw 2 [hm] at h
    simpa only [le_min_iff] using h
  set ε := m / 2 with hε
  have hfar : ∀ u ∈ X, ε ≤ dist u zk ∧ ε ≤ dist u zo := fun u hu =>
    ⟨not_lt.1 fun h => hεk (mem_ball.2 (by linarith)) hu,
      not_lt.1 fun h => hεo (mem_ball.2 (by linarith)) hu⟩
  have habs : ∀ {e : ℝ} {s : ℤ}, e ∈ Icc e₀ (1 / 4) → s = 1 ∨ s = -1 →
      |(s : ℝ) * e| ≤ 1 / 4 ∧ e₀ ≤ |(s : ℝ) * e| := fun {e s} he hs => by
    rcases hs with rfl | rfl <;> simp [abs_of_pos (he0.trans_le he.1)] <;>
      exact ⟨by linarith [he.2], he.1⟩
  have hline : ∀ {c' r w t e : ℝ} {s : ℤ}, 0 < r → 0 < w → e ∈ Icc e₀ (1 / 4) →
      s = 1 ∨ s = -1 → dist (roundPoint c' r w (t, s * e)) (c' : ℂ) ∈ J r w :=
    fun hr hw he hs => by
      rw [dist_eq_norm, norm_roundPoint_sub hr]
      exact (roundRadius_sides hr hw he0).1 _ he _ hs
  have hlineQ : ∀ {t e : ℝ} {s : ℤ}, e ∈ Icc e₀ (1 / 4) → s = 1 ∨ s = -1 →
      profileMap (slidProfile B ν η) (roundPoint c R δ' (t, s * e)) ∈ X := fun {t e s} he hs => by
    refine Or.inr (Or.inr (Or.inr ?_))
    rw [hQ, (profileMap_inv hk0 _).1]
    exact hline hR0 hδ'0 he hs
  -- the open set
  set Oq : Set (ℝ × ℝ) := {p | |p.2| < e₀ / 2 ∧ |wave (η, 0) p.1| < e₀ / 2}
  have hOq : IsOpen Oq := (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).inter
    (isOpen_lt (continuous_abs.comp ((by unfold wave; fun_prop : Continuous (wave (η, 0))).comp
      continuous_fst)) continuous_const)
  have hOqs : ∀ p ∈ Oq, |p.2| < 1 := fun p hp => hp.1.trans (by linarith)
  have hballW : ball zk ε ∪ ball zo ε ⊆ B.window := by
    rintro u (hu | hu) <;> rw [mem_ball] at hu
    · have e := abs_le.1 (_root_.abs_dist_sub_le u zk (ck : ℂ))
      rw [hk₀] at e
      obtain ⟨e1, e2⟩ := hkd u (by linarith)
      exact B.enlarge_subset (mem_enlarge_of_dist B e1.le (by rw [← hck, ← hRk]; linarith)
        (by rw [← hco, ← hRo]; linarith))
    · have e := abs_le.1 (_root_.abs_dist_sub_le u zo (co : ℂ))
      rw [ho₀] at e
      obtain ⟨e1, e2⟩ := hod u (by linarith)
      exact B.enlarge_subset (mem_enlarge_of_dist B e1.le (by rw [← hck, ← hRk]; linarith)
        (by rw [← hco, ← hRo]; linarith))
  set U : Set S := B.chart '' (ball zk ε ∪ ball zo ε) ∪
    ⋃ (l : Fin d) (_ : ¬(l = B.slid ∨ l = B.kept)), B.shell l '' Oq
  have hoffW : ∀ u ∈ B.window, ε ≤ dist u zk → ε ≤ dist u zo → B.chart u ∉ U := by
    rintro u hu huk huo (⟨v, hv, e⟩ | hm)
    · rw [B.isDisc.injOn (B.window_subset (hballW hv)) (B.window_subset hu) e] at hv
      exact hv.elim (fun h => (mem_ball.1 h).not_ge huk) fun h => (mem_ball.1 h).not_ge huo
    · obtain ⟨l, hl, p, hp, e⟩ := mem_iUnion₂.1 hm
      exact B.shell_window l (not_or.1 hl).2 (not_or.1 hl).1 p (hOqs p hp) ⟨u, hu, e.symm⟩
  have hoffB : ∀ l, ¬(l = B.slid ∨ l = B.kept) → ∀ p : ℝ × ℝ, |p.2| < 1 →
      (∀ k : ℤ, (p.1 + k * (2 * π), p.2) ∉ Oq) → B.shell l p ∉ U := by
    rintro l hl p hp hk' (⟨v, hv, e⟩ | hm)
    · exact B.shell_window l (not_or.1 hl).2 (not_or.1 hl).1 p hp ⟨v, hballW hv, e⟩
    · obtain ⟨j, -, hm⟩ := mem_iUnion₂.1 hm
      exact notMem_image_band injective_id B.isBandFamily_shell hOqs hp hk'
        ((image_id (⋃ i, B.shell i '' Oq)).symm ▸ mem_iUnion.2 ⟨j, hm⟩)
  refine ⟨ε, U, by linarith, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ?_, (B.isDisc.isOpen_image (isOpen_ball.union isOpen_ball)
      (hballW.trans B.window_subset)).union (isOpen_iUnion fun l => isOpen_iUnion fun _ =>
        B.isBandFamily_shell.isBandSystem.isOpen_image l Oq hOq
          fun p hp => ⟨mem_univ _, abs_lt.1 (hOqs p hp)⟩), ?_, ?_, ?_, hoffW⟩
  · rintro u ⟨t, s, hs, rfl | rfl | rfl | rfl⟩ <;> refine hfar _ ?_
    · exact Or.inl (hline hRk0 hδ ⟨le_rfl, he4⟩ hs)
    · exact Or.inr (Or.inl (hline hRo0 hδ ⟨le_rfl, he4⟩ hs))
    · exact Or.inr (Or.inr (Or.inl (hline hRk0 hδ'0 ⟨le_rfl, he4⟩ hs)))
    · exact hlineQ ⟨le_rfl, he4⟩ hs
  · rintro _ ⟨l, rfl⟩
    by_cases hl : l = B.slid ∨ l = B.kept
    · rcases hl with rfl | rfl
      · exact Or.inl ⟨zo, Or.inr (mem_ball_self (by linarith)), ho.symm⟩
      · exact Or.inl ⟨zk, Or.inl (mem_ball_self (by linarith)), hk.symm⟩
    obtain ⟨hls, hlk⟩ := not_or.1 hl
    obtain ⟨hc', hs'⟩ := htop l
    rw [B.range_coreCurve] at hc'
    obtain ⟨t, ht⟩ := hc'
    rw [thinFamily_other B ν η hls hlk, B.isBandFamily_shell.range_bandCurve] at hs'
    obtain ⟨t', ht'⟩ := hs'
    have hlt : |wave (η, 0) t'| < 1 :=
      (abs_wave_le _ t').trans_lt (by simpa [abs_of_pos hη] using P.η_lt)
    obtain ⟨e, k, hk'⟩ := (B.isBandFamily_shell.isBand l).injective (t', wave (η, 0) t') (t, 0)
      hlt (by simp) (ht'.trans ht.symm)
    simp only at e hk'
    refine Or.inr (mem_iUnion₂.2 ⟨l, hl, (t, 0), ⟨by simpa using he0, ?_⟩, ht⟩)
    show |wave (η, 0) t| < e₀ / 2
    rw [show t' = t + k * (2 * π) by linarith, (periodic_wave _).int_mul k t] at e
    rw [e, abs_zero]
    linarith
  · intro l t e s he hs
    obtain ⟨h4, h0⟩ := habs he hs
    by_cases hl : l = B.slid ∨ l = B.kept
    · have hmem := roundPoint_mem_pants P hδ'0 hδ'1 t (y := (s : ℝ) * e) (by linarith)
      rw [← hck, ← hRk, ← hco, ← hRo] at hmem
      rcases hl with rfl | rfl
      · rw [B.shell_slid, roundBand, heightClamp_of_abs_le (by linarith), ← hco, ← hRo]
        obtain ⟨f₁, f₂⟩ := hfar _ (Or.inr (Or.inl (hline (c' := co) (t := t) hRo0 hδ he hs)))
        exact hoffW _ (B.enlarge_subset hmem.2.1) f₁ f₂
      · rw [B.shell_kept, roundBand, heightClamp_of_abs_le (by linarith), ← hck, ← hRk]
        obtain ⟨f₁, f₂⟩ := hfar _ (Or.inl (hline (c' := ck) (t := t) hRk0 hδ he hs))
        exact hoffW _ (B.enlarge_subset hmem.1) f₁ f₂
    refine hoffB l hl _ (by dsimp only; linarith) fun k hk' => ?_
    have hk1 : |(s : ℝ) * e| < e₀ / 2 := hk'.1
    linarith
  · intro l t k e s hk' he hs
    obtain ⟨h4, h0⟩ := habs he hs
    by_cases hl : l = B.slid ∨ l = B.kept
    · unfold thinWave
      rw [if_pos hl, mul_zero, zero_add]
      rcases hl with rfl | rfl
      · rw [thinBand, if_pos rfl, roundBand, heightClamp_of_abs_le (by linarith), comp_apply,
          ← hc, ← hR]
        obtain ⟨f₁, f₂⟩ := hfar _ (hlineQ (t := t) he hs)
        have hb := hband t (s * e) (by linarith)
        rw [← hc, ← hR] at hb
        exact hoffW _ (B.enlarge_subset hb) f₁ f₂
      · rw [thinBand, if_neg B.kept_ne, if_pos rfl, roundBand,
          heightClamp_of_abs_le (by linarith), ← hck, ← hRk]
        obtain ⟨f₁, f₂⟩ :=
          hfar _ (Or.inr (Or.inr (Or.inl (hline (c' := ck + η / 2) (t := t) hRk0 hδ'0 he hs))))
        have hmem := (roundPoint_mem_pants P hδ'0 hδ'1 t (y := (s : ℝ) * e) (by linarith)).2.2
        rw [← hck, ← hRk] at hmem
        exact hoffW _ (B.enlarge_subset hmem) f₁ f₂
    obtain ⟨hls, hlk⟩ := not_or.1 hl
    unfold thinWave thinBand
    rw [if_neg hl, if_neg hls, if_neg hlk]
    have hwave : |k * wave (η, 0) t| ≤ |wave (η, 0) t| := by
      rw [abs_mul, abs_of_nonneg hk'.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hk'.2
    have h8 : |wave (η, 0) t| ≤ 1 / 4 := (abs_wave_le _ t).trans (by simp [abs_of_pos hη]; linarith)
    have htri := abs_add_le (k * wave (η, 0) t) (s * e)
    refine hoffB l hl _ (by dsimp only; linarith) fun m' hm' => ?_
    obtain ⟨hm1, hm2⟩ := hm'
    simp only at hm1 hm2
    rw [(periodic_wave _).int_mul m' t] at hm2
    have := abs_sub (k * wave (η, 0) t + s * e) (k * wave (η, 0) t)
    rw [add_sub_cancel_left] at this
    linarith

end FloerTheory.Slide

end
