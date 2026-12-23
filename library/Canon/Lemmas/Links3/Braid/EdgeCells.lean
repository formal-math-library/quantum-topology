import Canon.Lemmas.Braid.Homological.Rel.Assembly
import Canon.Lemmas.Links3.Braid.CellDetection
import Canon.Lemmas.Links3.Braid.LowerSheet
import Canon.Published3.Braid.EdgeCells

/-!
# The sheet of the lifted surfaces of pairs of points on the edges

The lifts `Published3.LawrenceKrammer.edgeSurface` are the translates of the lower section
`Braid.LKCover.lowerSec` by a power of `q`.
-/

open Braid Set

namespace Published3.LawrenceKrammer

variable {n : ℕ}

open LKCover in
/-- A point of a handle and a point of another handle form a lower pair. -/
theorem isLowerPair_handle {a b : Fin (n - 1)} (s : unitInterval) (z : edgePairs a b) :
    IsLowerPair (standardPunctures n) (handle baseWest s z.1.1) (handle baseEast s z.1.2) := by
  have off {w : ℂ} (hw : w ∉ punctures (standardPunctures n)) (hi : w.im ≤ 0) :
      ∀ p ∈ standardPunctures n, ¬((w - (p : ℂ)).re = 0 ∧ 0 ≤ (w - (p : ℂ)).im) := by
    rintro p hp ⟨h1, h2⟩
    rw [Complex.sub_im, im_standardPuncture_eq_zero hp, sub_zero] at h2
    refine hw ⟨p, hp, Complex.ext ?_ ?_⟩
    · rw [Complex.sub_re] at h1
      linarith
    · rw [im_standardPuncture_eq_zero hp]
      linarith
  have hx := handle_mem a norm_baseWest (by norm_num [baseWest]) s z.2.1.1
  have hy := handle_mem b norm_baseEast (by norm_num [baseEast]) s z.2.1.2
  refine ⟨mem_closedBall_zero_iff.1 hx.1, mem_closedBall_zero_iff.1 hy.1, off hx.2 ?_, off hy.2 ?_,
    (re_handle_lt s z.2.2).ne⟩
  · simp [handle, baseWest]
    nlinarith [s.2.2]
  · simp [handle, baseEast]
    nlinarith [s.2.2]

open LKCover in
/-- The pairs of real numbers on the edges are lower pairs. -/
theorem isLowerPair_edgePairs {a b : Fin (n - 1)} (z : edgePairs a b) :
    IsLowerPair (standardPunctures n) (z.1.1 : ℂ) (z.1.2 : ℂ) := by
  have h1 (d : ℂ) (x : ℝ) : handle d 1 x = x := by simp [handle]
  have h := isLowerPair_handle 1 z
  rwa [h1, h1] at h

open LKCover in
/-- **The sheet of the lifted surfaces**: they are the translates by `q ^ ⌈n / 2⌉` of the lower
section. -/
theorem edgeSurface_apply {a b : Fin (n - 1)} (z : edgePairs a b) :
    edgeSurface a b z =
      deck (standardPunctures n) (Multiplicative.ofAdd ((((n + 1) / 2 : ℕ) : ℤ), 0))
        (lowerSec (isLowerPair_edgePairs z)) := by
  have h := (isCoveringMap_proj _).eq_liftHomotopy_iff (H := handles a b)
    (f := ContinuousMap.const _ (base _)) (handles_zero a b)
    (fun w => deck (standardPunctures n) (Multiplicative.ofAdd ((((n + 1) / 2 : ℕ) : ℤ), 0))
      (lowerSec (isLowerPair_handle w.1 w.2)))
  have h0 (d : ℂ) (x : ℝ) : handle d 0 x = d := by simp [handle]
  have h1 (d : ℂ) (x : ℝ) : handle d 1 x = x := by simp [handle]
  refine (congrFun (h.2 ⟨fun w => ?_, rfl, fun w => ?_⟩) (1, z)).symm.trans
    (congrArg _ (lowerSec_congr _ _ (h1 _ _) (h1 _ _)))
  · refine (Homeomorph.continuous _).comp (continuous_lowerSec ?_ ?_ _) <;>
      · unfold handle
        fun_prop
  · exact (congrArg _ (lowerSec_congr _ (isLowerPair_base n) (h0 _ _) (h0 _ _))).trans
      (deck_lowerSec_base n)

open LKCover in
/-- **The logarithms on the lifted surfaces.** -/
theorem edgeSurface_logs {a b : Fin (n - 1)} (z : edgePairs a b) :
    (edgeSurface a b z).1.2.1.im =
        (a + b + 2 - 2 * n + 2 * ((n + 1) / 2 : ℕ) : ℝ) * Real.pi ∧
      (edgeSurface a b z).1.2.2 = (2 * Real.log (z.1.2 - z.1.1) : ℝ) := by
  rw [edgeSurface_apply]
  constructor
  · show (lowerProdLog (standardPunctures n) (z.1.1 : ℂ) (z.1.2 : ℂ) +
      ((((n + 1) / 2 : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)).im = _
    generalize (n + 1) / 2 = k
    rw [lowerProdLog,
      sum_standardPunctures n fun p => lowerLog ((z.1.1 : ℂ) - p) + lowerLog ((z.1.2 : ℂ) - p),
      Finset.sum_add_distrib, Complex.add_im, Complex.add_im, Complex.im_sum, Complex.im_sum,
      sum_im_lowerLog a z.2.1.1, sum_im_lowerLog b z.2.1.2]
    simp
    ring
  · show sepLog (z.1.1 : ℂ) (z.1.2 : ℂ) + ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) = _
    rw [Int.cast_zero, zero_mul, add_zero, sepLog_ofReal, abs_sub_comm,
      abs_of_pos (sub_pos.2 z.2.2)]

/-! ### The classes of the cells -/

open LKCover AlgebraicTopology

variable {ε : ℝ}

/-- The neighbourhood `badSet` of the ends at a small scale lies in `nearEnds`. -/
theorem badSet_subset_nearEnds {P : Finset (Metric.ball (0 : ℂ) 1)} {δ : ℝ} (hδ : 0 < δ)
    (h : 2 * δ ≤ ε) : PairConfig.badSet P 2 δ ⊆ nearEnds P ε := by
  intro c
  induction c using Quotient.inductionOn with
  | _ w =>
    intro hc
    refine ⟨w.1.1, w.1.2, w.2.1, w.2.2.1, w.2.2.2, rfl, ?_⟩
    simp only [Subtype.dist_eq, Complex.dist_eq]
    rcases PairConfig.exists_of_mk_mem_badSet hc with ⟨p, hp, h1⟩ | h1
    · exact Or.inr ⟨p, hp, h1.imp (fun h1 => h1.le.trans h) fun h1 => h1.le.trans h⟩
    · exact Or.inl (by linarith [h1.1])

/-- The lower section lies above `nearEnds` at the pairs in `nearEnds`. -/
theorem lowerSec_mem_above {P : Finset (Metric.ball (0 : ℂ) 1)} {x y : ℂ} (h : IsLowerPair P x y)
    (hxy : ‖x - y‖ ≤ ε ∨ ∃ p ∈ P, ‖x - p‖ ≤ ε ∨ ‖y - p‖ ≤ ε) :
    lowerSec h ∈ above P (nearEnds P ε) := by
  refine ⟨⟨x, mem_closedBall_zero_iff.2 h.norm_left⟩, ⟨y, mem_closedBall_zero_iff.2 h.norm_right⟩,
    h.left_notMem, h.right_notMem, fun e => h.ne (congrArg Subtype.val e), rfl, ?_⟩
  simpa only [Subtype.dist_eq, Complex.dist_eq] using hxy

/-- The lifted surfaces lie above `nearEnds` at the pairs in `nearEnds`. -/
theorem edgeSurface_mem_above {a b : Fin (n - 1)} (z : edgePairs a b)
    (h : z.1.2 - z.1.1 ≤ ε ∨
      ∃ j : Fin n, |z.1.1 - standardCoord n j| ≤ ε ∨ |z.1.2 - standardCoord n j| ≤ ε) :
    edgeSurface a b z ∈ above (standardPunctures n) (nearEnds _ ε) := by
  rw [edgeSurface_apply]
  refine mapsTo_deck _ _ _ (lowerSec_mem_above _ ?_)
  rcases h with h | ⟨j, h⟩
  · left
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_pos (sub_pos.2 z.2.2)]
  · obtain ⟨p, hp, hpj⟩ := mem_punctures_standardPunctures.2 ⟨j, rfl⟩
    refine Or.inr ⟨p, hp, ?_⟩
    rwa [hpj, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real]

/-- **The class of the triangle does not depend on where it is cut off.** -/
theorem ofTriangle_edgeSurface (a : Fin (n - 1)) (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) {η : ℝ}
    (hη : η ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) (hηε : η ≤ ε) :
    relativeHomology.ofTriangle ℤ (convex_edgePairs a a) univ
      (above (standardPunctures n) (nearEnds _ ε)) (subset_univ _) (edgeSurface a a)
      ⟨_, (triangle_mem a hη).1⟩ ⟨_, (triangle_mem a hη).2.1⟩ ⟨_, (triangle_mem a hη).2.2⟩ =
    relativeHomology.ofTriangle ℤ (convex_edgePairs a a) univ
      (above (standardPunctures n) (nearEnds _ ε)) (subset_univ _) (edgeSurface a a)
      ⟨_, (triangle_mem a hε).1⟩ ⟨_, (triangle_mem a hε).2.1⟩ ⟨_, (triangle_mem a hε).2.2⟩ := by
  have ha : (a : ℕ) + 1 < n := by omega
  have h1 : η ∈ Icc 0 ε := ⟨hη.1.le, hηε⟩
  have h2 : ε ∈ Icc 0 ε := ⟨hε.1.le, le_rfl⟩
  refine relativeHomology.ofTriangle_prism ℤ (convex_edgePairs a a) (subset_univ _)
    (fun _ => mem_univ _) ?_ ?_ ?_
  · have hd {c e : ℝ} (he : e ∈ Icc 0 ε) : c + 2 * e - (c + e) ≤ ε := by linarith [he.2]
    have hd' {c e : ℝ} (he : e ∈ Icc 0 ε) : c - e - (c - 2 * e) ≤ ε := by linarith [he.2]
    refine AffineMapsTo.of_convex (convex_sub_le ε) (fun i => ?_)
      fun z hz => edgeSurface_mem_above z (Or.inl hz)
    fin_cases i
    exacts [hd h2, hd' h2, hd h1, hd' h1]
  · refine AffineMapsTo.of_convex (convex_fst_abs_le (standardCoord n a) ε) (fun i => ?_)
      fun z hz => edgeSurface_mem_above z (Or.inr ⟨⟨a, by omega⟩, Or.inl hz⟩)
    fin_cases i
    exacts [abs_add_sub_le h2, abs_add_sub_le h2, abs_add_sub_le h1, abs_add_sub_le h1]
  · refine AffineMapsTo.of_convex (convex_snd_abs_le (standardCoord n (a + 1)) ε) (fun i => ?_)
      fun z hz => edgeSurface_mem_above z (Or.inr ⟨⟨a + 1, ha⟩, Or.inr hz⟩)
    fin_cases i
    exacts [abs_sub_sub_le h2, abs_sub_sub_le h2, abs_sub_sub_le h1, abs_sub_sub_le h1]

/-- **The class of the rectangle does not depend on where it is cut off.** -/
theorem ofSquare_edgeSurface {a b : Fin (n - 1)} (hab : a < b)
    (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) {η : ℝ} (hη : η ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3))
    (hηε : η ≤ ε) :
    relativeHomology.ofSquare ℤ (convex_edgePairs a b) univ
      (above (standardPunctures n) (nearEnds _ ε)) (subset_univ _) (edgeSurface a b)
      ⟨_, mem_edgePairs_of_lt hab (mem_Ioo_standardCoord a hη).1 (mem_Ioo_standardCoord b hη).1⟩
      ⟨_, mem_edgePairs_of_lt hab (mem_Ioo_standardCoord a hη).2 (mem_Ioo_standardCoord b hη).1⟩
      ⟨_, mem_edgePairs_of_lt hab (mem_Ioo_standardCoord a hη).2 (mem_Ioo_standardCoord b hη).2⟩
      ⟨_, mem_edgePairs_of_lt hab (mem_Ioo_standardCoord a hη).1 (mem_Ioo_standardCoord b hη).2⟩ =
    relativeHomology.ofSquare ℤ (convex_edgePairs a b) univ
      (above (standardPunctures n) (nearEnds _ ε)) (subset_univ _) (edgeSurface a b)
      ⟨_, mem_edgePairs_of_lt hab (mem_Ioo_standardCoord a hε).1 (mem_Ioo_standardCoord b hε).1⟩
      ⟨_, mem_edgePairs_of_lt hab (mem_Ioo_standardCoord a hε).2 (mem_Ioo_standardCoord b hε).1⟩
      ⟨_, mem_edgePairs_of_lt hab (mem_Ioo_standardCoord a hε).2 (mem_Ioo_standardCoord b hε).2⟩
      ⟨_, mem_edgePairs_of_lt hab (mem_Ioo_standardCoord a hε).1
        (mem_Ioo_standardCoord b hε).2⟩ := by
  have ha : (a : ℕ) + 1 < n := by omega
  have hb : (b : ℕ) + 1 < n := by omega
  have h1 : η ∈ Icc 0 ε := ⟨hη.1.le, hηε⟩
  have h2 : ε ∈ Icc 0 ε := ⟨hε.1.le, le_rfl⟩
  refine relativeHomology.ofSquare_prism ℤ (convex_edgePairs a b) (subset_univ _) ?_ ?_ ?_ ?_
  · refine AffineMapsTo.of_convex (convex_snd_abs_le (standardCoord n b) ε) (fun i => ?_)
      fun z hz => edgeSurface_mem_above z (Or.inr ⟨⟨b, by omega⟩, Or.inr hz⟩)
    fin_cases i
    exacts [abs_add_sub_le h2, abs_add_sub_le h2, abs_add_sub_le h1, abs_add_sub_le h1]
  · refine AffineMapsTo.of_convex (convex_fst_abs_le (standardCoord n (a + 1)) ε) (fun i => ?_)
      fun z hz => edgeSurface_mem_above z (Or.inr ⟨⟨a + 1, ha⟩, Or.inl hz⟩)
    fin_cases i
    exacts [abs_sub_sub_le h2, abs_sub_sub_le h2, abs_sub_sub_le h1, abs_sub_sub_le h1]
  · refine AffineMapsTo.of_convex (convex_snd_abs_le (standardCoord n (b + 1)) ε) (fun i => ?_)
      fun z hz => edgeSurface_mem_above z (Or.inr ⟨⟨b + 1, hb⟩, Or.inr hz⟩)
    fin_cases i
    exacts [abs_sub_sub_le h2, abs_sub_sub_le h2, abs_sub_sub_le h1, abs_sub_sub_le h1]
  · refine AffineMapsTo.of_convex (convex_fst_abs_le (standardCoord n a) ε) (fun i => ?_)
      fun z hz => edgeSurface_mem_above z (Or.inr ⟨⟨a, by omega⟩, Or.inl hz⟩)
    fin_cases i
    exacts [abs_add_sub_le h2, abs_add_sub_le h2, abs_add_sub_le h1, abs_add_sub_le h1]

/-- The covering transformation `q ^ ⌈n / 2⌉` from the lower section to the lifted surfaces. -/
noncomputable def sheet (n : ℕ) : C(LKCover (standardPunctures n), LKCover (standardPunctures n)) :=
  deckMap _ (Multiplicative.ofAdd ((((n + 1) / 2 : ℕ) : ℤ), 0))

/-- Covering transformations commute. -/
theorem sheet_deck (n : ℕ) (g : Multiplicative (ℤ × ℤ)) (x : LKCover (standardPunctures n)) :
    sheet n (deck _ g x) = deck _ g (sheet n x) := by
  show deck _ _ (deck _ g x) = deck _ g (deck _ _ x)
  rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← map_mul, ← map_mul, mul_comm]

/-- The lifted surfaces are the translates of the cells of the lower section. -/
theorem sheet_cellMap {a b : Fin (n - 1)} (z₁ : cellDom n a b) (z₂ : edgePairs a b)
    (h : (z₁ : ℝ × ℝ) = z₂) : sheet n (cellMap n a b z₁) = edgeSurface a b z₂ := by
  rw [edgeSurface_apply]
  exact congrArg (deck _ _) (lowerSec_congr (isLowerPair_of_mem_cellDom z₁.2)
    (isLowerPair_edgePairs z₂) (congrArg (fun z => (z.1 : ℂ)) h) (congrArg (fun z => (z.2 : ℂ)) h))

/-- The covering transformation maps the part above `badSet` into the part above `nearEnds`. -/
theorem mapsTo_sheet {δ : ℝ} (hδ : 0 < δ) (h : 2 * δ ≤ ε) :
    MapsTo (sheet n) (over _ (PairConfig.badSet (standardPunctures n) 2 δ))
      (over _ (nearEnds (standardPunctures n) ε)) :=
  fun _ hx => badSet_subset_nearEnds hδ h hx

/-- **The triangle is the translate of the triangle cell of the lower section.** -/
theorem relMap_sheet_triCell (a : Fin (n - 1)) (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) {δ η : ℝ}
    (hη : 0 < η) (hη' : 3 * η < 2 / ((n : ℝ) + 1)) (hηδ : η < δ) (hδ : 2 * δ ≤ ε) :
    relMap _ (sheet n) (sheet_deck n) (mapsTo_sheet (hη.trans hηδ) hδ) 2 (triCell n a δ hη hη') =
      edgeTriangle a hε := by
  have hη2 : η ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3) := ⟨hη, by linarith⟩
  refine (relMap_ofTriangle _ _ _ _ _ (segmentMapsTo_tri n a hη hη' hηδ).1
    (segmentMapsTo_tri n a hη hη' hηδ).2.1 (segmentMapsTo_tri n a hη hη' hηδ).2.2).trans
    (Eq.trans ?_ (ofTriangle_edgeSurface a hε hη2 (by linarith)))
  exact relativeHomology.ofTriangle_congr_of_convex ℤ (subset_univ _) _ _ convex_univ
    (fun z₁ z₂ h _ => sheet_cellMap z₁ z₂ h) rfl rfl rfl trivial trivial trivial

/-- **The rectangle is the translate of the square cell of the lower section.** -/
theorem relMap_sheet_sqCell {a b : Fin (n - 1)} (hab : a < b)
    (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) {δ η : ℝ}
    (hη : 0 < η) (hη' : 3 * η < 2 / ((n : ℝ) + 1)) (hηδ : η < δ) (hδ : 2 * δ ≤ ε) :
    relMap _ (sheet n) (sheet_deck n) (mapsTo_sheet (hη.trans hηδ) hδ) 2 (sqCell n hab δ hη hη') =
      edgeRectangle hab hε := by
  have hη2 : η ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3) := ⟨hη, by linarith⟩
  refine (relMap_ofSquare _ _ _ _ _ (segmentMapsTo_sq n a hab hη hη' hηδ).1
    (segmentMapsTo_sq n a hab hη hη' hηδ).2.1 (segmentMapsTo_sq n a hab hη hη' hηδ).2.2.1
    (segmentMapsTo_sq n a hab hη hη' hηδ).2.2.2).trans
    (Eq.trans ?_ (ofSquare_edgeSurface hab hε hη2 (by linarith)))
  exact relativeHomology.ofSquare_congr_of_convex ℤ (subset_univ _) _ _ (fun _ => mem_univ _)
    (fun _ => mem_univ _) convex_univ (fun z₁ z₂ h _ => sheet_cellMap z₁ z₂ h) rfl rfl rfl rfl
    trivial trivial trivial trivial

/-- The lifted surfaces lie above the pairs of real numbers by which they are parametrised. -/
theorem realParts_edgeSurface {a b : Fin (n - 1)} (z : edgePairs a b) :
    realParts _ (edgeSurface a b z) = z := by
  have h1 (d : ℂ) (x : ℝ) : (handle d 1 x).re = x := by simp [handle]
  have h := congrArg (fun c => (PairConfig.reMin _ c, PairConfig.reMax _ c)) (congrFun
    ((isCoveringMap_proj _).liftHomotopy_lifts (handles a b) (ContinuousMap.const _ (base _))
      (handles_zero a b)) (1, z))
  refine h.trans ?_
  show (min (handle baseWest 1 z.1.1).re (handle baseEast 1 z.1.2).re,
    max (handle baseWest 1 z.1.1).re (handle baseEast 1 z.1.2).re) = _
  rw [h1, h1]
  exact Prod.ext (min_eq_left z.2.2.le) (max_eq_right z.2.2.le)

/-- The part above `nearEnds` lies above the pairs near the ends. -/
theorem isNear_of_mem_above {w : LKCover (standardPunctures n)} (h : w ∈ above _ (nearEnds _ ε)) :
    IsNear n ε (realParts _ w) := by
  obtain ⟨x, y, hx, hy, hxy, hw, hd⟩ := h
  exact isNear_realParts hw hd

/-- **The class of the triangle has infinite order.** -/
theorem zsmul_edgeTriangle_eq_zero_iff (a : Fin (n - 1)) (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3))
    (k : ℤ) : k • edgeTriangle a hε = 0 ↔ k = 0 :=
  ⟨fun h => smul_ofTriangle_eq_zero_imp (a := a) (by omega) hε (convex_edgePairs a a)
    (edgeSurface a a) realParts_edgeSurface edgeSurface_mem_above (fun _ => isNear_of_mem_above)
    rfl rfl rfl h, fun h => by rw [h, zero_smul]⟩

/-- **The class of the rectangle has infinite order.** -/
theorem zsmul_edgeRectangle_eq_zero_iff {a b : Fin (n - 1)} (hab : a < b)
    (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) (k : ℤ) : k • edgeRectangle hab hε = 0 ↔ k = 0 :=
  ⟨fun h => smul_ofSquare_eq_zero_imp (a := a) (c := b) hab (by omega) hε (convex_edgePairs a b)
    (edgeSurface a b) realParts_edgeSurface edgeSurface_mem_above (fun _ => isNear_of_mem_above)
    rfl rfl rfl rfl h, fun h => by rw [h, zero_smul]⟩

/-! ### The classes over a field of fractions -/

open TensorProduct

/-- The set `nearEnds` lies in the neighbourhood `badSet` of the ends at a greater scale. -/
theorem nearEnds_subset_badSet {P : Finset (Metric.ball (0 : ℂ) 1)} {δ : ℝ} (h : ε < δ) :
    nearEnds P ε ⊆ PairConfig.badSet P 2 δ := by
  rintro _ ⟨x, y, hx, hy, hxy, rfl, hd⟩
  simp only [Subtype.dist_eq, Complex.dist_eq] at hd
  rcases hd with hd | ⟨p, hp, hd⟩
  · refine PairConfig.mk_mem_badSet_of_norm_sub_lt_of_norm_lt (hd.trans_lt h) ?_
    show ‖((x : ℂ) + y) / 2‖ < 2
    have h1 := norm_add_le (x : ℂ) y
    have h2 := mem_closedBall_zero_iff.1 x.2
    have h3 := mem_closedBall_zero_iff.1 y.2
    rw [norm_div, Complex.norm_ofNat]
    linarith
  · exact PairConfig.mk_mem_badSet_of_norm_sub_lt hp
      (hd.imp (fun hd => hd.trans_lt h) fun hd => hd.trans_lt h)

variable (F : Type*) [Field F] [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
  [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]

/-- The covering transformation of the sheet acts on the homology of the covering space by the group
element. -/
theorem sheet_smul (z : coverHomology (standardPunctures n) 2) :
    MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ))
        (Multiplicative.ofAdd ((((n + 1) / 2 : ℕ) : ℤ), 0)) • z =
      coverHomologyLinearMap _ ℤ 2 (sheet n) (sheet_deck n) z := by
  show (deckRep (standardPunctures n) ℤ 2).asAlgebraHom (MonoidAlgebra.of ℤ _ _) z = _
  rw [Representation.asAlgebraHom_of]
  rfl

/-- Relative classes that come from one vector over the field of fractions at all small scales, up
to the change of the sheet, come from exactly one vector. -/
theorem baseChange_eq_iff
    {c : ∀ ε : ℝ, ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3) →
      relHomology (standardPunctures n) (nearEnds _ ε) 2}
    {v₀ : F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology (standardPunctures n) 2}
    (hc : ∀ (ε : ℝ) (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)),
      ∃ (δ : ℝ) (hδ : 0 < δ) (hδε : 2 * δ ≤ ε)
        (e : relHomology (standardPunctures n) (PairConfig.badSet _ 2 δ) 2),
        (fromCover _ (PairConfig.badSet _ 2 δ) 2).baseChange F v₀ = 1 ⊗ₜ e ∧
          relMap _ (sheet n) (sheet_deck n) (mapsTo_sheet hδ hδε) 2 e = c ε hε)
    (v : F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology (standardPunctures n) 2) :
    (∀ (ε : ℝ) (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)),
        (fromCover _ (nearEnds _ ε) 2).baseChange F v = 1 ⊗ₜ c ε hε) ↔
      v = MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ))
        (Multiplicative.ofAdd ((((n + 1) / 2 : ℕ) : ℤ), 0)) • v₀ := by
  let L : coverHomology (standardPunctures n) 2 →ₗ[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))]
      coverHomology (standardPunctures n) 2 :=
    coverHomologyLinearMap _ ℤ 2 (sheet n) (sheet_deck n)
  have hs (w : F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))]
      coverHomology (standardPunctures n) 2) :
      L.baseChange F w = MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ))
        (Multiplicative.ofAdd ((((n + 1) / 2 : ℕ) : ℤ), 0)) • w := by
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, smul_zero]
    | tmul a z =>
      rw [LinearMap.baseChange_tmul, ← TensorProduct.tmul_smul, sheet_smul]
      rfl
    | add x y hx hy => rw [map_add, smul_add, hx, hy]
  rw [← hs]
  have hL (ε : ℝ) (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) :
      (fromCover _ (nearEnds _ ε) 2).baseChange F (L.baseChange F v₀) = 1 ⊗ₜ c ε hε := by
    obtain ⟨δ, hδ, hδε, e, h1, h2⟩ := hc ε hε
    refine (baseChange_relMap_fromCover (sheet n) (sheet_deck n) (mapsTo_sheet hδ hδε) L
      (fun _ => rfl) v₀).symm.trans ?_
    rw [h1, LinearMap.baseChange_tmul, h2]
  refine ⟨fun hv => ?_, fun hv => hv ▸ hL⟩
  have hn : 0 < 2 / ((n : ℝ) + 1) / 3 := by positivity
  have hm := lt_min (cellScale_pos F n) hn
  have hε : min (cellScale F n) (2 / ((n : ℝ) + 1) / 3) / 2 ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3) :=
    ⟨half_pos hm, (half_lt_self hm).trans_le (min_le_right _ _)⟩
  have hB := nearEnds_subset_badSet (P := standardPunctures n)
    ((half_lt_self hm).trans_le (min_le_left _ _))
  have h (w : F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))]
      coverHomology (standardPunctures n) 2) :=
    baseChange_relMap_fromCover (F := F) (k := 2) (ContinuousMap.id _) (fun _ _ => rfl)
      (fun _ hx => over_mono _ hB hx) LinearMap.id
      (fun z => (LinearMap.congr_fun (coverHomologyMap_id (standardPunctures n) ℤ 2) z).symm) w
  refine (bijective_baseChange_fromCover_of_le_cellScale F (cellScale_pos F n) le_rfl).1 ?_
  have h1 := h v
  have h2 := h (L.baseChange F v₀)
  rw [hv _ hε, LinearMap.baseChange_id, LinearMap.id_apply] at h1
  rw [hL _ hε, LinearMap.baseChange_id, LinearMap.id_apply] at h2
  exact h1.symm.trans h2

/-- The scales of the cells of the lower section below a given scale `ε`. -/
theorem exists_scale (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)) :
    ∃ δ η : ℝ, 0 < δ ∧ δ ≤ cellScale F n ∧ 0 < η ∧ 3 * η < 2 / ((n : ℝ) + 1) ∧ η < δ ∧
      2 * δ ≤ ε := by
  have h := lt_min (cellScale_pos F n) (half_pos hε.1)
  have h1 := min_le_right (cellScale F n) (ε / 2)
  have h2 := hε.2
  exact ⟨_, _, h, min_le_left _ _, half_pos h, by linarith, half_lt_self h, by linarith⟩

/-- **The class of the triangle over the field of fractions** is the translate of the class of the
triangle cell of the lower section. -/
theorem baseChange_edgeTriangle_iff (a : Fin (n - 1))
    (v : F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology (standardPunctures n) 2) :
    (∀ (ε : ℝ) (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)),
        (fromCover _ (nearEnds _ ε) 2).baseChange F v = 1 ⊗ₜ edgeTriangle a hε) ↔
      v = MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ))
        (Multiplicative.ofAdd ((((n + 1) / 2 : ℕ) : ℤ), 0)) • triVec F n a := by
  refine baseChange_eq_iff F (c := fun ε hε => edgeTriangle a hε) (fun ε hε => ?_) v
  obtain ⟨δ, η, hδ, hle, hη, hη', hηδ, hδε⟩ := exists_scale F hε
  refine ⟨δ, hδ, hδε, triCell n a δ hη hη', ?_, relMap_sheet_triCell a hε hη hη' hηδ hδε⟩
  rw [← fracClass_triCell F a hle hη hη' hηδ]
  exact baseChange_fromCover_fracClass (bijective_baseChange_fromCover_of_le_cellScale F hδ hle) _

/-- **The class of the rectangle over the field of fractions** is the translate of the class of the
square cell of the lower section. -/
theorem baseChange_edgeRectangle_iff {a b : Fin (n - 1)} (hab : a < b)
    (v : F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] coverHomology (standardPunctures n) 2) :
    (∀ (ε : ℝ) (hε : ε ∈ Ioo 0 (2 / ((n : ℝ) + 1) / 3)),
        (fromCover _ (nearEnds _ ε) 2).baseChange F v = 1 ⊗ₜ edgeRectangle hab hε) ↔
      v = MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ))
        (Multiplicative.ofAdd ((((n + 1) / 2 : ℕ) : ℤ), 0)) • sqVec F n hab := by
  refine baseChange_eq_iff F (c := fun ε hε => edgeRectangle hab hε) (fun ε hε => ?_) v
  obtain ⟨δ, η, hδ, hle, hη, hη', hηδ, hδε⟩ := exists_scale F hε
  refine ⟨δ, hδ, hδε, sqCell n hab δ hη hη', ?_, relMap_sheet_sqCell hab hε hη hη' hηδ hδε⟩
  rw [← fracClass_sqCell F hab hle hη hη' hηδ]
  exact baseChange_fromCover_fracClass (bijective_baseChange_fromCover_of_le_cellScale F hδ hle) _

end Published3.LawrenceKrammer
