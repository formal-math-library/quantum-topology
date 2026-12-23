/-
The bands over the axes in the compression body without the tube.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingConnected
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingBoundary

/-!
# The bands over the axes

In square coordinates about the centre between the axes the tube is where both coordinates exceed
`halfWidth`.  Over each axis the band of width `σ / 2` runs from the tube back to the tube; it is
off the slabs, meets the surface at its top and the boundary at its bottom.

## Main definitions

* `FloerTheory.BorderedUniqueness.SplittingSetup.halfWidth`: half the length of the bands at each
  height.
* `FloerTheory.BorderedUniqueness.SplittingSetup.bandMap`: the bands.

## Main results

* `FloerTheory.BorderedUniqueness.SplittingSetup.bandMap_mem`: where they lie.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function Topology BorderedFloer BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- A coordinate about the crossing read about the centre, and back. -/
def foldCoord (u : ℝ) : ℝ := if u ≤ 0 then u + 1 / 2 else u - 1 / 2

theorem abs_foldCoord {u : ℝ} (hu : |u| ≤ 1 / 2) : |foldCoord u| = 1 / 2 - |u| := by
  rw [abs_le] at hu
  unfold foldCoord
  split_ifs with h
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos h]; ring
  · rw [abs_of_nonpos (by linarith), abs_of_pos (not_le.1 h)]; ring

theorem exists_foldCoord_add (u : ℝ) : ∃ i : ℤ, foldCoord u + 1 / 2 = u + i := by
  unfold foldCoord
  split_ifs
  · exact ⟨1, by push_cast; ring⟩
  · exact ⟨0, by push_cast; ring⟩

theorem exists_add_foldCoord (u : ℝ) : ∃ i : ℤ, u + 1 / 2 = foldCoord u + i := by
  unfold foldCoord
  split_ifs
  · exact ⟨0, by push_cast; ring⟩
  · exact ⟨1, by push_cast; ring⟩

/-- The point with the coordinate `u` across the axis `s` and `t` along it. -/
def bandPoint (s : Fin 2) (u t : ℝ) : ℝ × ℝ := if s = 0 then (u, t) else (t, u)

theorem bandPoint_zero (s : Fin 2) (t : ℝ) : bandPoint s 0 t = axisPoint s t := by
  fin_cases s <;> rfl

namespace SplittingSetup

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {φ : ℝ × ℝ → M} {g : ℕ} {C U : Set M} {a : Fin g → Circle → M}
  {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} (d : SplittingSetup φ C U a b l)

/-- Half the length of a band at the height `r`. -/
def halfWidth (r : ℝ) : ℝ := (1 - tubeRadius d.σ r) / 2

theorem halfWidth_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    d.halfWidth r ∈ Icc (1 / 4 : ℝ) ((1 - d.σ) / 2) := by
  have := tubeRadius_mem (by linarith [d.σ_lt] : d.σ ≤ 1 / 2) hr
  constructor <;> simp only [halfWidth] <;> linarith [this.1, this.2]

theorem continuous_halfWidth : Continuous d.halfWidth :=
  (continuous_const.sub (continuous_tubeRadius d.σ)).div_const 2

/-- The product about the centre, folded about the crossing. -/
theorem prod_centre_eq {y : ℝ × ℝ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    d.prod (y + squareCentre, r) = d.prod ((foldCoord y.1, foldCoord y.2), r) := by
  obtain ⟨i, hi⟩ := exists_add_foldCoord y.1
  obtain ⟨j, hj⟩ := exists_add_foldCoord y.2
  exact (d.prod_eq_iff hr hr).2 ⟨rfl, i, j, Prod.ext hi hj⟩

theorem norm_fold {y : ℝ × ℝ} (hy : ‖y‖ ≤ 1 / 2) :
    ‖(foldCoord y.1, foldCoord y.2)‖ = 1 / 2 - min |y.1| |y.2| := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hy
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_foldCoord hy.1, abs_foldCoord hy.2,
    max_sub_sub_left]

/-- In coordinates about the centre the open tube is where both exceed the half width. -/
theorem prod_centre_mem_openTube_iff {y : ℝ × ℝ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hy : ‖y‖ ≤ 1 / 2) :
    d.prod (y + squareCentre, r) ∈ d.openTube ↔ d.halfWidth r < min |y.1| |y.2| := by
  have hn := norm_squareMap (squareMap.symm (foldCoord y.1, foldCoord y.2))
  rw [squareMap.apply_symm_apply, norm_fold hy] at hn
  have hle : ‖squareMap.symm (foldCoord y.1, foldCoord y.2)‖ ≤ 1 := by
    have : 0 ≤ min |y.1| |y.2| := le_min (abs_nonneg _) (abs_nonneg _)
    linarith
  have h := d.mem_openTube_iff hr hle
  rw [point, squareMap.apply_symm_apply, ← d.prod_centre_eq hr] at h
  rw [h, halfWidth]
  constructor <;> intro <;> linarith

/-- In coordinates about the centre the tube is where both reach the half width. -/
theorem prod_centre_mem_tube_iff {y : ℝ × ℝ} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hy : ‖y‖ ≤ 1 / 2) :
    d.prod (y + squareCentre, r) ∈ d.tube ↔ d.halfWidth r ≤ min |y.1| |y.2| := by
  have hn := norm_squareMap (squareMap.symm (foldCoord y.1, foldCoord y.2))
  rw [squareMap.apply_symm_apply, norm_fold hy] at hn
  have hle : ‖squareMap.symm (foldCoord y.1, foldCoord y.2)‖ ≤ 1 := by
    have : 0 ≤ min |y.1| |y.2| := le_min (abs_nonneg _) (abs_nonneg _)
    linarith
  have h := d.mem_tube_iff hr hle
  rw [point, squareMap.apply_symm_apply, ← d.prod_centre_eq hr] at h
  rw [h, halfWidth]
  constructor <;> intro <;> linarith

/-- The point of the band over the axis `s` at the position `w` across, `h` along and the height
`r`. -/
def bandMap (s : Fin 2) (h r w : ℝ) : M :=
  d.prod (bandPoint s (d.σ / 4 * w) (1 / 2 + h * d.halfWidth r), r)

/-- A point of a band in coordinates about the centre. -/
theorem exists_bandMap_centre (s : Fin 2) {h r w : ℝ} (hh : |h| ≤ 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hw : |w| ≤ 1) : ∃ y : ℝ × ℝ, ‖y‖ ≤ 1 / 2 ∧ d.bandMap s h r w = d.prod (y + squareCentre, r) ∧
      min |y.1| |y.2| = |h| * d.halfWidth r := by
  obtain ⟨i, hi⟩ := exists_foldCoord_add (d.σ / 4 * w)
  have hσ := d.σ_pos
  have hu : |d.σ / 4 * w| ≤ d.σ / 4 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < d.σ / 4)]
    exact mul_le_of_le_one_right (by positivity) hw
  have hm := d.halfWidth_mem hr
  have hf := abs_foldCoord (hu.trans (by linarith [d.σ_lt]))
  have hv : |h * d.halfWidth r| = |h| * d.halfWidth r := by
    rw [abs_mul, abs_of_pos (by linarith [hm.1] : 0 < d.halfWidth r)]
  have hv' : |h| * d.halfWidth r ≤ d.halfWidth r :=
    mul_le_of_le_one_left (by linarith [hm.1]) hh
  have hmin : |h * d.halfWidth r| ≤ |foldCoord (d.σ / 4 * w)| := by
    rw [hv, hf]
    linarith [hm.2]
  have hb : |foldCoord (d.σ / 4 * w)| ≤ 1 / 2 := by rw [hf]; linarith [abs_nonneg (d.σ / 4 * w)]
  refine ⟨bandPoint s (foldCoord (d.σ / 4 * w)) (h * d.halfWidth r), ?_, ?_, ?_⟩
  · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
    unfold bandPoint
    split_ifs <;> constructor <;> simp only [hv] <;> linarith [hm.2]
  · refine (d.prod_eq_iff hr hr).2 ⟨rfl, if s = 0 then -i else 0, if s = 0 then 0 else -i, ?_⟩
    fin_cases s <;> ext <;> simp [bandPoint, squareCentre] <;> linarith
  · unfold bandPoint
    rw [hv] at hmin
    split_ifs <;> simp only [hv]
    exacts [min_eq_right hmin, min_eq_left hmin]

theorem band_coords_mem {h r w : ℝ} (hh : |h| ≤ 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hw : |w| ≤ 1) :
    |d.σ / 4 * w| ≤ d.σ / 4 ∧ 1 / 2 + h * d.halfWidth r ∈ Icc (d.σ / 2) (1 - d.σ / 2) := by
  have hσ := d.σ_pos
  have hm := d.halfWidth_mem hr
  have h1 : |h * d.halfWidth r| ≤ (1 - d.σ) / 2 := by
    rw [abs_mul, abs_of_pos (by linarith [hm.1] : 0 < d.halfWidth r)]
    exact (mul_le_of_le_one_left (by linarith [hm.1]) hh).trans hm.2
  rw [abs_le] at h1
  refine ⟨?_, by constructor <;> linarith⟩
  rw [abs_mul, abs_of_pos (by positivity : 0 < d.σ / 4)]
  exact mul_le_of_le_one_right (by positivity) hw

/-- The bands miss the slabs. -/
theorem bandMap_notMem_slab (s : Fin 2) {h r w : ℝ} (hh : |h| ≤ 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hw : |w| ≤ 1) (i : Fin g) : d.bandMap s h r w ∉ range (d.slab i) := by
  rintro ⟨v, hv⟩
  obtain ⟨-, rfl⟩ := d.slab_eq_prod hr hv
  obtain ⟨hu, ht⟩ := d.band_coords_mem hh hr hw
  set u := d.σ / 4 * w
  set t := 1 / 2 + h * d.halfWidth 1
  obtain ⟨t', ht', n, hn⟩ : ∃ t' : ℝ, |t'| ≤ 1 / 2 ∧ ∃ n : ℤ, t = t' + n := by
    rcases le_total t (1 / 2) with ht' | ht'
    · exact ⟨t, abs_le.2 ⟨by linarith [ht.1, d.σ_pos], ht'⟩, 0, by simp⟩
    · exact ⟨t - 1, abs_le.2 ⟨by linarith, by linarith [ht.2, d.σ_pos]⟩, 1, by push_cast; ring⟩
  have hb : ‖bandPoint s u t'‖ ≤ 1 / 2 := by
    fin_cases s <;> simp [bandPoint, Prod.norm_def, Real.norm_eq_abs] <;>
      constructor <;> linarith [d.σ_lt]
  have he : d.prod (bandPoint s u t, 1) = d.prod (bandPoint s u t', 1) := by
    refine (d.prod_eq_iff hr hr).2 ⟨rfl, if s = 0 then 0 else n, if s = 0 then n else 0, ?_⟩
    fin_cases s <;> ext <;> simp [bandPoint, hn]
  have := d.face_off i v _ hb (hv.trans he)
  fin_cases s <;> simp [bandPoint] at this <;> linarith [this.1, this.2, d.σ_le, d.σ_pos]

/-- **Where the bands lie.** -/
theorem bandMap_mem (s : Fin 2) {h r w : ℝ} (hh : |h| ≤ 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hw : |w| ≤ 1) :
    d.bandMap s h r w ∈ d.lowerPiece ∧
      (d.bandMap s h r w ∈ d.upperPiece ↔ r = 1 ∨ |h| = 1) ∧
      (d.bandMap s h r w ∈ range φ ↔ r = 0) := by
  obtain ⟨y, hy, he, hmin⟩ := d.exists_bandMap_centre s hh hr hw
  have hm := d.halfWidth_mem hr
  refine ⟨⟨d.prod_mem hr, ?_⟩, ?_, ?_⟩
  · show d.bandMap s h r w ∉ d.openTube
    rw [he, d.prod_centre_mem_openTube_iff hr hy, hmin, not_lt]
    exact mul_le_of_le_one_left (by linarith [hm.1]) hh
  · have htube : d.bandMap s h r w ∈ d.tube ↔ |h| = 1 := by
      rw [he, d.prod_centre_mem_tube_iff hr hy, hmin, le_mul_iff_one_le_left (by linarith [hm.1])]
      exact ⟨fun h' => le_antisymm hh h', fun h' => h'.ge⟩
    show d.bandMap s h r w ∈ U ∪ d.tube ↔ _
    rw [mem_union, htube]
    refine or_congr ⟨fun h' => hr.2.antisymm (not_lt.1 fun hlt => d.prod_notMem ⟨hr.1, hlt⟩ h'),
      fun h' => ?_⟩ Iff.rfl
    rcases (d.isCompressionBody.top_iff _ r hr).2 h' with h'' | ⟨i, v, -, hv⟩
    · exact h''
    · exact absurd ⟨v, hv⟩ (d.bandMap_notMem_slab s hh hr hw i)
  · refine ⟨?_, fun h' => ⟨_, (h' ▸ d.prod_zero _).symm⟩⟩
    rintro ⟨x, hx⟩
    rw [← d.prod_zero] at hx
    exact ((d.prod_eq_iff ⟨le_rfl, zero_le_one⟩ hr).1 hx).1.symm

/-- The bands are embedded and disjoint. -/
theorem bandMap_eq {s s' : Fin 2} {h r w h' r' w' : ℝ} (hh : |h| ≤ 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hw : |w| ≤ 1) (hh' : |h'| ≤ 1) (hr' : r' ∈ Icc (0 : ℝ) 1) (hw' : |w'| ≤ 1)
    (he : d.bandMap s h r w = d.bandMap s' h' r' w') : s = s' ∧ h = h' ∧ r = r' ∧ w = w' := by
  obtain ⟨rfl, i, j, hij⟩ := (d.prod_eq_iff hr hr').1 he
  obtain ⟨hu, ht⟩ := d.band_coords_mem hh hr hw
  obtain ⟨hu', ht'⟩ := d.band_coords_mem hh' hr' hw'
  have hm := d.halfWidth_mem hr
  set u := d.σ / 4 * w with hudef
  set u' := d.σ / 4 * w'
  set t := 1 / 2 + h * d.halfWidth r
  set t' := 1 / 2 + h' * d.halfWidth r
  rw [abs_le] at hu hu'
  have key : ∀ (n : ℤ) (x y : ℝ), x = y + n → -1 < x - y → x - y < 1 → x = y :=
      fun n x y e h1 h2 => by
    have e1 : (-1 : ℝ) < n := by linarith
    have e2 : (n : ℝ) < 1 := by linarith
    have e1' : -1 < n := by exact_mod_cast e1
    have e2' : n < 1 := by exact_mod_cast e2
    obtain rfl : n = 0 := by omega
    simpa using e
  have hσ := d.σ_pos
  have hσ' := d.σ_lt
  have hss : s = s' := by
    by_contra hne
    have hcross : ∀ (n : ℤ) (x y : ℝ), x = y + n → d.σ / 4 ≤ |x - y| → |x - y| < 1 → False :=
      fun n x y e h1 h2 => by
        have := key n x y e (by linarith [(abs_lt.1 h2).1]) (by linarith [(abs_lt.1 h2).2])
        rw [this, sub_self, abs_zero] at h1
        linarith
    fin_cases s <;> fin_cases s' <;> simp [bandPoint, Prod.ext_iff] at hij hne
    · refine hcross j t u' hij.2 (le_trans ?_ (le_abs_self _)) (abs_lt.2 ⟨?_, ?_⟩) <;>
        linarith [ht.1, ht.2]
    · refine hcross i t u' hij.1 (le_trans ?_ (le_abs_self _)) (abs_lt.2 ⟨?_, ?_⟩) <;>
        linarith [ht.1, ht.2]
  subst hss
  have huu : u = u' ∧ t = t' := by
    fin_cases s <;> simp [bandPoint, Prod.ext_iff] at hij
    · exact ⟨key i u u' hij.1 (by linarith) (by linarith),
        key j t t' hij.2 (by linarith [ht.1, ht'.2]) (by linarith [ht.2, ht'.1])⟩
    · exact ⟨key j u u' hij.2 (by linarith) (by linarith),
        key i t t' hij.1 (by linarith [ht.1, ht'.2]) (by linarith [ht.2, ht'.1])⟩
  refine ⟨rfl, mul_right_cancel₀ (show d.halfWidth r ≠ 0 by linarith [hm.1]) ?_, rfl,
    mul_left_cancel₀ (show d.σ / 4 ≠ 0 by positivity) huu.1⟩
  linarith [huu.2]

end SplittingSetup

end FloerTheory.BorderedUniqueness

end
