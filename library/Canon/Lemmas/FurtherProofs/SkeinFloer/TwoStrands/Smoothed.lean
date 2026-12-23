/-
The core points of the smoothings of two strands which turn around each other.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.TwoStrands.Curves
import Canon.Lemmas.FurtherProofs.SkeinFloer.TwoStrands.PairSet

/-!
# Smoothing the crossings of two strands

Let two strands run through the slab of a thickened torus and cross each other at the height `z₀`
as in the chart `crossChart x₀ z₀`.  The `0`-smoothing of the crossing gives two strands again, and
the `∞`-smoothing has no points at the height `z₀`.  For the two strands which turn once around
the first direction of the torus, the `0`-smoothing of both crossings gives two strands which do
not turn.

## Main results

* `FurtherProofs.SkeinFloer.smoothed_pairSet`: the `0`-smoothing of one crossing.
* `FurtherProofs.SkeinFloer.notMem_smoothed_pairSet`: the `∞`-smoothing of one crossing.
* `FurtherProofs.SkeinFloer.smoothed_smoothed_pairSet`: the `0`-smoothing of both crossings of the
  turning strands.
* `FurtherProofs.SkeinFloer.notMem_smoothed_infty`,
  `FurtherProofs.SkeinFloer.notMem_smoothed_zero_infty`: the other smoothings of the turning
  strands miss a torus.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

open Skein.KauffmanSphere (zeroArcs inftyArcs)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {π : EuclideanSpace ℝ (Fin 3) → M} {S : Set M} {f g f' g' : ℝ → ℝ × ℝ} {x₀ z₀ : ℝ}

/-- The points of the standard ball lie in the cube of the chart. -/
theorem abs_le_four_of_mem_standardBall {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standardBall)
    (k : Fin 3) : |q k| ≤ 4 :=
  (hq k).trans (by norm_num)

/-- A point of the slab with given coordinates in the chart lies in the ball of the chart. -/
theorem mem_image_standardBall (hπ : IsLatticeCover I π gridLattice) {x : ℝ × ℝ} {z a b c : ℝ}
    (ha : |a| ≤ 3) (hb : |b| ≤ 3) (hc : |c| ≤ 3)
    (hx : IntegerApart x (x₀ + (a - b) / 64, 1 / 4 - c / 64)) (hz : z = z₀ + (a + b) / 64) :
    π (aloft x z) ∈ (fun q => π (crossChart x₀ z₀ q)) '' standardBall := by
  have hq : !₂[a, b, c] ∈ standardBall := by
    intro k
    fin_cases k
    · exact ha
    · exact hb
    · exact hc
  refine ⟨!₂[a, b, c], hq, ?_⟩
  simp only
  rw [crossChart_of_abs_le _ _ (abs_le_four_of_mem_standardBall hq), apply_aloft_eq_iff hπ]
  exact ⟨hx.symm, hz.symm⟩

/-- At heights near the crossing the points of the two strands lie in the ball of the chart. -/
theorem mem_image_standardBall_of_mem_pairSet (hπ : IsLatticeCover I π gridLattice)
    (hf : ∀ z, |z - z₀| ≤ 1 / 8 →
      IntegerApart (f z) (x₀ + (z - z₀), 1 / 4 - hill (64 * (z - z₀)) / 64))
    (hg : ∀ z, |z - z₀| ≤ 1 / 8 →
      IntegerApart (g z) (x₀ - (z - z₀), 1 / 4 + hill (64 * (z - z₀)) / 64))
    {x : ℝ × ℝ} {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) (hzz : |z - z₀| ≤ 1 / 32)
    (hx : π (aloft x z) ∈ pairSet π S f g) :
    π (aloft x z) ∈ (fun q => π (crossChart x₀ z₀ q)) '' standardBall := by
  have hu : |64 * (z - z₀)| ≤ 3 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
    linarith
  have hh : |hill (64 * (z - z₀))| ≤ 3 := by
    rw [abs_of_nonneg (hill_nonneg _)]
    linarith [hill_le_one (64 * (z - z₀))]
  have h0 : |(0 : ℝ)| ≤ 3 := by norm_num
  rcases (mem_pairSet_aloft hπ hz).1 hx with h | h
  · refine mem_image_standardBall hπ hu h0 hh ?_ (by ring)
    have h1 := h.trans (hf z (by linarith))
    rwa [show x₀ + (64 * (z - z₀) - 0) / 64 = x₀ + (z - z₀) by ring]
  · refine mem_image_standardBall hπ h0 hu (c := -hill (64 * (z - z₀))) (by rwa [abs_neg]) ?_
      (by ring)
    have h1 := h.trans (hg z (by linarith))
    rwa [show x₀ + (0 - 64 * (z - z₀)) / 64 = x₀ - (z - z₀) by ring,
      show 1 / 4 - -hill (64 * (z - z₀)) / 64 = 1 / 4 + hill (64 * (z - z₀)) / 64 by ring]

/-- **The `0`-smoothing of a crossing of two strands.**  Let two strands cross at the height `z₀`
as in the chart.  Two strands which near this height are the graphs
`x = x₀ ± smoothAbs (64 (z - z₀)) / 64`, and which at the other heights are the old ones in some
order, have the core points of the `0`-smoothing. -/
theorem smoothed_pairSet (hπ : IsLatticeCover I π gridLattice) (S : Set M) (hz₀ : |z₀| ≤ 3 / 4)
    (hf : ∀ z, |z - z₀| ≤ 1 / 8 →
      IntegerApart (f z) (x₀ + (z - z₀), 1 / 4 - hill (64 * (z - z₀)) / 64))
    (hg : ∀ z, |z - z₀| ≤ 1 / 8 →
      IntegerApart (g z) (x₀ - (z - z₀), 1 / 4 + hill (64 * (z - z₀)) / 64))
    (hf' : ∀ z, |z - z₀| ≤ 1 / 8 →
      IntegerApart (f' z) (x₀ - smoothAbs (64 * (z - z₀)) / 64, 1 / 4))
    (hg' : ∀ z, |z - z₀| ≤ 1 / 8 →
      IntegerApart (g' z) (x₀ + smoothAbs (64 * (z - z₀)) / 64, 1 / 4))
    (hoff : ∀ z, 1 / 32 ≤ |z - z₀| → (IntegerApart (f' z) (f z) ∧ IntegerApart (g' z) (g z)) ∨
      (IntegerApart (f' z) (g z) ∧ IntegerApart (g' z) (f z))) :
    smoothed (fun q => π (crossChart x₀ z₀ q)) zeroArcs (pairSet π S f g) = pairSet π S f' g' := by
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz₀
  ext y
  by_cases hy : y ∈ (fun q => π (crossChart x₀ z₀ q)) '' standardBall
  · obtain ⟨q, hq, rfl⟩ := hy
    have hq4 := abs_le_four_of_mem_standardBall hq
    obtain ⟨a1, a2⟩ := abs_le.1 (hq 0)
    obtain ⟨b1, b2⟩ := abs_le.1 (hq 1)
    obtain ⟨c1, c2⟩ := abs_le.1 (hq 2)
    have h1 : π (crossChart x₀ z₀ q) ∈ smoothed (fun q => π (crossChart x₀ z₀ q)) zeroArcs
        (pairSet π S f g) ↔ q ∈ zeroArcs := by
      constructor
      · rintro (⟨-, h⟩ | ⟨q', ⟨hq', -⟩, h⟩)
        · exact absurd ⟨q, hq, rfl⟩ h
        · rwa [← injective_comp_crossChart hπ x₀ z₀ h]
      · exact fun h => Or.inr ⟨q, ⟨h, hq⟩, rfl⟩
    simp only
    rw [h1, crossChart_of_abs_le _ _ hq4]
    have hu : 64 * (z₀ + (q 0 + q 1) / 64 - z₀) = q 0 + q 1 := by ring
    have hzz : |z₀ + (q 0 + q 1) / 64 - z₀| ≤ 1 / 8 := abs_le.2 ⟨by linarith, by linarith⟩
    have hs1 := one_le_smoothAbs (q 0 + q 1)
    have hs2 : smoothAbs (q 0 + q 1) ≤ 7 := (smoothAbs_le _).trans (by
      have : |q 0 + q 1| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith)
    have h2 := hf' _ hzz
    have h3 := hg' _ hzz
    rw [hu] at h2 h3
    rw [mem_pairSet_aloft hπ ⟨by linarith, by linarith⟩]
    change q 2 = 0 ∧ |q 1 - q 0| = smoothAbs (q 0 + q 1) ↔ _
    rw [abs_eq (by linarith)]
    constructor
    · rintro ⟨h4, h5 | h5⟩
      · refine Or.inl ?_
        rw [h4, show (q 0 - q 1) / 64 = -(smoothAbs (q 0 + q 1) / 64) by rw [← h5]; ring,
          ← sub_eq_add_neg, zero_div, sub_zero]
        exact h2.symm
      · refine Or.inr ?_
        rw [h4, show (q 0 - q 1) / 64 = smoothAbs (q 0 + q 1) / 64 by linarith, zero_div, sub_zero]
        exact h3.symm
    · have key : ∀ s : ℝ, |s| ≤ 7 → IntegerApart (x₀ + (q 0 - q 1) / 64, 1 / 4 - q 2 / 64)
          (x₀ + s / 64, 1 / 4) → q 2 = 0 ∧ q 0 - q 1 = s := by
        intro s hs h
        obtain ⟨s1, s2⟩ := abs_le.1 hs
        have h5 := h.eq (by rw [abs_lt]; constructor <;> simp only <;> linarith)
          (by rw [abs_lt]; constructor <;> simp only <;> linarith)
        rw [Prod.ext_iff] at h5
        simp only at h5
        exact ⟨by linarith [h5.2], by linarith [h5.1]⟩
      rintro (h4 | h4)
      · have h5 := h4.trans h2
        rw [show x₀ - smoothAbs (q 0 + q 1) / 64 = x₀ + -smoothAbs (q 0 + q 1) / 64 by ring] at h5
        obtain ⟨h6, h7⟩ := key _ (by rw [abs_neg, abs_of_pos (by linarith)]; exact hs2) h5
        exact ⟨h6, Or.inl (by linarith)⟩
      · obtain ⟨h6, h7⟩ := key _ (by rw [abs_of_pos (by linarith)]; exact hs2) (h4.trans h3)
        exact ⟨h6, Or.inr (by linarith)⟩
  · have h1 : y ∈ smoothed (fun q => π (crossChart x₀ z₀ q)) zeroArcs (pairSet π S f g) ↔
        y ∈ pairSet π S f g := by
      constructor
      · rintro (⟨h, -⟩ | ⟨q, ⟨-, hq⟩, h⟩)
        · exact h
        · exact absurd ⟨q, hq, h⟩ hy
      · exact fun h => Or.inl ⟨h, hy⟩
    rw [h1]
    by_cases hys : ∀ x, ∀ z ∈ Icc (-1 : ℝ) 1, π (aloft x z) ≠ y
    · rw [mem_pairSet_of_forall_ne hys, mem_pairSet_of_forall_ne hys]
    · push Not at hys
      obtain ⟨x, z, hz, rfl⟩ := hys
      rcases le_total (1 / 32) |z - z₀| with hzz | hzz
      · rw [mem_pairSet_aloft hπ hz, mem_pairSet_aloft hπ hz]
        rcases hoff z hzz with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact or_congr ⟨fun h => h.trans h2.symm, fun h => h.trans h2⟩
            ⟨fun h => h.trans h3.symm, fun h => h.trans h3⟩
        · rw [or_comm]
          exact or_congr ⟨fun h => h.trans h2.symm, fun h => h.trans h2⟩
            ⟨fun h => h.trans h3.symm, fun h => h.trans h3⟩
      · refine iff_of_false
          (fun h => hy (mem_image_standardBall_of_mem_pairSet hπ hf hg hz hzz h)) fun h => hy ?_
        set u : ℝ := 64 * (z - z₀) with hu
        have hu2 : |u| ≤ 2 := by
          rw [hu, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
          linarith
        have hs1 := one_le_smoothAbs u
        have hs2 := smoothAbs_le u
        obtain ⟨u1, u2⟩ := abs_le.1 hu2
        have ha : |(u - smoothAbs u) / 2| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
        have hb : |(u + smoothAbs u) / 2| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
        have h0 : |(0 : ℝ)| ≤ 3 := by norm_num
        rcases (mem_pairSet_aloft hπ hz).1 h with h2 | h2
        · refine mem_image_standardBall hπ ha hb h0 ?_ (by rw [hu]; ring)
          have h3 := h2.trans (hf' z (by linarith))
          rwa [show x₀ + ((u - smoothAbs u) / 2 - (u + smoothAbs u) / 2) / 64 =
            x₀ - smoothAbs u / 64 by ring, zero_div, sub_zero]
        · refine mem_image_standardBall hπ hb ha h0 ?_ (by rw [hu]; ring)
          have h3 := h2.trans (hg' z (by linarith))
          rwa [show x₀ + ((u + smoothAbs u) / 2 - (u - smoothAbs u) / 2) / 64 =
            x₀ + smoothAbs u / 64 by ring, zero_div, sub_zero]

/-- **The `∞`-smoothing of a crossing of two strands** has no points at the height of the
crossing. -/
theorem notMem_smoothed_pairSet (hπ : IsLatticeCover I π gridLattice) (S : Set M)
    (hz₀ : |z₀| ≤ 3 / 4)
    (hf : ∀ z, |z - z₀| ≤ 1 / 8 →
      IntegerApart (f z) (x₀ + (z - z₀), 1 / 4 - hill (64 * (z - z₀)) / 64))
    (hg : ∀ z, |z - z₀| ≤ 1 / 8 →
      IntegerApart (g z) (x₀ - (z - z₀), 1 / 4 + hill (64 * (z - z₀)) / 64))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 = z₀) :
    π p ∉ smoothed (fun q => π (crossChart x₀ z₀ q)) inftyArcs (pairSet π S f g) := by
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz₀
  have hpa : p = aloft (p 0, p 1) z₀ := by
    ext k
    fin_cases k
    · rfl
    · rfl
    · exact hp
  rintro (⟨h1, h2⟩ | ⟨q, ⟨hq, hqb⟩, h⟩)
  · rw [hpa] at h1 h2
    exact h2 (mem_image_standardBall_of_mem_pairSet hπ hf hg ⟨by linarith, by linarith⟩
      (by norm_num) h1)
  · simp only at h
    rw [hpa, crossChart_of_abs_le _ _ (abs_le_four_of_mem_standardBall hqb),
      apply_aloft_eq_iff hπ] at h
    have h1 : q 0 + q 1 = 0 := by linarith [h.2]
    have h2 : |q 0 + q 1| = smoothAbs (q 1 - q 0) := hq.2
    rw [h1, abs_zero] at h2
    linarith [one_le_smoothAbs (q 1 - q 0)]

/-- Equal points differ by an integer vector. -/
theorem IntegerApart.of_eq {x y : ℝ × ℝ} (h : x = y) : IntegerApart x y :=
  ⟨0, 0, by simp [h]⟩

/-- The first strand after the `0`-smoothing of the lower crossing of the turning strands: up to the
height `0` it is the first strand of the smoothing of both crossings, and from there on the second
turning strand. -/
def halfSmoothed (z : ℝ) : ℝ × ℝ :=
  if z ≤ 0 then (sway z, rise z) else (1 / 2 - turn z, 1 / 2 - dent z)

/-- The second strand after the `0`-smoothing of the lower crossing of the turning strands: up to
the height `0` it is the second strand of the smoothing of both crossings, and from there on the
first turning strand. -/
def halfSmoothed' (z : ℝ) : ℝ × ℝ :=
  if z ≤ 0 then (1 / 2 - sway z, 1 / 2 - rise z) else (turn z, dent z)

/-- The smoothed strand at a height below the lower crossing. -/
theorem sway_eq_turn {z : ℝ} (h : z ≤ -(1 / 4) - 1 / 32) : sway z = turn z := by
  have h1 : |64 * (z + 1 / 4)| = -(64 * (z + 1 / 4)) := abs_of_neg (by linarith)
  rw [sway_of_nonpos (by linarith), turn_of_le_neg (by linarith), smoothAbs_eq_abs_of_le
    (by rw [h1]; linarith), h1]
  ring

/-- The smoothed strand at a height between the crossings. -/
theorem sway_eq_neg {z : ℝ} (h : -(1 / 4) + 1 / 32 ≤ z) (h' : z ≤ 1 / 4 - 1 / 32) :
    sway z = -z := by
  have hm : midCut z = 1 := midCut_of_le (abs_le.2 ⟨by linarith, by linarith⟩)
  rcases le_total z 0 with hz | hz
  · have h1 : |64 * (z + 1 / 4)| = 64 * (z + 1 / 4) := abs_of_pos (by linarith)
    rw [sway_of_nonpos hz, smoothAbs_eq_abs_of_le (by rw [h1]; linarith), h1, hm]
    ring
  · have h1 : |64 * (z - 1 / 4)| = -(64 * (z - 1 / 4)) := abs_of_neg (by linarith)
    rw [sway_of_nonneg hz, smoothAbs_eq_abs_of_le (by rw [h1]; linarith), h1, hm]
    ring

/-- The smoothed strand at a height above the upper crossing. -/
theorem sway_eq_turn_sub_one {z : ℝ} (h : 1 / 4 + 1 / 32 ≤ z) : sway z = turn z - 1 := by
  have h1 : |64 * (z - 1 / 4)| = 64 * (z - 1 / 4) := abs_of_pos (by linarith)
  rw [sway_of_nonneg (by linarith), turn_of_ge (by linarith), smoothAbs_eq_abs_of_le
    (by rw [h1]; linarith), h1]
  ring

/-- Between the crossings the first strand after the smoothing of the lower crossing is
straight. -/
theorem halfSmoothed_of_abs_le {z : ℝ} (h : |z| ≤ 1 / 4 - 1 / 32) :
    halfSmoothed z = (-z, 1 / 4) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hr : rise z = 1 / 4 := rise_of_le (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [halfSmoothed]
  split_ifs
  · rw [sway_eq_neg (by linarith) (by linarith), hr]
  · rw [dent_eq_rise (by rw [abs_of_pos (by linarith)]; linarith)
      (by rw [abs_of_neg (by linarith)]; linarith), hr,
      turn_of_le (abs_le.2 ⟨by linarith, by linarith⟩)]
    ext <;> simp only <;> ring

/-- Between the crossings the second strand after the smoothing of the lower crossing is
straight. -/
theorem halfSmoothed'_of_abs_le {z : ℝ} (h : |z| ≤ 1 / 4 - 1 / 32) :
    halfSmoothed' z = (1 / 2 + z, 1 / 4) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hr : rise z = 1 / 4 := rise_of_le (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [halfSmoothed']
  split_ifs
  · rw [sway_eq_neg (by linarith) (by linarith), hr]
    ext <;> simp only <;> ring
  · rw [dent_eq_rise (by rw [abs_of_pos (by linarith)]; linarith)
      (by rw [abs_of_neg (by linarith)]; linarith), hr,
      turn_of_le (abs_le.2 ⟨by linarith, by linarith⟩)]

/-- A function given by two smooth functions on the two sides of the height `0`, and by a third
one near this height, is smooth. -/
theorem contDiff_of_ite {f g h : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) {r : ℝ} (hr : 0 < r)
    (heq : ∀ z, |z| ≤ r → (if z ≤ 0 then f z else g z) = h z) :
    ContDiff ℝ ∞ fun z => if z ≤ 0 then f z else g z := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · refine hf.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hz] with w hw
    exact if_pos (le_of_lt hw)
  · refine hh.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (neg_lt_zero.2 hr) hr] with w hw
    exact heq w (abs_le.2 hw)
  · refine hg.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz] with w hw
    exact if_neg (not_le.2 hw)

/-- The first strand after the smoothing of the lower crossing is smooth. -/
theorem contDiff_halfSmoothed : ContDiff ℝ ∞ halfSmoothed :=
  contDiff_of_ite (contDiff_sway.prodMk contDiff_rise)
    ((contDiff_const.sub contDiff_turn).prodMk (contDiff_const.sub contDiff_dent))
    (contDiff_neg.prodMk contDiff_const) (by norm_num) fun _ h => halfSmoothed_of_abs_le h

/-- The second strand after the smoothing of the lower crossing is smooth. -/
theorem contDiff_halfSmoothed' : ContDiff ℝ ∞ halfSmoothed' :=
  contDiff_of_ite ((contDiff_const.sub contDiff_sway).prodMk (contDiff_const.sub contDiff_rise))
    (contDiff_turn.prodMk contDiff_dent) ((contDiff_const.add contDiff_id).prodMk contDiff_const)
    (by norm_num) fun _ h => halfSmoothed'_of_abs_le h

/-- The turning strand near the lower crossing. -/
theorem turn_dent_of_near_neg {z : ℝ} (h : |z - -(1 / 4)| ≤ 1 / 8) :
    (turn z, dent z) = (1 / 4 + (z - -(1 / 4)), 1 / 4 - hill (64 * (z - -(1 / 4))) / 64) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [turn_of_le (abs_le.2 ⟨by linarith, by linarith⟩), sub_neg_eq_add,
    dent_of_near_neg (by rwa [sub_neg_eq_add] at h)]
  ring_nf

/-- The turning strand near the upper crossing. -/
theorem turn_dent_of_near {z : ℝ} (h : |z - 1 / 4| ≤ 1 / 8) :
    (turn z, dent z) = (3 / 4 + (z - 1 / 4), 1 / 4 - hill (64 * (z - 1 / 4)) / 64) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [turn_of_le (abs_le.2 ⟨by linarith, by linarith⟩), dent_of_near h]
  ring_nf

/-- The second turning strand near the lower crossing. -/
theorem integerApart_turn_of_near_neg {z : ℝ} (h : |z - -(1 / 4)| ≤ 1 / 8) :
    IntegerApart (1 / 2 - turn z, 1 / 2 - dent z)
      (1 / 4 - (z - -(1 / 4)), 1 / 4 + hill (64 * (z - -(1 / 4))) / 64) := by
  have h1 := Prod.ext_iff.1 (turn_dent_of_near_neg h)
  simp only at h1
  refine .of_eq ?_
  rw [h1.1, h1.2]
  ext <;> simp only <;> ring

/-- The second turning strand near the upper crossing. -/
theorem integerApart_turn_of_near {z : ℝ} (h : |z - 1 / 4| ≤ 1 / 8) :
    IntegerApart (1 / 2 - turn z, 1 / 2 - dent z)
      (3 / 4 - (z - 1 / 4), 1 / 4 + hill (64 * (z - 1 / 4)) / 64) := by
  have h1 := Prod.ext_iff.1 (turn_dent_of_near h)
  simp only at h1
  refine ⟨-1, 0, ?_⟩
  rw [h1.1, h1.2]
  ext <;> simp <;> ring

/-- The `0`-smoothing of the lower crossing of the turning strands. -/
theorem smoothed_pairSet_turn (hπ : IsLatticeCover I π gridLattice) (S : Set M) :
    smoothed (fun q => π (crossChart (1 / 4) (-(1 / 4)) q)) zeroArcs
      (pairSet π S (fun z => (turn z, dent z)) fun z => (1 / 2 - turn z, 1 / 2 - dent z)) =
    pairSet π S halfSmoothed halfSmoothed' := by
  refine smoothed_pairSet hπ S (by norm_num) (fun z hz => .of_eq (turn_dent_of_near_neg hz))
    (fun z hz => integerApart_turn_of_near_neg hz) (fun z hz => .of_eq ?_) (fun z hz => .of_eq ?_)
    fun z hz => ?_
  · obtain ⟨h1, h2⟩ := abs_le.1 hz
    rw [halfSmoothed, if_pos (by linarith), sway_of_nonpos (by linarith),
      midCut_of_le (abs_le.2 ⟨by linarith, by linarith⟩),
      rise_of_le (abs_le.2 ⟨by linarith, by linarith⟩), one_mul, sub_neg_eq_add]
  · obtain ⟨h1, h2⟩ := abs_le.1 hz
    rw [halfSmoothed', if_pos (by linarith), sway_of_nonpos (by linarith),
      midCut_of_le (abs_le.2 ⟨by linarith, by linarith⟩),
      rise_of_le (abs_le.2 ⟨by linarith, by linarith⟩), one_mul, sub_neg_eq_add]
    ext <;> simp only <;> ring
  · rcases lt_or_ge 0 z with h0 | h0
    · rw [halfSmoothed, halfSmoothed', if_neg (by linarith), if_neg (by linarith)]
      exact Or.inr ⟨.of_eq rfl, .of_eq rfl⟩
    · rw [halfSmoothed, halfSmoothed', if_pos h0, if_pos h0]
      have hd : dent z = rise z := dent_eq_rise (by rw [sub_neg_eq_add] at hz; linarith)
        (by rw [abs_of_neg (by linarith)]; linarith)
      rcases le_abs.1 hz with h1 | h1
      · right
        rw [hd, sway_eq_neg (by linarith) (by linarith),
          turn_of_le (abs_le.2 ⟨by linarith, by linarith⟩),
          rise_of_le (abs_le.2 ⟨by linarith, by linarith⟩)]
        constructor <;> refine .of_eq ?_ <;> ext <;> simp only <;> ring
      · left
        rw [hd, sway_eq_turn (by linarith)]
        exact ⟨.of_eq rfl, .of_eq rfl⟩

/-- Near the upper crossing the first strand after the smoothing of the lower crossing is the
second turning strand. -/
theorem integerApart_halfSmoothed {z : ℝ} (h : |z - 1 / 4| ≤ 1 / 8) :
    IntegerApart (halfSmoothed z)
      (3 / 4 - (z - 1 / 4), 1 / 4 + hill (64 * (z - 1 / 4)) / 64) := by
  rw [halfSmoothed, if_neg (by linarith [(abs_le.1 h).1])]
  exact integerApart_turn_of_near h

/-- Near the upper crossing the second strand after the smoothing of the lower crossing is the
first turning strand. -/
theorem integerApart_halfSmoothed' {z : ℝ} (h : |z - 1 / 4| ≤ 1 / 8) :
    IntegerApart (halfSmoothed' z)
      (3 / 4 + (z - 1 / 4), 1 / 4 - hill (64 * (z - 1 / 4)) / 64) := by
  rw [halfSmoothed', if_neg (by linarith [(abs_le.1 h).1])]
  exact .of_eq (turn_dent_of_near h)

/-- **The `0`-smoothing of both crossings of the turning strands.** -/
theorem smoothed_smoothed_pairSet (hπ : IsLatticeCover I π gridLattice) (S : Set M) :
    smoothed (fun q => π (crossChart (3 / 4) (1 / 4) q)) zeroArcs
      (smoothed (fun q => π (crossChart (1 / 4) (-(1 / 4)) q)) zeroArcs
        (pairSet π S (fun z => (turn z, dent z)) fun z => (1 / 2 - turn z, 1 / 2 - dent z))) =
    pairSet π S (fun z => (sway z, rise z)) fun z => (1 / 2 - sway z, 1 / 2 - rise z) := by
  rw [smoothed_pairSet_turn hπ, pairSet_comm π S halfSmoothed,
    pairSet_comm π S fun z => (sway z, rise z)]
  refine smoothed_pairSet hπ S (by norm_num) (fun z hz => integerApart_halfSmoothed' hz)
    (fun z hz => integerApart_halfSmoothed hz) (fun z hz => .of_eq ?_) (fun z hz => ?_)
    fun z hz => ?_
  · obtain ⟨h1, h2⟩ := abs_le.1 hz
    rw [sway_of_nonneg (by linarith), midCut_of_le (abs_le.2 ⟨by linarith, by linarith⟩),
      rise_of_le (abs_le.2 ⟨by linarith, by linarith⟩), one_mul]
    ext <;> simp only <;> ring
  · obtain ⟨h1, h2⟩ := abs_le.1 hz
    refine ⟨-1, 0, ?_⟩
    rw [sway_of_nonneg (by linarith), midCut_of_le (abs_le.2 ⟨by linarith, by linarith⟩),
      rise_of_le (abs_le.2 ⟨by linarith, by linarith⟩), one_mul]
    ext <;> simp
    ring
  · rcases le_or_gt z 0 with h0 | h0
    · rw [halfSmoothed, halfSmoothed', if_pos h0, if_pos h0]
      exact Or.inl ⟨.of_eq rfl, .of_eq rfl⟩
    · rw [halfSmoothed, halfSmoothed', if_neg (by linarith), if_neg (by linarith)]
      have hd : dent z = rise z := dent_eq_rise (by rw [abs_of_pos (by linarith)]; linarith)
        (by linarith)
      rcases le_abs.1 hz with h1 | h1
      · right
        rw [hd, sway_eq_turn_sub_one (by linarith)]
        refine ⟨⟨1, 0, ?_⟩, ⟨-1, 0, ?_⟩⟩ <;> ext <;> simp <;> ring
      · left
        rw [hd, sway_eq_neg (by linarith) (by linarith),
          turn_of_le (abs_le.2 ⟨by linarith, by linarith⟩),
          rise_of_le (abs_le.2 ⟨by linarith, by linarith⟩)]
        constructor <;> refine .of_eq ?_ <;> ext <;> simp only <;> ring

/-- The `∞`-smoothing of the lower crossing of the turning strands misses the torus at its
height. -/
theorem notMem_smoothed_infty (hπ : IsLatticeCover I π gridLattice) (S : Set M)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 = -(1 / 4)) :
    π p ∉ smoothed (fun q => π (crossChart (1 / 4) (-(1 / 4)) q)) inftyArcs
      (pairSet π S (fun z => (turn z, dent z)) fun z => (1 / 2 - turn z, 1 / 2 - dent z)) :=
  notMem_smoothed_pairSet hπ S (by norm_num) (fun _ hz => .of_eq (turn_dent_of_near_neg hz))
    (fun _ hz => integerApart_turn_of_near_neg hz) hp

/-- The `∞`-smoothing of the upper crossing of the turning strands, after the `0`-smoothing of the
lower one, misses the torus at the height of the upper crossing. -/
theorem notMem_smoothed_zero_infty (hπ : IsLatticeCover I π gridLattice) (S : Set M)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p 2 = 1 / 4) :
    π p ∉ smoothed (fun q => π (crossChart (3 / 4) (1 / 4) q)) inftyArcs
      (smoothed (fun q => π (crossChart (1 / 4) (-(1 / 4)) q)) zeroArcs
        (pairSet π S (fun z => (turn z, dent z)) fun z =>
          (1 / 2 - turn z, 1 / 2 - dent z))) := by
  rw [smoothed_pairSet_turn hπ, pairSet_comm]
  exact notMem_smoothed_pairSet hπ S (by norm_num) (fun _ hz => integerApart_halfSmoothed' hz)
    (fun _ hz => integerApart_halfSmoothed hz) hp

end FurtherProofs.SkeinFloer
