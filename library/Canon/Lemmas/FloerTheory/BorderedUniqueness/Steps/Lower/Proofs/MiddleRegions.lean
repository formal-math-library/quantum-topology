/-
Lemmas only: the regions of a small wave and a band sum.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.BandSumRegion
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.UnitsSlab
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.SumChart
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.SumRegion
import Canon.Lemmas.FloerAnalysis.BP.EyeglassChart
import Canon.Lemmas.FloerAnalysis.HS.SlideBandClasses
import Canon.Lemmas.FloerAnalysis.ISO.BandModel

/-!
# The regions of a wave and a band sum

A small wave and a band sum cut out the two lenses of every band, the one below the circle `s`
merged with the slab of the band sum into one region of Euler characteristic zero.  These are all
the regions without a basepoint: a function constant on the regions extends over the waves to a
locally constant function off the band sum, and a basepoint is in every component of that.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.middleRegion`: the regions, numbered by the bands and the
  two halves.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.middleRegion_mem_regions`: they are regions.
* `FloerTheory.BorderedUniqueness.Lower.eq_zero_of_notMem_middleRegion`: the others are marked.
-/

open Set Function Filter Topology Manifold HeegaardFloer Manifold3 FloerAnalysis AlgebraicTopology
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open FarFloer.Based (BasedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The regions: the lens above the core and below the wave, and the one below the core and
above the wave, which for the circle `s` is the region that goes round. -/
def middleRegion (G : Fin d → ℝ × ℝ → S) (ψ : ℝ × ℝ → S) (s j : Fin d) (u₀ w₀ δ η τ : ℝ)
    (g : ℝ → ℝ) : Fin d × Bool → Set S
  | (k, true) => G k '' betweenGraphs 0 π (fun _ => 0) fun t => τ * Real.sin t
  | (k, false) =>
    if k = s then sumChart G ψ s j u₀ w₀ δ '' waveRegion τ u₀ w₀ η (clampWidth g η)
    else G k '' betweenGraphs π (2 * π) (fun t => τ * Real.sin t) fun _ => 0

/-- The sine is the same at angles with the same point of the circle. -/
theorem sin_eq_of_exp_eq {a b : ℝ} (h : Circle.exp a = Circle.exp b) :
    Real.sin a = Real.sin b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  rw [hm, Real.sin_add_int_mul_two_pi]

/-- An angle of the cut plane that is a small one up to whole turns is that one. -/
theorem eq_of_exp_eq_of_small {a x : ℝ} (ha : a ∈ Ioc (-π) π) (hx : |x| < 1)
    (h : Circle.exp a = Circle.exp x) : a = x := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h3 := Real.pi_gt_three
  have hxI := abs_lt.1 hx
  have h1 : (m : ℝ) < 1 := by nlinarith [ha.2]
  have h2 : (-1 : ℝ) < m := by nlinarith [ha.1]
  obtain rfl : m = 0 := by
    have : m < 1 := by exact_mod_cast h1
    have : -1 < m := by exact_mod_cast h2
    omega
  simpa using hm

/-- The point of given coordinates has their angle up to whole turns. -/
theorem exp_arg_ringPoint {q : ℝ × ℝ} (h : 0 < 5 + q.2) :
    Circle.exp (ringPoint q).arg = Circle.exp q.1 := by
  rw [ringPoint, Complex.arg_real_mul _ h, ← Circle.coe_exp, Circle.exp_arg]

variable {K B : Set S} {G : Fin d → ℝ × ℝ → S} {s j : Fin d} {ψ : ℝ × ℝ → S}
  {u₀ w₀ δ ε η τ : ℝ} {c : Fin d → Circle → S} {g : ℝ → ℝ}

/-- Small heights and the heights of the path with small angles are in the domain of the chart. -/
theorem ringPoint_mem_sumDomain (hψ : IsBandPath G B s j ψ u₀ w₀ δ) {q : ℝ × ℝ}
    (h : |q.2| < δ ∨ |1 - q.2| < δ ∨ |q.1| < δ ∧ q.2 ∈ Icc (0 : ℝ) 1) :
    ringPoint q ∈ sumDomain δ := by
  have h3 := hψ.lt
  have hn : 0 < 5 + q.2 := by
    rcases h with h | h | h
    · linarith [(abs_lt.1 h).1]
    · linarith [(abs_lt.1 h).2]
    · linarith [h.2.1]
  have e := norm_ringPoint hn
  rcases le_or_gt δ q.2 with h1 | h1
  · rcases le_or_gt q.2 (1 - δ) with h2 | h2
    · have hq : |q.1| < δ := by
        rcases h with h | h | h
        · linarith [le_abs_self q.2]
        · linarith [le_abs_self (1 - q.2)]
        · exact h.1
      have hq' := abs_lt.1 hq
      have hI : q.1 ∈ Ioc (-π) π := ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      have ec : (ringPoint q).arg = q.1 := congrArg Prod.fst (ringCoord_ringPoint hn hI)
      refine .inr ⟨Complex.mem_slitPlane_iff_arg.2 ⟨?_, norm_pos_iff.1 (e ▸ hn)⟩,
        by rwa [ec], by rw [e]; linarith [hψ.pos], by rw [e]; linarith⟩
      rw [ec]
      linarith [Real.pi_gt_three]
    · refine .inl (.inr (show |‖ringPoint q‖ - 6| < δ from ?_))
      rw [e]
      refine abs_lt.2 ⟨by linarith, ?_⟩
      rcases h with h | h | h
      · linarith [le_abs_self q.2]
      · linarith [(abs_lt.1 h).1]
      · linarith [h.2.2, hψ.pos]
  · refine .inl (.inl (show |‖ringPoint q‖ - 5| < δ from ?_))
    rw [e, add_sub_cancel_left]
    refine abs_lt.2 ⟨?_, h1⟩
    rcases h with h | h | h
    · exact (abs_lt.1 h).1
    · linarith [(abs_lt.1 h).2]
    · linarith [h.2.1, hψ.pos]

variable (hG : IsBandFamily K G) (hψ : IsBandPath G B s j ψ u₀ w₀ δ)
  (hc : IsBandSum G s j ψ u₀ w₀ ε η c) (hε : ε < δ) (hη : η < δ)

include hG hψ hc hε in
/-- The cores are on the band sum where the sine is not negative, and outside `s` everywhere. -/
theorem core_mem_circleSet {k : Fin d} {t : ℝ} (h : k = s → 0 ≤ Real.sin t) :
    G k (t, 0) ∈ circleSet c :=
  (core_mem_bandSum hG hψ hc hε k t).resolve_right fun ⟨hk, _, hx, m, e⟩ =>
    (h hk).not_gt (e ▸ sin_neg_of_start hψ (hx.le.trans hε.le) m)

include hG in
/-- The points of a small wave in the bands. -/
theorem mem_wave_iff (hτ0 : 0 < τ) (hτ1 : τ < 1) {k : Fin d} {p : ℝ × ℝ} (hp : |p.2| < 1) :
    G k p ∈ circleSet (bandCurve G (τ, 0)) ↔ p.2 = τ * Real.sin p.1 := by
  have hb : ∀ t, |τ * Real.sin t| < 1 := fun t => by
    rw [abs_mul, abs_of_pos hτ0]
    exact (mul_le_of_le_one_right hτ0.le (Real.abs_sin_le_one t)).trans_lt hτ1
  rw [circleSet, mem_iUnion]
  constructor
  · rintro ⟨l, hl⟩
    rw [hG.range_bandCurve] at hl
    obtain ⟨t, e⟩ := hl
    simp only [Isotopy.wave, zero_mul, add_zero] at e
    obtain rfl := hG.eq_of_apply_eq l k _ p (hb t) hp e
    obtain ⟨h2, m, hm⟩ := (hG.isBand l).injective _ p (hb t) hp e
    simp only at h2 hm
    rw [← h2, show t = p.1 + m * (2 * π) by linarith, Real.sin_add_int_mul_two_pi]
  · refine fun h => ⟨k, ?_⟩
    rw [hG.range_bandCurve]
    exact ⟨p.1, by simp [Isotopy.wave, ← h]⟩

include hG hψ hc hε hη in
/-- Points of the narrow bands off the two systems. -/
theorem band_mem_offCurves (hτ0 : 0 < τ) (hτ : τ < η) {k : Fin d} {p : ℝ × ℝ} (hp : |p.2| < δ)
    (hy : p.2 ≠ 0) (hw : p.2 ≠ τ * Real.sin p.1) (hj : k = j → p.2 < η)
    (hs : k = s → p.2 < 0 ∨ 0 ≤ Real.sin p.1) :
    G k p ∈ offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c) := by
  have h3 := hψ.lt
  rintro (h | h)
  · exact hw ((mem_wave_iff hG hτ0 (by linarith) (hp.trans (by linarith))).1 h)
  · rcases bandSum_mem_cases hG hψ hc hε hη hp.le h with h | ⟨hk, h⟩ | ⟨hk, h, x, hx, m, e⟩
    · exact hy h
    · exact (hj hk).not_ge h
    · rcases hs hk with h' | h'
      · exact h'.not_ge h
      · exact h'.not_gt (e ▸ sin_neg_of_start hψ hx m)

include hG hψ hc hε in
/-- An arc of the inner ring off the part left out is on the band sum. -/
theorem inner_mem_circleSet {a : ℝ} (ha : a ∈ Ioc (-π) π) (hax : ε ≤ |a|) :
    G s (u₀ + a, 0) ∈ circleSet c :=
  (core_mem_bandSum hG hψ hc hε s _).resolve_right fun ⟨_, x, hx, m, e⟩ => by
    have := eq_of_exp_eq_of_small ha (x := x) (by linarith [hψ.lt])
      (Circle.exp_eq_exp.2 ⟨m, by linarith⟩)
    rw [this] at hax
    exact hax.not_gt hx

include hG hc in
/-- An arc of the copy off the end of the path is on the band sum. -/
theorem copy_mem_circleSet {a : ℝ} (ha : a ∈ Ioc (-π) π) (hax : ε ≤ |a|) :
    G j (w₀ - a, η) ∈ circleSet c := by
  obtain ⟨g, -, -, -, -, -, hslid⟩ := hc.range_slid
  refine mem_iUnion.2 ⟨s, hslid.superset (.inl (.inr ?_))⟩
  rcases le_abs.1 hax with h | h
  · refine ⟨w₀ - a + 2 * π, ⟨by linarith [ha.2, Real.pi_gt_three, hc.pos.1], by linarith⟩, ?_⟩
    exact (hG.isBand j).periodic _ _
  · exact ⟨w₀ - a, ⟨by linarith, by linarith [ha.1, Real.pi_gt_three, hc.pos.1]⟩, rfl⟩

variable (hg : IsStrandWidth g ε η)
  (hslid : range (c s) = (fun u => G s (u, 0)) '' Icc (u₀ + ε) (u₀ + 2 * π - ε) ∪
    (fun u => G j (u, η)) '' Icc (w₀ + ε) (w₀ + 2 * π - ε) ∪
    ((fun y => ψ (g y, y)) '' Icc 0 (1 - η) ∪ (fun y => ψ (-g y, y)) '' Icc 0 (1 - η)))
  (hτ0 : 0 < τ) (hτ : τ < η)

include hψ hc hε hη hg in
/-- The data of the width, as the plane picture wants them. -/
theorem width_data : (π < u₀ - ε ∧ u₀ + ε < 2 * π) ∧ 0 < ε ∧ Continuous (clampWidth g η) ∧
    (∀ y, 0 < clampWidth g η y ∧ clampWidth g η y ≤ ε) ∧
    (∀ y ≤ 0, clampWidth g η y = ε) ∧ (∀ y, 1 - η ≤ y → clampWidth g η y = ε) :=
  ⟨⟨by linarith [hψ.start.1], by linarith [hψ.start.2]⟩, hc.pos.1,
    continuous_clampWidth hψ hg hη, clampWidth_mem hψ hg hη, fun y hy => by
    rw [clampWidth, max_eq_left (min_le_of_left_le hy), hg.apply_zero],
    fun y hy => clampWidth_of_ge hψ hg hη hy⟩

include hψ hc hε hη hg hτ0 hτ in
/-- The region that goes round lies in the domain of the chart, between its closed shape. -/
theorem waveRegion_subset : waveRegion τ u₀ w₀ η (clampWidth g η) ⊆ sumDomain δ := by
  obtain ⟨-, -, -, hwε, -, -⟩ := width_data hψ hc hε hη hg
  have h3 := hψ.lt
  intro z hz
  rw [← ringPoint_ringCoord z]
  refine ringPoint_mem_sumDomain hψ ?_
  rcases hz with (⟨-, h⟩ | ⟨-, h⟩) | ⟨h1, h2, -⟩
  · refine .inl (abs_lt.2 ⟨?_, h.2.2.trans hψ.pos⟩)
    nlinarith [h.2.1, Real.neg_one_le_sin (u₀ + (ringCoord z).1)]
  · obtain ⟨hx, hlo, hup⟩ := h
    have hx' : |(ringCoord z).1| < δ := hx.trans_le ((hwε _).2.trans hε.le)
    rcases lt_or_ge (ringCoord z).2 0 with h' | h'
    · refine .inl (abs_lt.2 ⟨?_, h'.trans hψ.pos⟩)
      nlinarith [Real.neg_one_le_sin (u₀ + (ringCoord z).1)]
    · exact .inr (.inr ⟨hx', h', by linarith⟩)
  · refine .inr (.inl (abs_lt.2 ⟨?_, ?_⟩)) <;>
      simp only [ringCoord] <;> linarith

include hG hψ hc hε hη hg hslid hτ0 hτ in
/-- The region that goes round is off the two systems. -/
theorem sumChart_mem_offCurves {z : ℂ} (hz : z ∈ waveRegion τ u₀ w₀ η (clampWidth g η)) :
    sumChart G ψ s j u₀ w₀ δ z ∈ offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c) := by
  obtain ⟨-, -, -, hwε, hw0, hw1⟩ := width_data hψ hc hε hη hg
  have h3 := hψ.lt
  have hπ3 := Real.pi_gt_three
  have hzd := waveRegion_subset hψ hc hε hη hg hτ0 hτ hz
  have hargI : z.arg ∈ Ioc (-π) π := ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩
  have hwave : ∀ l (t : ℝ), sumChart G ψ s j u₀ w₀ δ z ≠ G l (t, τ * Real.sin t) := fun l t e => by
    have ht : |τ * Real.sin t| ≤ τ := by
      rw [abs_mul, abs_of_pos hτ0]
      exact mul_le_of_le_one_right hτ0.le (Real.abs_sin_le_one t)
    have ht' := abs_le.1 ht
    rcases sumChart_band hψ hG hzd (p := (t, τ * Real.sin t))
      (ht.trans (hτ.trans hη).le) e with ⟨-, hn, he⟩ | ⟨-, hn, he⟩
    · simp only at hn he
      have hsin := sin_eq_of_exp_eq he
      rcases hz with (⟨-, h⟩ | ⟨-, h⟩) | ⟨h, -, -⟩
      · have h2 : τ * Real.sin (u₀ + z.arg) < ‖z‖ - 5 := h.2.1
        rw [← hsin, hn] at h2
        exact lt_irrefl _ h2
      · have h2 : τ * Real.sin (u₀ + z.arg) < ‖z‖ - 5 := h.2.1
        rw [← hsin, hn] at h2
        exact lt_irrefl _ h2
      · linarith
    · simp only at hn he
      rcases hz with (⟨-, h⟩ | ⟨-, h⟩) | ⟨h, -, h'⟩
      · have h2 : ‖z‖ - 5 < 0 := h.2.2
        linarith
      · have h2 : ‖z‖ - 5 < 1 - τ := h.2.2
        linarith
      · rw [sinShift_eq _ (norm_pos_iff.1 (by linarith : 0 < ‖z‖)),
          show π - w₀ + z.arg = π - (w₀ - z.arg) by ring, Real.sin_pi_sub,
          ← sin_eq_of_exp_eq he, hn] at h'
        exact lt_irrefl _ h'
  rintro (h | h) <;> obtain ⟨l, hl⟩ := mem_iUnion.1 h
  · rw [comp_apply, hG.range_bandCurve] at hl
    obtain ⟨t, ht⟩ := hl
    exact hwave l t (by simpa [Isotopy.wave] using ht.symm)
  have hcore : ∀ {l : Fin d} {u : ℝ}, sumChart G ψ s j u₀ w₀ δ z = G l (u, 0) →
      l = s ∧ |z.arg| < ε ∧ Circle.exp u = Circle.exp (u₀ + z.arg) := fun {l u} e => by
    rcases sumChart_band hψ hG hzd (p := (u, 0)) (by simpa using hψ.pos.le) e with
      ⟨hl, hn, he⟩ | ⟨-, hn, -⟩
    · simp only at hn
      refine ⟨hl, ?_, he⟩
      rcases hz with (⟨-, h⟩ | ⟨-, h⟩) | ⟨h, -, -⟩
      · have h2 : ‖z‖ - 5 < 0 := h.2.2
        linarith
      · have h2 : |z.arg| < clampWidth g η (‖z‖ - 5) := h.1
        rwa [hw0 _ hn.le] at h2
      · linarith
    · simp only at hn
      rcases hz with (⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h, -⟩
      · have h2 : ‖z‖ - 5 < 0 := h.2.2
        linarith
      · have h2 : ‖z‖ - 5 < 1 - τ := h.2.2
        linarith
      · linarith
  rcases eq_or_ne l s with rfl | hls
  swap
  · rw [comp_apply, hc.range_other l hls] at hl
    obtain ⟨u, e⟩ := hl
    exact hls (hcore e.symm).1
  rw [comp_apply, hslid] at hl
  have hstrand : ∀ x y : ℝ, |x| ≤ ε → y ∈ Icc 0 (1 - η) → |x| = g y →
      sumChart G ψ l j u₀ w₀ δ z = ψ (x, y) → False := fun x y hx hy hxy e => by
    have hn0 : 0 < 5 + ((x, y) : ℝ × ℝ).2 := by simp only; linarith [hy.1]
    have hI : x ∈ Ioc (-π) π := ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩
    have hc' := ringCoord_ringPoint (q := (x, y)) hn0 hI
    have ha : (ringPoint (x, y)).arg = x := congrArg Prod.fst hc'
    have hny : ‖ringPoint (x, y)‖ - 5 = y := congrArg Prod.snd hc'
    have hp : sumChart G ψ l j u₀ w₀ δ (ringPoint (x, y)) = ψ (x, y) := by
      rw [sumChart_path hψ (ha.symm ▸ hx.trans hε.le)
        (hny.symm ▸ ⟨hy.1, by linarith [hy.2, hc.pos.2]⟩), ha, hny]
    obtain rfl := injOn_sumChart hψ hG hzd (ringPoint_mem_sumDomain hψ
      (.inr (.inr ⟨hx.trans_lt hε, hy.1, by linarith [hy.2, hc.pos.2]⟩))) (e.trans hp.symm)
    rcases hz with (⟨-, h⟩ | ⟨-, h⟩) | ⟨h, -, -⟩
    · have h2 : ‖ringPoint (x, y)‖ - 5 < 0 := h.2.2
      linarith [hy.1]
    · have h2 : |(ringPoint (x, y)).arg| < clampWidth g η (‖ringPoint (x, y)‖ - 5) := h.1
      rw [ha, hny, clampWidth_of_mem hy, hxy] at h2
      exact lt_irrefl _ h2
    · linarith [hy.2]
  rcases hl with (⟨u, hu, e⟩ | ⟨u, hu, e⟩) | ⟨y, hy, e⟩ | ⟨y, hy, e⟩
  · obtain ⟨-, hax, he⟩ := hcore e.symm
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    rcases lt_or_ge m 1 with hm1 | hm1
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.1 hm1
      nlinarith [hu.1, (abs_lt.1 hax).2]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      nlinarith [hu.2, (abs_lt.1 hax).1]
  · rcases sumChart_band hψ hG hzd (p := (u, η)) (by rw [abs_of_pos hc.pos.2]; exact hη.le)
      e.symm with ⟨hjs, -, -⟩ | ⟨-, hn, he⟩
    · exact hψ.ne hjs.symm
    simp only at hn
    rcases hz with (⟨-, h⟩ | ⟨-, h⟩) | ⟨h, -, -⟩
    · have h2 : ‖z‖ - 5 < 0 := h.2.2
      linarith
    · have h2 : |z.arg| < clampWidth g η (‖z‖ - 5) := h.1
      rw [hw1 _ (by linarith)] at h2
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
      rcases lt_or_ge m 1 with hm1 | hm1
      · have : (m : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.1 hm1
        nlinarith [hu.1, (abs_lt.1 h2).1]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        nlinarith [hu.2, (abs_lt.1 h2).2]
    · linarith
  · exact hstrand (g y) y (by rw [abs_of_pos (hg.bound y hy).1]; exact (hg.bound y hy).2) hy
      (abs_of_pos (hg.bound y hy).1) e.symm
  · exact hstrand (-g y) y (by rw [abs_neg, abs_of_pos (hg.bound y hy).1]; exact (hg.bound y hy).2)
      hy (by rw [abs_neg, abs_of_pos (hg.bound y hy).1]) e.symm

variable [RiemannSurface S]

include hG hψ hc hε hη hg hslid hτ0 hτ in
/-- The region that goes round is a region of Euler characteristic zero. -/
theorem roundRegion_mem_regions :
    sumChart G ψ s j u₀ w₀ δ '' waveRegion τ u₀ w₀ η (clampWidth g η) ∈
        regions (range ∘ bandCurve G (τ, 0)) (range ∘ c) ∧
      eulerCharacteristic
        ↥(sumChart G ψ s j u₀ w₀ δ '' waveRegion τ u₀ w₀ η (clampWidth g η)) = 0 := by
  obtain ⟨hu, hε0, hwc, hwε, hw0, hw1⟩ := width_data hψ hc hε hη hg
  have h3 := hψ.lt
  have hπ3 := Real.pi_gt_three
  have hτδ : τ < δ := hτ.trans hη
  set w := clampWidth g η with hwdef
  obtain ⟨ho, hconn, heul⟩ := eulerCharacteristic_waveRegion (w₀ := w₀) hu hε0 hwc hwε hw0 hw1
    hτ0 hτ (by linarith)
  obtain ⟨hΓs, hΓd⟩ := sumChart_smooth hψ hG
  set Γ := sumChart G ψ s j u₀ w₀ δ
  have hopen : ∀ U, IsOpen U → U ⊆ sumDomain δ → IsOpen (Γ '' U) := fun U hU hs =>
    Manifold.isOpen_image_of_isLocalDiffeomorphAt hU fun z hz =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (eventually_of_mem (isOpen_sumDomain.mem_nhds (hs hz)) fun y hy =>
          hΓs.contMDiffAt (isOpen_sumDomain.mem_nhds hy))
        (BP.bijective_mfderiv_of_injective (hΓd z (hs hz)))
  -- the closed shape
  set C : Set (ℝ × ℝ) := (Icc (-π) π ×ˢ Icc (-1) 1) ∩
    ({q | Real.sin (u₀ + q.1) ≤ 0 ∧ τ * Real.sin (u₀ + q.1) ≤ q.2 ∧ q.2 ≤ 0} ∪
      {q | |q.1| ≤ w q.2 ∧ τ * Real.sin (u₀ + q.1) ≤ q.2 ∧ q.2 ≤ 1 - τ} ∪
      {q | 1 - η ≤ q.2 ∧ τ * Real.sin (w₀ - q.1) ≤ 1 - q.2}) with hC
  have hCc : IsCompact C := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ((IsClosed.union ?_ ?_).union ?_)
    · exact (isClosed_le (f := fun q : ℝ × ℝ => Real.sin (u₀ + q.1)) (by fun_prop)
        continuous_const).inter ((isClosed_le (f := fun q : ℝ × ℝ => τ * Real.sin (u₀ + q.1))
          (by fun_prop) continuous_snd).inter (isClosed_le continuous_snd continuous_const))
    · exact (isClosed_le continuous_fst.abs (hwc.comp continuous_snd)).inter
        ((isClosed_le (f := fun q : ℝ × ℝ => τ * Real.sin (u₀ + q.1)) (by fun_prop)
          continuous_snd).inter (isClosed_le continuous_snd continuous_const))
    · exact (isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (f := fun q : ℝ × ℝ => τ * Real.sin (w₀ - q.1)) (g := fun q => 1 - q.2)
          (by fun_prop) (by fun_prop))
  have hsub : waveRegion τ u₀ w₀ η w ⊆ ringPoint '' C := fun z hz => by
    refine ⟨ringCoord z, ⟨⟨⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩, ?_⟩,
      ringPoint_ringCoord z⟩
    · have hd := waveRegion_subset hψ hc hε hη hg hτ0 hτ hz
      rcases sumDomain_cases hψ hd with ⟨-, h⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2, -⟩
      · exact ⟨by linarith [(abs_le.1 h).1, (show (ringCoord z).2 = ‖z‖ - 5 from rfl)],
          by linarith [(abs_le.1 h).2, (show (ringCoord z).2 = ‖z‖ - 5 from rfl)]⟩
      · rcases hz with (⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h, -⟩
        · exact ⟨by linarith [hψ.pos, (show (ringCoord z).2 = ‖z‖ - 5 from rfl)],
            by linarith [h.2.2]⟩
        · exact ⟨by linarith [hψ.pos, (show (ringCoord z).2 = ‖z‖ - 5 from rfl)],
            by linarith [h.2.2]⟩
        · exact ⟨by linarith [hψ.pos, (show (ringCoord z).2 = ‖z‖ - 5 from rfl)],
            by linarith [(show (ringCoord z).2 = ‖z‖ - 5 from rfl)]⟩
      · exact ⟨by linarith [hψ.pos, (show (ringCoord z).2 = ‖z‖ - 5 from rfl)],
          by linarith [hψ.pos, (show (ringCoord z).2 = ‖z‖ - 5 from rfl)]⟩
    rcases hz with (⟨-, h⟩ | ⟨-, h⟩) | ⟨h1, h2, h'⟩
    · refine .inl (.inl ⟨?_, h.2.1.le, h.2.2.le⟩)
      have hlt : τ * Real.sin (u₀ + (ringCoord z).1) < 0 := h.2.1.trans h.2.2
      by_contra hcon
      exact hlt.not_ge (mul_nonneg hτ0.le (not_le.1 hcon).le)
    · exact .inl (.inr ⟨h.1.le, h.2.1.le, h.2.2.le⟩)
    · refine .inr ⟨by simp only [ringCoord]; linarith, ?_⟩
      rw [sinShift_eq _ (norm_pos_iff.1 (by linarith : 0 < ‖z‖)),
        show π - w₀ + z.arg = π - (w₀ - z.arg) by ring, Real.sin_pi_sub] at h'
      simp only [ringCoord]
      linarith
  have hdom : ringPoint '' C ⊆ sumDomain δ := by
    rintro _ ⟨q, ⟨hbox, (⟨-, h1, h2⟩ | ⟨h1, h2, h3'⟩) | ⟨h1, -⟩⟩, rfl⟩ <;>
      refine ringPoint_mem_sumDomain hψ ?_
    · refine .inl (abs_lt.2 ⟨?_, h2.trans_lt hψ.pos⟩)
      nlinarith [Real.neg_one_le_sin (u₀ + q.1)]
    · rcases lt_or_ge q.2 0 with h' | h'
      · refine .inl (abs_lt.2 ⟨?_, h'.trans hψ.pos⟩)
        nlinarith [Real.neg_one_le_sin (u₀ + q.1)]
      · exact .inr (.inr ⟨h1.trans_lt ((hwε _).2.trans_lt hε), h', by linarith⟩)
    · exact .inr (.inl (abs_lt.2 ⟨by linarith [hbox.2.2, hψ.pos], by linarith⟩))
  have hne : (waveRegion τ u₀ w₀ η w).Nonempty := by
    refine ⟨ringPoint (0, 1 / 2), .inl (.inr ?_)⟩
    have e := ringCoord_ringPoint (q := ((0 : ℝ), 1 / 2)) (by norm_num)
      ⟨by linarith, by linarith⟩
    have hsn := mul_sin_neg hu hτ0 (x := 0) (by simpa using hε0.le)
    refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨?_, ?_⟩, ?_⟩
    rotate_left 2
    · show ringCoord _ ∈ waveStrip τ u₀ w
      rw [e]
      exact ⟨by simpa using (hwε _).1, by simp only; linarith, by simp only; linarith⟩
    · rw [show (ringPoint ((0 : ℝ), 1 / 2)).arg = 0 from congrArg Prod.fst e]
      linarith
    · exact norm_pos_iff.1 (by rw [norm_ringPoint (by norm_num)]; norm_num)
  have hbd : ∀ z ∈ ringPoint '' C, z ∉ waveRegion τ u₀ w₀ η w →
      Γ z ∉ offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c) := by
    rintro _ ⟨q, ⟨⟨⟨hq1, hq1'⟩, hq2, hq2'⟩, hq⟩, rfl⟩ hnot hoff
    have hn : 0 < 5 + q.2 := by linarith
    set z := ringPoint q with hz
    have hy : ‖z‖ - 5 = q.2 := by rw [hz, norm_ringPoint hn, add_sub_cancel_left]
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have hexp : Circle.exp z.arg = Circle.exp q.1 := exp_arg_ringPoint hn
    have hsu : Real.sin (u₀ + z.arg) = Real.sin (u₀ + q.1) :=
      sin_eq_of_exp_eq (by rw [Circle.exp_add, Circle.exp_add, hexp])
    have hsw : Real.sin (w₀ - z.arg) = Real.sin (w₀ - q.1) :=
      sin_eq_of_exp_eq (by rw [Circle.exp_sub, Circle.exp_sub, hexp])
    have hargI : z.arg ∈ Ioc (-π) π := ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩
    have hslit : |z.arg| < ε + 1 → z ∈ Complex.slitPlane := fun h =>
      Complex.mem_slitPlane_iff_arg.2 ⟨fun e => by
        rw [e, abs_of_pos Real.pi_pos] at h; linarith, hz0⟩
    have hcol : 1 - η < q.2 → q.2 < 1 → τ * Real.sin (w₀ - q.1) < 1 - q.2 → False :=
      fun h1 h2 h4 => hnot (.inr ⟨by linarith, by linarith, by
        rw [sinShift_eq _ hz0, show π - w₀ + z.arg = π - (w₀ - z.arg) by ring, Real.sin_pi_sub, hsw]
        linarith⟩)
    have hstrip : |z.arg| < w q.2 → τ * Real.sin (u₀ + q.1) < q.2 → q.2 < 1 - τ → False :=
      fun h1 h2 h4 => hnot (.inl (.inr ⟨hslit (h1.trans_le ((hwε _).2.trans (by linarith))),
        show |z.arg| < w (‖z‖ - 5) by rwa [hy],
        show τ * Real.sin (u₀ + z.arg) < ‖z‖ - 5 by rw [hy, hsu]; exact h2,
        show ‖z‖ - 5 < _ by rwa [hy]⟩))
    have hwave_s : |q.2| < δ → q.2 = τ * Real.sin (u₀ + q.1) → False := fun h1 h2 => hoff (.inl (by
      show Γ z ∈ circleSet (bandCurve G (τ, 0))
      rw [show Γ z = G s (u₀ + z.arg, ‖z‖ - 5) from sumChart_inner (by
        rw [hy]; exact (abs_lt.1 h1).2.le), hy]
      exact (mem_wave_iff hG hτ0 (by linarith) (p := (u₀ + z.arg, q.2))
        (show |q.2| < 1 by linarith)).2
        (by show q.2 = τ * Real.sin (u₀ + z.arg); rw [hsu]; exact h2)))
    have houter : |1 - q.2| ≤ δ → Γ z = G j (w₀ - z.arg, 1 - q.2) := fun h => by
      rw [show Γ z = G j (w₀ - z.arg, 6 - ‖z‖) from sumChart_outer hψ (by
        rwa [show 6 - ‖z‖ = 1 - q.2 by linarith]), show 6 - ‖z‖ = 1 - q.2 by linarith]
    have hwave_j : |1 - q.2| < δ → 1 - q.2 = τ * Real.sin (w₀ - q.1) → False :=
      fun h1 h2 => hoff (.inl (by
        show Γ z ∈ circleSet (bandCurve G (τ, 0))
        rw [houter h1.le]
        exact (mem_wave_iff hG hτ0 (by linarith) (p := (w₀ - z.arg, 1 - q.2))
          (show |1 - q.2| < 1 by linarith)).2
          (by show 1 - q.2 = τ * Real.sin (w₀ - z.arg); rw [hsw]; exact h2)))
    have hcollar : 1 - η ≤ q.2 → τ * Real.sin (w₀ - q.1) ≤ 1 - q.2 →
        (q.2 = 1 - η → |z.arg| < ε → False) → False := fun h1 h4 hgap => by
      rcases eq_or_lt_of_le h4 with e | e
      · exact hwave_j (abs_lt.2 ⟨by linarith [hψ.pos], by linarith⟩) e.symm
      rcases eq_or_lt_of_le hq2' with e' | e'
      · refine hoff (.inr ?_)
        show Γ z ∈ circleSet c
        rw [houter (by rw [e', sub_self, abs_zero]; exact hψ.pos.le), e', sub_self]
        exact core_mem_circleSet hG hψ hc hε fun h => absurd h hψ.ne.symm
      rcases eq_or_lt_of_le h1 with e'' | e''
      · rcases lt_or_ge |z.arg| ε with ha | ha
        · exact hgap e''.symm ha
        refine hoff (.inr ?_)
        show Γ z ∈ circleSet c
        rw [houter (by rw [← e'', sub_sub_cancel, abs_of_pos hc.pos.2]; exact hη.le), ← e'',
          sub_sub_cancel]
        exact copy_mem_circleSet hG hc hargI ha
      · exact hcol e'' e' e
    have hsinneg : ∀ {x : ℝ}, |x| ≤ ε → τ * Real.sin (u₀ + x) < 0 := fun hx =>
      mul_sin_neg hu hτ0 hx
    rcases hq with (⟨hs0, hlo, hup⟩ | ⟨hx, hlo, hup⟩) | ⟨hlo, hup⟩
    · -- below the inner ring
      rcases eq_or_lt_of_le hlo with e | e
      · exact hwave_s (abs_lt.2 ⟨by nlinarith [Real.neg_one_le_sin (u₀ + q.1)],
          by linarith [hψ.pos]⟩) e.symm
      rcases eq_or_lt_of_le hup with e' | e'
      · rcases lt_or_ge |z.arg| ε with ha | ha
        · exact hstrip (by rw [hw0 _ hup]; exact ha) e (by linarith)
        refine hoff (.inr ?_)
        show Γ z ∈ circleSet c
        rw [show Γ z = G s (u₀ + z.arg, ‖z‖ - 5) from sumChart_inner (by linarith [hψ.pos]),
          show ‖z‖ - 5 = 0 by linarith]
        exact inner_mem_circleSet hG hψ hc hε hargI ha
      · have hne : τ * Real.sin (u₀ + z.arg) < 0 := by rw [hsu]; linarith
        have hsn : Real.sin (u₀ + z.arg) < 0 := by
          by_contra hcon
          exact hne.not_ge (mul_nonneg hτ0.le (not_lt.1 hcon))
        have hI : z.arg ∈ Ioo (π - u₀) (2 * π - u₀) := by
          constructor
          · by_contra hcon
            rcases le_or_gt 0 (u₀ + z.arg) with h | h
            · exact hsn.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith))
            · linarith [hargI.1, hu.1]
          · by_contra hcon
            exact hsn.not_ge (by
              rw [← Real.sin_sub_two_pi]
              exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hargI.2, hu.2]))
        exact hnot (.inl (.inl ⟨Complex.mem_slitPlane_iff_arg.2
            ⟨fun e'' => by linarith [hI.2, hu.1], hz0⟩, hI,
          show τ * Real.sin (u₀ + z.arg) < ‖z‖ - 5 by rw [hy, hsu]; exact e,
          show ‖z‖ - 5 < 0 by rw [hy]; exact e'⟩))
    · have hxε : |q.1| ≤ ε := hx.trans (hwε _).2
      have harg : z.arg = q.1 := eq_of_exp_eq_of_small hargI (by linarith) hexp
      rcases eq_or_lt_of_le hlo with e | e
      · refine hwave_s ?_ e.symm
        rw [← e, abs_mul, abs_of_pos hτ0]
        exact (mul_le_of_le_one_right hτ0.le (Real.abs_sin_le_one _)).trans_lt hτδ
      rcases lt_or_ge (1 - η) q.2 with h' | h'
      · exact hcollar h'.le (by nlinarith [Real.sin_le_one (w₀ - q.1)]) fun e' _ => by linarith
      rcases eq_or_lt_of_le hx with e' | e'
      swap
      · exact hstrip (by rw [harg]; exact e') e (by linarith)
      rcases lt_or_ge q.2 0 with h0 | h0
      · refine hnot (.inl (.inl ⟨hslit (by rw [harg]; linarith), ⟨⟨?_, ?_⟩,
          show τ * Real.sin (u₀ + z.arg) < ‖z‖ - 5 by rw [hy, hsu]; exact e,
          show ‖z‖ - 5 < 0 by rw [hy]; exact h0⟩⟩))
        · show π - u₀ < z.arg; rw [harg]; linarith [(abs_le.1 hxε).1, hu.1]
        · show z.arg < 2 * π - u₀; rw [harg]; linarith [(abs_le.1 hxε).2, hu.2]
      refine hoff (.inr ?_)
      show Γ z ∈ circleSet c
      rw [show Γ z = ψ (z.arg, ‖z‖ - 5) from sumChart_path hψ (by rw [harg]; linarith)
        ⟨by linarith, by linarith [hc.pos.2]⟩, harg, hy]
      refine mem_iUnion.2 ⟨s, hslid.superset (.inr ?_)⟩
      rw [hwdef, clampWidth_of_mem ⟨h0, h'⟩] at e'
      rcases abs_cases q.1 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at e'
      · exact .inl ⟨q.2, ⟨h0, h'⟩, by simp [← e']⟩
      · exact .inr ⟨q.2, ⟨h0, h'⟩, by simp [← e']⟩
    · refine hcollar hlo hup fun e ha => hstrip ?_ ?_ (by linarith)
      · rw [hw1 _ hlo]
        exact ha
      · nlinarith [Real.sin_le_one (u₀ + q.1)]
  obtain ⟨hreg, hχ⟩ := HS.mem_regions_image (a := range ∘ bandCurve G (τ, 0)) (b := range ∘ c)
    hΓs.continuousOn (injOn_sumChart hψ hG) hopen ho
    hne hconn
    (hCc.image continuous_ringPoint) hsub hdom
    (fun z hz => sumChart_mem_offCurves hG hψ hc hε hη hg hslid hτ0 hτ hz) hbd
  exact ⟨hreg, hχ.trans heul⟩

omit [RiemannSurface S] in
include hG hψ hc hε hη hg hτ0 hτ in
/-- The places of the region that goes round in the middle of the bands. -/
theorem round_band_cases {k : Fin d} {p : ℝ × ℝ} (hp : |p.2| ≤ δ)
    (h : G k p ∈ sumChart G ψ s j u₀ w₀ δ '' waveRegion τ u₀ w₀ η (clampWidth g η)) :
    (k = s ∧ τ * Real.sin p.1 < p.2 ∧
        (p.2 < 0 ∨ Circle.exp p.1 ∈ (fun x => Circle.exp (u₀ + x)) '' Icc (-δ) δ)) ∨
      k = j ∧ 0 < p.2 ∧ τ * Real.sin p.1 < p.2 := by
  obtain ⟨-, -, -, hwε, -, -⟩ := width_data hψ hc hε hη hg
  have h3 := hψ.lt
  have hp' := abs_le.1 hp
  obtain ⟨z, hz, hze⟩ := h
  rcases sumChart_band hψ hG (waveRegion_subset hψ hc hε hη hg hτ0 hτ hz) hp hze with
    ⟨hk, hn, he⟩ | ⟨hk, hn, he⟩
  · left
    rcases hz with (⟨-, h⟩ | ⟨-, h⟩) | ⟨h, -, -⟩
    · have h1 : τ * Real.sin (u₀ + z.arg) < ‖z‖ - 5 := h.2.1
      have h2 : ‖z‖ - 5 < 0 := h.2.2
      exact ⟨hk, by rw [sin_eq_of_exp_eq he, ← hn]; exact h1, .inl (hn ▸ h2)⟩
    · have h1 : τ * Real.sin (u₀ + z.arg) < ‖z‖ - 5 := h.2.1
      have h2 : |z.arg| < clampWidth g η (‖z‖ - 5) := h.1
      exact ⟨hk, by rw [sin_eq_of_exp_eq he, ← hn]; exact h1,
        .inr ⟨z.arg, abs_le.1 ((h2.trans_le ((hwε _).2.trans hε.le)).le), he.symm⟩⟩
    · linarith
  · right
    rcases hz with (⟨-, h⟩ | ⟨-, h⟩) | ⟨h1, h2, h'⟩
    · have h2 : ‖z‖ - 5 < 0 := h.2.2
      linarith
    · have h2 : ‖z‖ - 5 < 1 - τ := h.2.2
      exact ⟨hk, by linarith, by nlinarith [Real.sin_le_one p.1]⟩
    · rw [sinShift_eq _ (norm_pos_iff.1 (by linarith : 0 < ‖z‖)),
        show π - w₀ + z.arg = π - (w₀ - z.arg) by ring, Real.sin_pi_sub] at h'
      exact ⟨hk, by linarith, by rw [sin_eq_of_exp_eq he, ← hn]; exact h'⟩

/-- An angle of positive sine is in the first half turn up to whole turns. -/
theorem exists_shift_pos {t : ℝ} (h : 0 < Real.sin t) :
    ∃ m : ℤ, t + m * (2 * π) ∈ Ioo 0 π := by
  set m := toIcoDiv Real.two_pi_pos 0 t
  have e : toIcoMod Real.two_pi_pos 0 t = t + (-m : ℤ) * (2 * π) := by
    have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 t
    rw [zsmul_eq_mul] at this
    push_cast
    linarith
  have hI := toIcoMod_mem_Ico Real.two_pi_pos 0 t
  rw [e] at hI
  rw [← Real.sin_add_int_mul_two_pi t (-m)] at h
  refine ⟨-m, lt_of_le_of_ne hI.1 fun e0 => ?_, not_le.1 fun hle => h.not_ge ?_⟩
  · rw [← e0, Real.sin_zero] at h
    exact lt_irrefl _ h
  · rw [← Real.sin_sub_two_pi]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hI.2]) (by linarith)

/-- An angle of negative sine is in the second half turn up to whole turns. -/
theorem exists_shift_neg {t : ℝ} (h : Real.sin t < 0) :
    ∃ m : ℤ, t + m * (2 * π) ∈ Ioo π (2 * π) := by
  obtain ⟨m, h1, h2⟩ := exists_shift_pos (t := t - π) (by rw [Real.sin_sub_pi]; linarith)
  exact ⟨m, by linarith, by linarith⟩

omit [RiemannSurface S] in
include hG hτ0 in
/-- The lens above a core in the bands. -/
theorem band_mem_upperLens (hτ1 : τ < 1) {k l : Fin d} {p : ℝ × ℝ} (hp : |p.2| < 1) :
    G k p ∈ middleRegion G ψ s j u₀ w₀ δ η τ g (l, true) ↔
      l = k ∧ 0 < p.2 ∧ p.2 < τ * Real.sin p.1 := by
  constructor
  · rintro ⟨q, ⟨-, hlo, hup⟩, e⟩
    simp only at hlo hup
    have hq : |q.2| < 1 := abs_lt.2 ⟨by linarith, by nlinarith [Real.sin_le_one q.1]⟩
    obtain rfl := hG.eq_of_apply_eq l k q p hq hp e
    obtain ⟨h2, m, hm⟩ := (hG.isBand l).injective q p hq hp e
    rw [← h2, show p.1 = q.1 + (-m : ℤ) * (2 * π) by push_cast; linarith,
      Real.sin_add_int_mul_two_pi]
    exact ⟨rfl, hlo, hup⟩
  · rintro ⟨rfl, hlo, hup⟩
    obtain ⟨m, hm⟩ := exists_shift_pos (t := p.1) (by nlinarith)
    exact ⟨(p.1 + m * (2 * π), p.2), ⟨hm, hlo, by simpa [Real.sin_add_int_mul_two_pi] using hup⟩,
      (hG.isBand l).periodic_int m p.1 p.2⟩

omit [RiemannSurface S] in
include hG hτ0 in
/-- The lens below a core in the bands. -/
theorem band_mem_lowerLens (hτ1 : τ < 1) {k l : Fin d} (hl : l ≠ s) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    G k p ∈ middleRegion G ψ s j u₀ w₀ δ η τ g (l, false) ↔
      l = k ∧ τ * Real.sin p.1 < p.2 ∧ p.2 < 0 := by
  rw [middleRegion, if_neg hl]
  constructor
  · rintro ⟨q, ⟨-, hlo, hup⟩, e⟩
    simp only at hlo hup
    have hq : |q.2| < 1 := abs_lt.2 ⟨by nlinarith [Real.neg_one_le_sin q.1], by linarith⟩
    obtain rfl := hG.eq_of_apply_eq l k q p hq hp e
    obtain ⟨h2, m, hm⟩ := (hG.isBand l).injective q p hq hp e
    rw [← h2, show p.1 = q.1 + (-m : ℤ) * (2 * π) by push_cast; linarith,
      Real.sin_add_int_mul_two_pi]
    exact ⟨rfl, hlo, hup⟩
  · rintro ⟨rfl, hlo, hup⟩
    obtain ⟨m, hm⟩ := exists_shift_neg (t := p.1) (by nlinarith)
    exact ⟨(p.1 + m * (2 * π), p.2), ⟨hm, by simpa [Real.sin_add_int_mul_two_pi] using hlo, hup⟩,
      (hG.isBand l).periodic_int m p.1 p.2⟩

omit [RiemannSurface S] in
include hG hψ hτ0 in
/-- The region that goes round holds the lens below the core of `s`. -/
theorem lens_mem_round {p : ℝ × ℝ} (h1 : τ * Real.sin p.1 < p.2) (h2 : p.2 < 0) (hp : -1 < p.2) :
    G s p ∈ middleRegion G ψ s j u₀ w₀ δ η τ g (s, false) := by
  rw [middleRegion, if_pos rfl]
  obtain ⟨m, hm1, hm2⟩ := exists_shift_neg (t := p.1) (by nlinarith)
  set a := p.1 + m * (2 * π) - u₀ with ha
  have hn : 0 < 5 + p.2 := by linarith
  have hI : a ∈ Ioc (-π) π :=
    ⟨by linarith [hψ.start.2, hψ.pos], by linarith [hψ.start.1, hψ.pos]⟩
  have hc' := ringCoord_ringPoint (q := (a, p.2)) hn hI
  have hnorm : ‖ringPoint (a, p.2)‖ = 5 + p.2 := norm_ringPoint (q := (a, p.2)) hn
  refine ⟨ringPoint (a, p.2), .inl (.inl ⟨Complex.mem_slitPlane_iff_arg.2
    ⟨?_, norm_pos_iff.1 (by rw [hnorm]; exact hn)⟩, ?_⟩), ?_⟩
  · rw [show (ringPoint (a, p.2)).arg = a from congrArg Prod.fst hc']
    exact fun e => by linarith [hψ.start.1, hψ.pos]
  · show ringCoord _ ∈ waveLens τ u₀
    rw [hc']
    refine ⟨⟨by simp only; linarith, by simp only; linarith⟩, ?_, h2⟩
    simp only [ha, add_sub_cancel, Real.sin_add_int_mul_two_pi]
    exact h1
  · rw [sumChart_inner (by rw [hnorm]; linarith [hψ.pos]),
      show (ringPoint (a, p.2)).arg = a from congrArg Prod.fst hc', hnorm]
    simp only [add_sub_cancel_left, ha, add_sub_cancel]
    exact (hG.isBand s).periodic_int m p.1 p.2

omit [RiemannSurface S] in
include hG hψ hη in
/-- The region that goes round holds the collar of `j` above the wave. -/
theorem collar_mem_round {p : ℝ × ℝ} (h1 : τ * Real.sin p.1 < p.2) (h0 : 0 < p.2)
    (h2 : p.2 < η) : G j p ∈ middleRegion G ψ s j u₀ w₀ δ η τ g (s, false) := by
  rw [middleRegion, if_pos rfl]
  set q : ℝ × ℝ := (w₀ - p.1, 1 - p.2) with hq
  have hn : 0 < 5 + q.2 := by simp only [hq]; linarith [hψ.lt]
  have he := exp_arg_ringPoint hn
  have hnorm : 6 - ‖ringPoint q‖ = p.2 := by
    rw [norm_ringPoint hn]; simp only [hq]; ring
  have he' : Circle.exp (w₀ - (ringPoint q).arg) = Circle.exp p.1 := by
    rw [Circle.exp_sub, he, ← Circle.exp_sub, sub_sub_cancel]
  refine ⟨ringPoint q, .inr ⟨by linarith, by linarith, ?_⟩, ?_⟩
  · rw [sinShift_eq _ (norm_pos_iff.1 (by linarith [norm_ringPoint hn])), hnorm,
      show π - w₀ + (ringPoint q).arg = π - (w₀ - (ringPoint q).arg) by ring, Real.sin_pi_sub,
      sin_eq_of_exp_eq he']
    exact h1
  · rw [sumChart_outer hψ (by rw [hnorm, abs_of_pos h0]; linarith), hnorm]
    exact Manifold.eq_of_circleExp_eq (γ := fun t => G j (t, p.2))
      (fun t => (hG.isBand j).periodic t p.2) he'

omit [RiemannSurface S] in
include hG hψ hc hε hη hg hτ0 hτ in
/-- **The regions in the middle of the bands**, away from the start of the path. -/
theorem band_mem_middleRegion_iff {c' : Fin d × Bool} {k : Fin d} {p : ℝ × ℝ} (hp : |p.2| < η)
    (hs : k = s → p.2 < 0 ∨ Circle.exp p.1 ∉ (fun x => Circle.exp (u₀ + x)) '' Icc (-δ) δ) :
    G k p ∈ middleRegion G ψ s j u₀ w₀ δ η τ g c' ↔
      (c'.1 = k ∧ if c'.2 then 0 < p.2 ∧ p.2 < τ * Real.sin p.1
        else τ * Real.sin p.1 < p.2 ∧ p.2 < 0) ∨
      c' = (s, false) ∧ k = j ∧ 0 < p.2 ∧ τ * Real.sin p.1 < p.2 := by
  have h3 := hψ.lt
  have hτ1 : τ < 1 := by linarith
  have hp1 : |p.2| < 1 := by linarith
  obtain ⟨l, _ | _⟩ := c'
  · rcases eq_or_ne l s with rfl | hl
    · constructor
      · intro h
        rw [middleRegion, if_pos rfl] at h
        rcases round_band_cases hG hψ hc hε hη hg hτ0 hτ (hp.trans hη).le h with
          ⟨rfl, h1, h2⟩ | ⟨hk, h0, h1⟩
        · refine .inl ⟨rfl, ?_⟩
          simp only [Bool.false_eq_true, if_false]
          exact ⟨h1, h2.elim id fun h2 => (hs rfl).resolve_right (not_not_intro h2)⟩
        · exact .inr ⟨rfl, hk, h0, h1⟩
      · rintro (⟨rfl, h⟩ | ⟨-, rfl, h0, h1⟩)
        · simp only [Bool.false_eq_true, if_false] at h
          exact lens_mem_round hG hψ hτ0 h.1 h.2 (abs_lt.1 hp1).1
        · exact collar_mem_round hG hψ hη h1 h0 (abs_lt.1 hp).2
    · simp [band_mem_lowerLens hG hτ0 hτ1 hl hp1, hl]
  · simp [band_mem_upperLens hG hτ0 hτ1 hp1]

/-- The middle point of the half of a band. -/
def middleSample (τ : ℝ) (c' : Fin d × Bool) : ℝ × ℝ :=
  if c'.2 then (π / 2, τ / 2) else (3 * π / 2, -(τ / 2))

omit [RiemannSurface S] in
include hG hψ hc hε hη hg hτ0 hτ in
/-- The middle points tell the regions apart. -/
theorem sample_mem_iff {c' c'' : Fin d × Bool} :
    G c''.1 (middleSample τ c'') ∈ middleRegion G ψ s j u₀ w₀ δ η τ g c' ↔ c' = c'' := by
  have h32 : Real.sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  obtain ⟨k, b⟩ := c''
  rw [band_mem_middleRegion_iff hG hψ hc hε hη hg hτ0 hτ]
  · obtain ⟨l, b'⟩ := c'
    have hτ2 : ¬ τ < τ / 2 := by linarith
    cases b <;> cases b' <;> simp [middleSample, h32, Real.sin_pi_div_two] <;> grind
  · cases b <;> simp [middleSample] <;> rw [abs_of_pos (half_pos hτ0)] <;> linarith
  · intro _
    cases b
    · exact .inl (by simp [middleSample]; linarith)
    · refine .inr ?_
      rintro ⟨x, hx, e⟩
      have h := sin_eq_of_exp_eq e
      have := sin_neg_of_start hψ (abs_le.2 hx) 0
      simp [middleSample, Real.sin_pi_div_two] at h this
      linarith

include hG hψ hc hε hη hg hslid hτ0 hτ in
/-- **The regions**, with their Euler characteristics. -/
theorem middleRegion_mem_regions (c' : Fin d × Bool) :
    middleRegion G ψ s j u₀ w₀ δ η τ g c' ∈ regions (range ∘ bandCurve G (τ, 0)) (range ∘ c) ∧
      eulerCharacteristic ↥(middleRegion G ψ s j u₀ w₀ δ η τ g c') =
        if c' = (s, false) then 0 else 1 := by
  obtain ⟨k, b⟩ := c'
  have h3 := hψ.lt
  have hπ3 := Real.pi_gt_three
  have hsinc : Continuous fun t => τ * Real.sin t := by fun_prop
  have hτb : ∀ t, |τ * Real.sin t| ≤ τ := fun t => by
    rw [abs_mul, abs_of_pos hτ0]
    exact mul_le_of_le_one_right hτ0.le (Real.abs_sin_le_one t)
  have hlens : ∀ (a : ℝ) (f₁ f₂ : ℝ → ℝ), Continuous f₁ → Continuous f₂ →
      (∀ t ∈ Icc a (a + π), f₁ t ≤ f₂ t) → (∀ t ∈ Ioo a (a + π), f₁ t < f₂ t) →
      f₁ a = f₂ a → f₁ (a + π) = f₂ (a + π) → (∀ t, |f₁ t| ≤ τ ∧ |f₂ t| ≤ τ) →
      (∀ p ∈ betweenGraphs a (a + π) f₁ f₂,
        G k p ∈ offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c)) →
      (∀ t ∈ Icc a (a + π), G k (t, f₁ t) ∉ offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c) ∧
        G k (t, f₂ t) ∉ offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c)) →
      G k '' betweenGraphs a (a + π) f₁ f₂ ∈
          regions (range ∘ bandCurve G (τ, 0)) (range ∘ c) ∧
        eulerCharacteristic ↥(G k '' betweenGraphs a (a + π) f₁ f₂) = 1 := by
    intro a f₁ f₂ hf₁ hf₂ hle hlt ha hb hbound hoff hedge
    obtain ⟨hconn, hχ⟩ := HS.euler_between hf₁ hf₂ (by linarith : a < a + π) hlt
    set O : Set (ℝ × ℝ) := Ioo (a - 1) (a + π + 1) ×ˢ Ioo (-1) 1
    have hO : ∀ q ∈ O, |q.2| < 1 := fun q hq => abs_lt.2 hq.2
    have hK : IsCompact ((Icc a (a + π) ×ˢ Icc (-τ) τ) ∩
        {q : ℝ × ℝ | f₁ q.1 ≤ q.2 ∧ q.2 ≤ f₂ q.1}) :=
      (isCompact_Icc.prod isCompact_Icc).inter_right
        ((isClosed_le (hf₁.comp continuous_fst) continuous_snd).inter
          (isClosed_le continuous_snd (hf₂.comp continuous_fst)))
    have hm : a + π / 2 ∈ Ioo a (a + π) := ⟨by linarith, by linarith⟩
    obtain ⟨hreg, hχ'⟩ := HS.mem_regions_image (F := G k) (O := O)
      (a := range ∘ bandCurve G (τ, 0)) (b := range ∘ c)
      (hG.isBand k).contMDiff.continuous.continuousOn
      ((hG.isBand k).injOn hO fun p hp q hq => by
        rw [abs_lt]; constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2])
      (fun U hU hUO => (hG.isBand k).isOpen_image hU fun q hq => hO q (hUO hq))
      (isOpen_betweenGraphs hf₁ hf₂)
      ⟨(a + π / 2, (f₁ (a + π / 2) + f₂ (a + π / 2)) / 2), hm,
        by simp only; linarith [hlt _ hm], by simp only; linarith [hlt _ hm]⟩
      hconn hK
      (fun q hq => ⟨⟨Ioo_subset_Icc_self hq.1, by linarith [(abs_le.1 (hbound q.1).1).1, hq.2.1],
        by linarith [(abs_le.1 (hbound q.1).2).2, hq.2.2]⟩, hq.2.1.le, hq.2.2.le⟩)
      (fun q hq => ⟨⟨by linarith [hq.1.1.1], by linarith [hq.1.1.2]⟩, by linarith [hq.1.2.1],
        by linarith [hq.1.2.2]⟩)
      hoff fun q hq hn hoffq => by
        obtain ⟨⟨h1, -⟩, h2, h4⟩ := hq
        rcases eq_or_lt_of_le h2 with e | e
        · exact (hedge q.1 h1).1 (by rwa [e])
        rcases eq_or_lt_of_le h4 with e' | e'
        · exact (hedge q.1 h1).2 (by rwa [← e'])
        refine hn ⟨⟨lt_of_le_of_ne h1.1 fun e'' => ?_, lt_of_le_of_ne h1.2 fun e'' => ?_⟩, e, e'⟩
        · rw [← e''] at e e'; linarith
        · rw [e''] at e e'; linarith
    exact ⟨hreg, hχ'.trans hχ⟩
  have hwave : ∀ t, G k (t, τ * Real.sin t) ∉
      offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c) := fun t h =>
    h (.inl ((mem_wave_iff hG hτ0 (by linarith) (p := (t, τ * Real.sin t))
      ((hτb t).trans_lt (by linarith))).2 rfl))
  cases b
  · rcases eq_or_ne k s with rfl | hk
    · rw [middleRegion, if_pos rfl, if_pos rfl]
      exact roundRegion_mem_regions hG hψ hc hε hη hg hslid hτ0 hτ
    rw [middleRegion, if_neg hk, if_neg (by simp [hk]), show (2 : ℝ) * π = π + π by ring]
    refine hlens π _ _ hsinc continuous_const (fun t ht => ?_) (fun t ht => ?_) (by simp)
      (by rw [Real.sin_add_pi]; simp) (fun t => ⟨hτb t, by simpa using hτ0.le⟩) (fun p hp => ?_)
      fun t _ => ⟨hwave t, fun h => h (.inr
        (core_mem_circleSet hG hψ hc hε fun e => absurd e hk))⟩
    · refine mul_nonpos_of_nonneg_of_nonpos hτ0.le ?_
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1])
    · refine mul_neg_of_pos_of_neg hτ0 ?_
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2]) (by linarith [ht.1])
    · exact band_mem_offCurves hG hψ hc hε hη hτ0 hτ
        (abs_lt.2 ⟨by linarith [(abs_le.1 (hτb p.1)).1, hp.2.1], by linarith [hp.2.2, hψ.pos]⟩)
        hp.2.2.ne hp.2.1.ne' (fun _ => hp.2.2.trans hc.pos.2) fun _ => .inl hp.2.2
  · have h := hlens 0 (fun _ => 0) _ continuous_const hsinc
      (fun t ht => mul_nonneg hτ0.le
        (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])))
      (fun t ht => mul_pos hτ0 (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2]))) (by simp)
      (by simp) (fun t => ⟨by simpa using hτ0.le, hτb t⟩) (fun p hp => ?_)
      fun t ht => ⟨fun h => h (.inr (core_mem_circleSet hG hψ hc hε fun _ =>
        Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2]))), hwave t⟩
    · rw [zero_add] at h
      rw [if_neg (by simp)]
      exact h
    · have hs0 := Real.sin_pos_of_pos_of_lt_pi hp.1.1 (by linarith [hp.1.2])
      exact band_mem_offCurves hG hψ hc hε hη hτ0 hτ
        (abs_lt.2 ⟨by linarith [hp.2.1, hψ.pos], by linarith [(abs_le.1 (hτb p.1)).2, hp.2.2]⟩)
        hp.2.1.ne' hp.2.2.ne (fun _ => by linarith [(abs_le.1 (hτb p.1)).2, hp.2.2])
        fun _ => .inr hs0.le

omit [RiemannSurface S] in
include hG hψ hc hε hη hg hτ0 hτ in
/-- The regions are different. -/
theorem middleRegion_injective : Injective (middleRegion G ψ s j u₀ w₀ δ η τ g) := fun c' _ h =>
  (sample_mem_iff hG hψ hc hε hη hg hτ0 hτ).1
    (h.symm ▸ (sample_mem_iff hG hψ hc hε hη hg hτ0 hτ (c' := c') (c'' := c')).2 rfl) |>.symm

/-- The boxes that the regions are cut from by the waves. -/
def middleBox (G : Fin d → ℝ × ℝ → S) (ψ : ℝ × ℝ → S) (s j : Fin d) (u₀ w₀ δ η τ : ℝ)
    (g : ℝ → ℝ) : Fin d × Bool → Set S
  | (k, true) => if k = j then ∅ else G k '' {p | 0 < Real.sin p.1 ∧ 0 < p.2 ∧ p.2 < δ}
  | (k, false) => G k '' {p | Real.sin p.1 < 0 ∧ -δ < p.2 ∧ p.2 < 0} ∪
    if k = s then middleRegion G ψ s j u₀ w₀ δ η τ g (s, false) ∪ G j '' {p | 0 < p.2 ∧ p.2 < η}
    else ∅

omit [RiemannSurface S] in
include hψ in
/-- The points of the boxes: of the bands or of the region that goes round. -/
theorem mem_middleBox_cases {c' : Fin d × Bool} {x : S}
    (h : x ∈ middleBox G ψ s j u₀ w₀ δ η τ g c') :
    (∃ p : ℝ × ℝ, G c'.1 p = x ∧ |p.2| < δ ∧
        if c'.2 then c'.1 ≠ j ∧ 0 < Real.sin p.1 ∧ 0 < p.2 else Real.sin p.1 < 0 ∧ p.2 < 0) ∨
      c' = (s, false) ∧ (x ∈ middleRegion G ψ s j u₀ w₀ δ η τ g (s, false) ∨
        ∃ p : ℝ × ℝ, G j p = x ∧ |p.2| < η ∧ 0 < p.2) := by
  have hδ := hψ.pos
  obtain ⟨k, _ | _⟩ := c'
  · rcases h with ⟨p, ⟨h1, h2, h3⟩, e⟩ | h
    · exact .inl ⟨p, e, abs_lt.2 ⟨h2, by linarith⟩, by simp [h1, h3]⟩
    by_cases hk : k = s
    · rw [if_pos hk] at h
      rcases h with h | ⟨p, ⟨h1, h2⟩, e⟩
      · exact .inr ⟨by rw [hk], .inl h⟩
      · exact .inr ⟨by rw [hk], .inr ⟨p, e, abs_lt.2 ⟨by linarith, h2⟩, h1⟩⟩
    · rw [if_neg hk] at h
      exact h.elim
  · simp only [middleBox] at h
    split_ifs at h with hk
    · exact h.elim
    obtain ⟨p, ⟨h1, h2, h3⟩, e⟩ := h
    exact .inl ⟨p, e, abs_lt.2 ⟨by linarith, h3⟩, by simp [hk, h1, h2]⟩

omit [RiemannSurface S] in
include hG hψ hc hε hη hg hτ0 hτ in
/-- The boxes are disjoint. -/
theorem middleBox_eq {c' c'' : Fin d × Bool} {x : S}
    (h : x ∈ middleBox G ψ s j u₀ w₀ δ η τ g c')
    (h' : x ∈ middleBox G ψ s j u₀ w₀ δ η τ g c'') : c' = c'' := by
  have h3 := hψ.lt
  have key : ∀ {a : Fin d × Bool} {p : ℝ × ℝ}, |p.2| < δ →
      (if a.2 then a.1 ≠ j ∧ 0 < Real.sin p.1 ∧ 0 < p.2 else Real.sin p.1 < 0 ∧ p.2 < 0) →
      (G a.1 p ∈ middleRegion G ψ s j u₀ w₀ δ η τ g (s, false) ∨
        ∃ q : ℝ × ℝ, G j q = G a.1 p ∧ |q.2| < η ∧ 0 < q.2) → a = (s, false) := by
    rintro ⟨k, b⟩ p hp hb hmem
    simp only at hb hmem
    rcases hmem with h | ⟨q, e, hq, hq0⟩
    · rw [middleRegion, if_pos rfl] at h
      rcases round_band_cases hG hψ hc hε hη hg hτ0 hτ hp.le h with ⟨rfl, -, h2⟩ | ⟨rfl, h2, -⟩
      · cases b
        · rfl
        · simp only [if_true] at hb
          rcases h2 with h2 | ⟨x, hx, e⟩
          · linarith [hb.2.2]
          · have := sin_neg_of_start hψ (abs_le.2 hx) 0
            rw [Int.cast_zero, zero_mul, add_zero, sin_eq_of_exp_eq e] at this
            linarith [hb.2.1]
      · cases b
        · simp only [Bool.false_eq_true, if_false] at hb
          linarith [hb.2]
        · simp only [if_true] at hb
          exact absurd rfl hb.1
    · obtain rfl := hG.eq_of_apply_eq j k q p (by linarith) (by linarith) e
      obtain ⟨h2, -⟩ := (hG.isBand j).injective q p (by linarith) (by linarith) e
      cases b
      · simp only [Bool.false_eq_true, if_false] at hb
        linarith [hb.2]
      · simp only [if_true] at hb
        exact absurd rfl hb.1
  rcases mem_middleBox_cases hψ h with ⟨p, rfl, hp, hb⟩ | ⟨rfl, hr⟩
  · rcases mem_middleBox_cases hψ h' with ⟨q, e, hq, hb'⟩ | ⟨rfl, hr⟩
    · obtain rfl' := hG.eq_of_apply_eq c''.1 c'.1 q p (by linarith) (by linarith) e
      obtain ⟨h2, -⟩ := (hG.isBand c''.1).injective q p (by linarith) (by linarith) (rfl' ▸ e)
      refine Prod.ext rfl'.symm ?_
      generalize c'.2 = b at hb
      generalize c''.2 = b' at hb'
      cases b <;> cases b' <;> simp_all <;> linarith
    · exact key hp hb hr
  · rcases mem_middleBox_cases hψ h' with ⟨q, rfl, hq, hb'⟩ | ⟨rfl, -⟩
    · exact (key hq hb' hr).symm
    · rfl

include hG hψ hc hε hη hg hslid hτ0 hτ in
/-- The boxes are open. -/
theorem isOpen_middleBox (ho : IsOpen (offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c)))
    (c' : Fin d × Bool) :
    IsOpen (middleBox G ψ s j u₀ w₀ δ η τ g c') := by
  have h3 := hψ.lt
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hopen : ∀ k (U : Set (ℝ × ℝ)), IsOpen U → (∀ p ∈ U, |p.2| < 1) → IsOpen (G k '' U) :=
    fun k U hU hs => (hG.isBand k).isOpen_image hU hs
  have hs : Continuous fun p : ℝ × ℝ => Real.sin p.1 := by fun_prop
  obtain ⟨k, _ | _⟩ := c' <;> simp only [middleBox]
  · refine (hopen k _ ?_ fun p hp => abs_lt.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩).union ?_
    · exact (isOpen_lt hs continuous_const).inter ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
    split_ifs
    · refine IsOpen.union ?_ (hopen j _ ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)) fun p hp => abs_lt.2
          ⟨by linarith [hp.1], by linarith [hp.2]⟩)
      obtain ⟨_, -, he⟩ := (middleRegion_mem_regions hG hψ hc hε hη hg hslid hτ0 hτ (s, false)).1
      rw [← he]
      exact ho.connectedComponentIn
    · exact isOpen_empty
  · split_ifs
    · exact isOpen_empty
    · exact hopen k _ ((isOpen_lt continuous_const hs).inter ((isOpen_lt continuous_const
        continuous_snd).inter (isOpen_lt continuous_snd continuous_const))) fun p hp =>
          abs_lt.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩

omit [RiemannSurface S] in
include hG hψ hc hε hη hτ0 hτ in
/-- A function constant on the regions has one value on the part of a box outside the regions. -/
theorem exists_boxValue {f : S → ℤ}
    (hf : ∀ x ∈ offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c),
      ∀ y ∈ connectedComponentIn (offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c)) x,
        f y = f x) :
    ∃ e : Fin d × Bool → ℤ, ∀ c', ∀ y ∈ middleBox G ψ s j u₀ w₀ δ η τ g c',
      y ∈ offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c) →
      (∀ a, y ∉ middleRegion G ψ s j u₀ w₀ δ η τ g a) → f y = e c' := by
  have h3 := hψ.lt
  have hπ := Real.pi_pos
  set Off := offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c)
  -- the outer parts of the boxes
  set outer : Fin d × Bool → Set (ℝ × ℝ) := fun c' =>
    if c'.2 then betweenGraphs 0 π (fun t => τ * Real.sin t) fun _ => δ
    else betweenGraphs π (2 * π) (fun _ => -δ) fun t => τ * Real.sin t
  set e : Fin d × Bool → ℤ := fun c' =>
    f (G c'.1 (if c'.2 then (π / 2, (τ + δ) / 2) else (3 * π / 2, -((τ + δ) / 2))))
  have hsinb : ∀ t, |τ * Real.sin t| ≤ τ := fun t => by
    rw [abs_mul, abs_of_pos hτ0]
    exact mul_le_of_le_one_right hτ0.le (Real.abs_sin_le_one t)
  have hconst : ∀ c' : Fin d × Bool, (c'.2 = true → c'.1 ≠ j) → ∀ p ∈ outer c',
      f (G c'.1 p) = e c' := by
    rintro ⟨k, b⟩ hkj p hp
    have h32 : Real.sin (3 * π / 2) = -1 := by
      rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    have hτδ : τ < δ := hτ.trans hη
    cases b <;> simp only [outer, Bool.false_eq_true, if_false, if_true] at hp
    · obtain ⟨hpre, -⟩ := HS.euler_between (f := fun _ => -δ) (g := fun t => τ * Real.sin t)
        continuous_const (by fun_prop) (by linarith : π < 2 * π) fun t _ => by
          linarith [(abs_le.1 (hsinb t)).1]
      have hoff : G k '' betweenGraphs π (2 * π) (fun _ => -δ) (fun t => τ * Real.sin t) ⊆ Off := by
        rintro _ ⟨q, ⟨hq, hlo, hup⟩, rfl⟩
        have hs0 : Real.sin q.1 < 0 := by
          rw [← Real.sin_sub_two_pi]
          exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hq.2]) (by linarith [hq.1])
        have hq0 : q.2 < 0 := hup.trans (mul_neg_of_pos_of_neg hτ0 hs0)
        exact band_mem_offCurves hG hψ hc hε hη hτ0 hτ
          (abs_lt.2 ⟨hlo, by linarith [hψ.pos]⟩) hq0.ne hup.ne
          (fun _ => by linarith [hc.pos.2]) fun _ => .inl hq0
      have hm : (3 * π / 2, -((τ + δ) / 2)) ∈
          betweenGraphs π (2 * π) (fun _ => -δ) fun t => τ * Real.sin t :=
        ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith,
          by simp only [h32]; linarith⟩
      exact hf _ (hoff (mem_image_of_mem _ hm)) _ ((hpre.image _
        (hG.isBand k).contMDiff.continuous.continuousOn).subset_connectedComponentIn
          (mem_image_of_mem _ hm) hoff (mem_image_of_mem _ hp))
    · obtain ⟨hpre, -⟩ := HS.euler_between (f := fun t => τ * Real.sin t) (g := fun _ => δ)
        (by fun_prop) continuous_const hπ fun t _ => by linarith [(abs_le.1 (hsinb t)).2]
      have hoff : G k '' betweenGraphs 0 π (fun t => τ * Real.sin t) (fun _ => δ) ⊆ Off := by
        rintro _ ⟨q, ⟨hq, hlo, hup⟩, rfl⟩
        have hs0 := Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2
        have hq0 : 0 < q.2 := (mul_pos hτ0 hs0).trans hlo
        exact band_mem_offCurves hG hψ hc hε hη hτ0 hτ
          (abs_lt.2 ⟨by linarith, hup⟩) hq0.ne' hlo.ne'
          (fun e => absurd e (hkj rfl)) fun _ => .inr hs0.le
      have hm : (π / 2, (τ + δ) / 2) ∈
          betweenGraphs 0 π (fun t => τ * Real.sin t) fun _ => δ :=
        ⟨⟨by simp only; linarith, by simp only; linarith⟩,
          by simp only [Real.sin_pi_div_two]; linarith, by simp only; linarith⟩
      exact hf _ (hoff (mem_image_of_mem _ hm)) _ ((hpre.image _
        (hG.isBand k).contMDiff.continuous.continuousOn).subset_connectedComponentIn
          (mem_image_of_mem _ hm) hoff (mem_image_of_mem _ hp))
  -- in a box off the regions lies its outer part
  refine ⟨e, ?_⟩
  intro c' y hy hyo hyR
  rcases mem_middleBox_cases hψ hy with ⟨p, rfl, hp, hb⟩ | ⟨-, h | ⟨p, rfl, hp, h0⟩⟩
  · have hp1 : |p.2| < 1 := by linarith
    have hne : p.2 ≠ τ * Real.sin p.1 := fun h =>
      hyo (.inl ((mem_wave_iff hG hτ0 (by linarith) hp1).2 h))
    obtain ⟨k, _ | _⟩ := c' <;> simp only [Bool.false_eq_true, if_false, if_true] at hb
    · obtain ⟨m, hm⟩ := exists_shift_neg hb.1
      have hlt : p.2 < τ * Real.sin p.1 := by
        rcases lt_or_gt_of_ne hne with h | h
        · exact h
        rcases eq_or_ne k s with rfl | hks
        · exact absurd (lens_mem_round hG hψ hτ0 h hb.2 (abs_lt.1 hp1).1) (hyR _)
        · exact absurd ((band_mem_lowerLens hG hτ0 (by linarith) hks hp1).2 ⟨rfl, h, hb.2⟩)
            (hyR _)
      rw [← (hG.isBand k).periodic_int m p.1 p.2]
      exact hconst (k, false) (by simp) _
        ⟨hm, (abs_lt.1 hp).1, by simpa [Real.sin_add_int_mul_two_pi] using hlt⟩
    · obtain ⟨m, hm⟩ := exists_shift_pos hb.2.1
      have hlt : τ * Real.sin p.1 < p.2 := by
        rcases lt_or_gt_of_ne hne with h | h
        · exact absurd ((band_mem_upperLens hG hτ0 (by linarith) hp1).2 ⟨rfl, hb.2.2, h⟩)
            (hyR _)
        · exact h
      rw [← (hG.isBand k).periodic_int m p.1 p.2]
      exact hconst (k, true) (fun _ => hb.1) _
        ⟨hm, by simpa [Real.sin_add_int_mul_two_pi] using hlt, (abs_lt.1 hp).2⟩
  · exact absurd h (hyR _)
  · rcases lt_trichotomy p.2 (τ * Real.sin p.1) with h | h | h
    · exact absurd ((band_mem_upperLens hG hτ0 (by linarith) (by linarith)).2 ⟨rfl, h0, h⟩)
        (hyR _)
    · exact absurd (.inl ((mem_wave_iff hG hτ0 (by linarith) (by linarith)).2 h)) hyo
    · exact absurd (collar_mem_round hG hψ hη h h0 (abs_lt.1 hp).2) (hyR _)

omit [RiemannSurface S] in
include hG hψ hc hε hη hτ0 hτ in
/-- Off the band sum and the boxes is off the waves and the regions. -/
theorem mem_offCurves_of_notMem_middleBox {y : S} (hy : y ∉ circleSet c)
    (hb : ∀ c', y ∉ middleBox G ψ s j u₀ w₀ δ η τ g c') :
    y ∈ offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c) ∧
      ∀ a, y ∉ middleRegion G ψ s j u₀ w₀ δ η τ g a := by
  have h3 := hψ.lt
  set Off := offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c)
  have hsinb : ∀ t, |τ * Real.sin t| ≤ τ := fun t => by
    rw [abs_mul, abs_of_pos hτ0]
    exact mul_le_of_le_one_right hτ0.le (Real.abs_sin_le_one t)
  have hreg : ∀ a, middleRegion G ψ s j u₀ w₀ δ η τ g a ⊆
      ⋃ c', middleBox G ψ s j u₀ w₀ δ η τ g c' := by
    rintro ⟨k, _ | _⟩ y hy <;> rw [mem_iUnion]
    · rcases eq_or_ne k s with rfl | hk
      · exact ⟨(k, false), .inr (by rw [if_pos rfl]; exact .inl hy)⟩
      rw [middleRegion, if_neg hk] at hy
      obtain ⟨q, ⟨hq, hlo, hup⟩, rfl⟩ := hy
      refine ⟨(k, false), .inl ⟨q, ⟨?_, ?_, hup⟩, rfl⟩⟩
      · by_contra h
        exact (hlo.trans hup).not_ge (mul_nonneg hτ0.le (not_lt.1 h))
      · linarith [(abs_le.1 (hsinb q.1)).1, hlo]
    · obtain ⟨q, ⟨hq, hlo, hup⟩, rfl⟩ := hy
      have hs0 := Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2
      have hqη : q.2 < η := by linarith [(abs_le.1 (hsinb q.1)).2, hup]
      rcases eq_or_ne k j with rfl | hk
      · exact ⟨(s, false), .inr (by rw [if_pos rfl]; exact .inr ⟨q, ⟨hlo, hqη⟩, rfl⟩)⟩
      · exact ⟨(k, true), by
          simp only [middleBox, if_neg hk]; exact ⟨q, ⟨hs0, hlo, by linarith⟩, rfl⟩⟩
  have hwave : ∀ y ∈ (circleSet c)ᶜ, y ∉ Off → y ∈ ⋃ c', middleBox G ψ s j u₀ w₀ δ η τ g c' := by
    intro y hy hyo
    have hy' : y ∈ circleSet (bandCurve G (τ, 0)) :=
      (not_not.1 hyo).resolve_right hy
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy'
    rw [hG.range_bandCurve] at hk
    obtain ⟨t, rfl⟩ := hk
    simp only at hy ⊢
    have hw' : Isotopy.wave (τ, (0 : ℝ)) t = τ * Real.sin t := by simp [Isotopy.wave]
    rw [hw'] at hy ⊢
    rw [mem_iUnion]
    have hb := abs_le.1 (hsinb t)
    rcases lt_trichotomy (Real.sin t) 0 with h | h | h
    · exact ⟨(k, false), .inl ⟨(t, τ * Real.sin t),
        ⟨h, by simp only; linarith, mul_neg_of_pos_of_neg hτ0 h⟩, rfl⟩⟩
    · refine absurd ?_ hy
      rw [h, mul_zero]
      exact core_mem_circleSet hG hψ hc hε fun _ => h.ge
    · rcases eq_or_ne k j with rfl | hk
      · exact ⟨(s, false), .inr (by
          rw [if_pos rfl]
          exact .inr ⟨(t, τ * Real.sin t), ⟨mul_pos hτ0 h, by simp only; linarith⟩, rfl⟩)⟩
      · exact ⟨(k, true), by
          simp only [middleBox, if_neg hk]
          exact ⟨(t, τ * Real.sin t), ⟨h, mul_pos hτ0 h, by simp only; linarith⟩, rfl⟩⟩
  have hnb : y ∉ ⋃ c', middleBox G ψ s j u₀ w₀ δ η τ g c' := by simpa using hb
  exact ⟨by_contra fun hn => hnb (hwave y hy hn), fun a ha => hnb (hreg a ha)⟩

omit [RiemannSurface S] in
include hG hψ hc hε hη hg hτ0 hτ in
/-- The regions miss what the bands and the path avoid. -/
theorem notMem_middleRegion (hψK : Disjoint (pathRect ψ δ 1) K) {w : S} (hw : w ∈ K) :
    ∀ a, w ∉ middleRegion G ψ s j u₀ w₀ δ η τ g a := by
  have h3 := hψ.lt
  have hsinb : ∀ t, |τ * Real.sin t| ≤ τ := fun t => by
    rw [abs_mul, abs_of_pos hτ0]
    exact mul_le_of_le_one_right hτ0.le (Real.abs_sin_le_one t)
  have hb : ∀ k (q : ℝ × ℝ), |q.2| < 1 → G k q ≠ w := fun k q hq e =>
    hG.notMem k q hq (e.symm ▸ hw)
  rintro ⟨k, _ | _⟩ h
  · simp only [middleRegion] at h
    split_ifs at h with hk
    · obtain ⟨z, hz, e⟩ := h
      exact sumChart_notMem hψ hG hψK (waveRegion_subset hψ hc hε hη hg hτ0 hτ hz) (e ▸ hw)
    · obtain ⟨q, ⟨-, hlo, hup⟩, e⟩ := h
      exact hb k q (abs_lt.2 ⟨by linarith [(abs_le.1 (hsinb q.1)).1, hlo],
        by linarith [hup]⟩) e
  · obtain ⟨q, ⟨-, hlo, hup⟩, e⟩ := h
    exact hb k q (abs_lt.2 ⟨by linarith [hlo],
      by linarith [(abs_le.1 (hsinb q.1)).2, hup]⟩) e

include hG hψ hc hε hη hg hslid hτ0 hτ in
/-- **No further region without a marked point**: when the marked points meet every component off
the band sum, a function constant on the regions that vanishes at them is zero off the regions of
the bands. -/
theorem eq_zero_of_notMem_middleRegion
    (ho : IsOpen (offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c))) {f : S → ℤ}
    (hf : ∀ x ∈ offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c),
      ∀ y ∈ connectedComponentIn (offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c)) x, f y = f x)
    (hwψ : Disjoint (pathRect ψ δ 1) K)
    (hK : ∀ x ∉ circleSet c, ∃ w ∈ K, f w = 0 ∧ w ∈ connectedComponentIn (circleSet c)ᶜ x)
    {x : S} (hx : x ∈ offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c))
    (hxR : ∀ c', x ∉ middleRegion G ψ s j u₀ w₀ δ η τ g c') : f x = 0 := by
  classical
  have h3 := hψ.lt
  set Off := offCurves (range ∘ bandCurve G (τ, 0)) (range ∘ c)
  obtain ⟨e, hbox⟩ := exists_boxValue hG hψ hc hε hη hτ0 hτ hf (g := g)
  have hsinb : ∀ t, |τ * Real.sin t| ≤ τ := fun t => by
    rw [abs_mul, abs_of_pos hτ0]
    exact mul_le_of_le_one_right hτ0.le (Real.abs_sin_le_one t)
  set E : S → ℤ := fun y => if h : ∃ c', y ∈ middleBox G ψ s j u₀ w₀ δ η τ g c' then e h.choose
    else f y
  have hEbox : ∀ c' y, y ∈ middleBox G ψ s j u₀ w₀ δ η τ g c' → E y = e c' := fun c' y hy => by
    have h : ∃ c', y ∈ middleBox G ψ s j u₀ w₀ δ η τ g c' := ⟨c', hy⟩
    simp only [E, dif_pos h, middleBox_eq hG hψ hc hε hη hg hτ0 hτ h.choose_spec hy]
  have hEoff : ∀ y ∈ Off, (∀ a, y ∉ middleRegion G ψ s j u₀ w₀ δ η τ g a) → E y = f y :=
    fun y hy hyR => by
      by_cases h : ∃ c', y ∈ middleBox G ψ s j u₀ w₀ δ η τ g c'
      · obtain ⟨c', hc'⟩ := h
        rw [hEbox c' y hc', hbox c' y hc' hy hyR]
      · exact dif_neg h
  have hE : ∀ y ∈ (circleSet c)ᶜ, ∀ᶠ z in 𝓝 y, E z = E y := by
    intro y hy
    by_cases h : ∃ c', y ∈ middleBox G ψ s j u₀ w₀ δ η τ g c'
    · obtain ⟨c', hc'⟩ := h
      filter_upwards [(isOpen_middleBox hG hψ hc hε hη hg hslid hτ0 hτ ho c').mem_nhds hc']
        with z hz
      rw [hEbox c' z hz, hEbox c' y hc']
    obtain ⟨hyo, hyR⟩ := mem_offCurves_of_notMem_middleBox hG hψ hc hε hη hτ0 hτ hy
      (g := g) (not_exists.1 h)
    have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
    filter_upwards [(ho.connectedComponentIn (x := y)).mem_nhds
      (mem_connectedComponentIn hyo)] with z hz
    have hzR : ∀ a, z ∉ middleRegion G ψ s j u₀ w₀ δ η τ g a := fun a ha => by
      obtain ⟨r, -, hr⟩ := (middleRegion_mem_regions hG hψ hc hε hη hg hslid hτ0 hτ a).1
      rw [← hr] at ha
      refine hyR a ?_
      rw [← hr, connectedComponentIn_eq ha, ← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn hyo
    rw [hEoff z (connectedComponentIn_subset _ _ hz) hzR, hEoff y hyo hyR, hf y hyo z hz]
  have hxc : x ∉ circleSet c := fun h => hx (.inr h)
  obtain ⟨w, hw, hf0, hwcomp⟩ := hK x hxc
  have hwc : w ∉ circleSet c := connectedComponentIn_subset _ _ hwcomp
  have hwR := notMem_middleRegion hG hψ hc hε hη hg hτ0 hτ hwψ hw
  have hwoff : w ∈ Off := by
    rintro (h | h)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      rw [comp_apply, hG.range_bandCurve] at hk
      obtain ⟨t, e⟩ := hk
      refine hG.notMem k (t, Isotopy.wave (τ, 0) t) ?_ (by simp only at e; rw [e]; exact hw)
      simp only [Isotopy.wave, zero_mul, add_zero]
      linarith [hsinb t]
    · exact hwc h
  have : PreconnectedSpace ↥(connectedComponentIn (circleSet c)ᶜ x) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
  have hlc : IsLocallyConstant fun z : ↥(connectedComponentIn (circleSet c)ᶜ x) => E z :=
    IsLocallyConstant.iff_eventually_eq _ |>.2 fun z =>
      continuous_subtype_val.continuousAt.eventually (hE z (connectedComponentIn_subset _ _ z.2))
  have heq := hlc.apply_eq_of_preconnectedSpace ⟨x, mem_connectedComponentIn hxc⟩ ⟨w, hwcomp⟩
  rwa [hEoff x hx hxR, hEoff w hwoff hwR, hf0] at heq

end Surface

end FloerTheory.BorderedUniqueness.Lower

end
