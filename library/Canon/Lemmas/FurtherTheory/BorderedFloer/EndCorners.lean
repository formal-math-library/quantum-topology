/-
The corners of a region at the ends of the arcs of a bordered diagram.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.BorderedFloer.DomainFiniteness

/-!
# Corners at the ends of arcs

The ends of the arcs of a bordered diagram and the ray of the basepoint cut the chart at the
puncture into sectors.  A region has a corner on a side of the end of an arc if it lies near the end
on this side, which can be read in the middle of the sector there.

## Main results

* `FurtherTheory.eulerMeasure_indicator`: the Euler measure of a region of two families of curves.
* `FurtherTheory.ncard_endCorners`: the number of the corners of a region at the ends of the arcs.
-/

open Set Filter BorderedFloer FloerAnalysis
open scoped Topology Real

namespace FurtherTheory

/-- The Euler measure of one region is its Euler characteristic less a quarter of its corners. -/
theorem eulerMeasure_indicator {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Set S}
    {R : Set S} (hR : R ∈ regions a b) : eulerMeasure a b (R.indicator 1) =
      (AlgebraicTopology.eulerCharacteristic ↥R : ℚ) - (cornerCount a b R : ℚ) / 4 := by
  classical
  have hval : ∀ T ∈ regions a b, regionValue (R.indicator 1) T = if T = R then 1 else 0 := by
    obtain ⟨y, -, rfl⟩ := hR
    rintro _ ⟨z, hz, rfl⟩
    have hne : (connectedComponentIn (offCurves a b) z).Nonempty := ⟨z, mem_connectedComponentIn hz⟩
    rw [regionValue, dif_pos hne, indicator_apply]
    refine if_congr ⟨fun h => ?_, fun h => h ▸ hne.some_mem⟩ rfl rfl
    exact (connectedComponentIn_eq hne.some_mem).trans (connectedComponentIn_eq h).symm
  rw [eulerMeasure, finsum_eq_single _ R]
  · simp [hR, hval R hR]
  · intro T hne
    rw [finsum_eq_if]
    split_ifs with hT
    · simp [hval T hT, hne]
    · rfl

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-! The point `p j` lies in the middle of the sector `j`, in clockwise order. -/

variable {p : Fin (4 * k + 1) → H.Surface} (hp : ∀ j, p j = H.endChart.symm
  ((1 / 2 : ℂ) * Complex.exp (((((if h : (j : ℕ) = 0 then 0 else H.angle ⟨j - 1, by omega⟩) +
    if h : (j : ℕ) = 4 * k then -(2 * π) else H.angle ⟨j, by omega⟩) / 2 : ℝ) : ℂ) * Complex.I)))
include hp

/-- The sectors are preconnected, off the curves, and bounded by the ends of arcs beside them. -/
theorem exists_sector (j : Fin (4 * k + 1)) : ∃ lo hi : ℝ, lo < hi ∧
    p j ∈ DomainFiniteness.sector H (Ioo lo hi) ∧
    IsPreconnected (DomainFiniteness.sector H (Ioo lo hi)) ∧
    DomainFiniteness.sector H (Ioo lo hi) ⊆ (H.alphaSet ∪ H.betaSet)ᶜ ∧
    (∀ q : Fin (4 * k), q.castSucc = j → lo = H.angle q) ∧
    ∀ q : Fin (4 * k), q.succ = j → hi = H.angle q := by
  obtain ⟨hanti, hIoo⟩ := H.angle_spec
  set lo : ℝ := if h : (j : ℕ) = 4 * k then -(2 * π) else H.angle ⟨j, by omega⟩ with hlo
  set hi : ℝ := if h : (j : ℕ) = 0 then 0 else H.angle ⟨j - 1, by omega⟩ with hhi
  have hlt : -(2 * π) ≤ lo ∧ lo < hi ∧ hi ≤ 0 := by
    rw [hlo, hhi]
    split_ifs with h1 h2 h2
    · exact ⟨le_rfl, neg_lt_zero.2 (by positivity), le_rfl⟩
    · exact ⟨le_rfl, (hIoo _).1, (hIoo _).2.le⟩
    · exact ⟨(hIoo _).1.le, (hIoo _).2, le_rfl⟩
    · exact ⟨(hIoo _).1.le, hanti (Fin.mk_lt_mk.2 (by omega)), (hIoo _).2.le⟩
  obtain ⟨hc, hoff⟩ := DomainFiniteness.sector_spec H (isPreconnected_Ioo (a := lo) (b := hi))
    (fun t ht => ⟨hlt.1.trans ht.1.le, ht.2.le.trans hlt.2.2⟩) (by
      rintro q ⟨h1, h2⟩
      by_cases h : (j : ℕ) ≤ q
      · rw [hlo, dif_neg (by omega)] at h1
        exact (hanti.lt_iff_gt.1 h1).not_ge h
      · rw [hhi, dif_neg (by omega)] at h2
        have := Fin.lt_def.1 (hanti.lt_iff_gt.1 h2)
        simp only at this
        omega)
  refine ⟨lo, hi, hlt.2.1, ⟨(1 / 2, (hi + lo) / 2), ⟨by norm_num, ?_⟩, ?_⟩, hc, hoff, ?_, ?_⟩
  · constructor <;> linarith [hlt.2.1]
  · rw [hp, ← hlo, ← hhi]
    norm_num
  · rintro q rfl
    exact dif_neg q.2.ne
  · rintro q rfl
    exact dif_neg q.val.succ_ne_zero

/-- Some region lies on both sides of ends of arcs. -/
theorem exists_region (hk : k ≠ 0) :
    ∃ R ∈ regions (fun _ : Fin 1 => H.alphaSet) fun _ : Fin 1 => H.betaSet,
      0 < ∑ q : Fin (4 * k), R.indicator (1 : H.Surface → ℤ) (p q.castSucc) ∧
        0 < ∑ q : Fin (4 * k), R.indicator (1 : H.Surface → ℤ) (p q.succ) := by
  obtain ⟨lo, hi, -, hj, -, hoff, -⟩ := exists_sector hp ⟨1, by omega⟩
  have h : p ⟨1, by omega⟩ ∈ offCurves (fun _ : Fin 1 => H.alphaSet) fun _ => H.betaSet := by
    simpa only [offCurves, curveUnion, iUnion_const] using hoff hj
  have h1 := mem_connectedComponentIn h
  have h0 : ∀ R : Set H.Surface, ∀ a, 0 ≤ R.indicator (1 : H.Surface → ℤ) a := fun R =>
    indicator_nonneg fun _ _ => zero_le_one
  exact ⟨_, ⟨_, h, rfl⟩,
    Finset.sum_pos' (fun _ _ => h0 _ _) ⟨⟨1, by omega⟩, Finset.mem_univ _, by simp [indicator, h1]⟩,
    Finset.sum_pos' (fun _ _ => h0 _ _) ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [indicator, h1]⟩⟩

/-- The corners of a region at the ends of the arcs are the pairs of an end and a sector beside it
with its middle in the region. -/
theorem ncard_endCorners {R : Set H.Surface}
    (hR : R ∈ regions (fun _ : Fin 1 => H.alphaSet) fun _ : Fin 1 => H.betaSet) :
    (({e : Fin (4 * k) × ℤˣ | ∀ᶠ t : ℝ in 𝓝[>] 0, H.endChart.symm ((t : ℂ) * Complex.exp
        (((H.angle e.1 + ((e.2 : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I)) ∈ R} : Set _).ncard : ℤ) =
      ∑ q : Fin (4 * k), (R.indicator 1 (p q.castSucc) + R.indicator 1 (p q.succ)) := by
  classical
  set E := {e : Fin (4 * k) × ℤˣ | ∀ᶠ t : ℝ in 𝓝[>] 0, H.endChart.symm ((t : ℂ) * Complex.exp
    (((H.angle e.1 + ((e.2 : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I)) ∈ R}
  have hside : ∀ j q (ε : ℤˣ) {lo hi : ℝ},
      (∀ᶠ t : ℝ in 𝓝[>] 0, H.angle q + ((ε : ℤ) : ℝ) * t ∈ Ioo lo hi) →
      p j ∈ DomainFiniteness.sector H (Ioo lo hi) →
      IsPreconnected (DomainFiniteness.sector H (Ioo lo hi)) →
      DomainFiniteness.sector H (Ioo lo hi) ⊆ (H.alphaSet ∪ H.betaSet)ᶜ →
      ((q, ε) ∈ E ↔ p j ∈ R) := by
    intro j q ε lo hi hev hj hc hoff
    have key : ∀ x ∈ DomainFiniteness.sector H (Ioo lo hi), x ∈ R ↔ p j ∈ R := by
      obtain ⟨a, -, rfl⟩ := hR
      simp only [offCurves, curveUnion, iUnion_const]
      exact fun x hx => ⟨fun h => connectedComponentIn_eq h ▸
        hc.subset_connectedComponentIn hx hoff hj, fun h => connectedComponentIn_eq h ▸
        hc.subset_connectedComponentIn hj hoff hx⟩
    change (∀ᶠ t : ℝ in 𝓝[>] 0, H.endChart.symm _ ∈ R) ↔ _
    refine (eventually_congr ?_).trans eventually_const
    filter_upwards [hev, Ioo_mem_nhdsGT one_pos] with t h1 h2
    exact key _ ⟨(t, _), ⟨h2, h1⟩, rfl⟩
  have hmem : ∀ q : Fin (4 * k), ((q, 1) ∈ E ↔ p q.castSucc ∈ R) ∧
      ((q, -1) ∈ E ↔ p q.succ ∈ R) := by
    intro q
    obtain ⟨lo, hi, h, hj, hc, hoff, hlo, -⟩ := exists_sector hp q.castSucc
    obtain ⟨lo', hi', h', hj', hc', hoff', -, hhi'⟩ := exists_sector hp q.succ
    obtain rfl := hlo q rfl
    obtain rfl := hhi' q rfl
    refine ⟨hside _ q 1 ?_ hj hc hoff, hside _ q (-1) ?_ hj' hc' hoff'⟩
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with t ht
      constructor <;> push_cast <;> linarith [ht.1, ht.2]
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h')] with t ht
      constructor <;> push_cast <;> linarith [ht.1, ht.2]
  rw [ncard_eq_toFinset_card', ← filter_mem_univ_eq_toFinset, Finset.card_filter,
    ← Finset.univ_product_univ, Finset.sum_product, Nat.cast_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide)]
  simp [indicator_apply, hmem q]

end FurtherTheory
