/-
The values of a function on the regions next to the interior of an edge.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsEdge

/-!
# Values next to an edge

An inner point of an edge of a crossing pair of curve families has the regions of the two darts of
the edge on its sides and no others near it.  So a function constant on the regions has one value
near the point exactly when it has equal values at the two darts.

## Main results

* `FloerTheory.BorderedPairing.exists_covers`: a point off the crossings of a circle with a crossing
  is covered by an edge.
* `FloerTheory.BorderedPairing.dartValue_eq_iff_eventually`: jumps across edges read near a point.
-/

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Cells

noncomputable section

namespace FloerTheory.BorderedPairing

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {P : CurvePair S d} {c : Bool} {i : Fin d} {θ : ℝ}

/-- A point off the crossings of a circle that has one is inside an edge. -/
theorem exists_covers {φ : ℝ} (hφ : P.path c i φ ∈ P.crossings)
    (h : P.path c i θ ∉ P.crossings) : ∃ e, P.Covers e c i θ true := by
  obtain ⟨hu, hcr, hno⟩ := P.gap_spec (θ := θ) false hφ
  set u := P.gap c i θ false
  rw [sgn_false, neg_one_mul] at hcr
  obtain ⟨e, hf, hv, hi, he⟩ : ∃ e : P.Dart, P.family e = c ∧ P.forward e = true ∧
      P.curveIndex e = i ∧ Circle.exp (P.angleOf e) = Circle.exp (θ + -u) :=
    ⟨_, P.endAt_spec c i (θ + -u) true hcr⟩
  have hat : ∀ w, Circle.exp (P.angleOf e + w) = Circle.exp (θ + -u + w) := fun w => by
    rw [Circle.exp_add, he, ← Circle.exp_add]
  refine ⟨e, hf, hv, hi, u, ⟨hu, not_le.1 fun hle => ?_⟩, by
    rw [sgn_true, one_mul, hat, neg_add_cancel_right]⟩
  obtain ⟨hl, hend, -⟩ := P.len_spec e
  rw [CurvePair.farAngle, hf, hi, hv, sgn_true, one_mul, P.path_congr (hat _)] at hend
  rcases hle.eq_or_lt with hle | hle
  · exact h (by rwa [hle, neg_add_cancel_right] at hend)
  · refine hno (u - P.len e) ⟨sub_pos.2 hle, sub_lt_self _ hl⟩ ?_
    rw [sgn_false, neg_one_mul, show θ + -(u - P.len e) = θ + -u + P.len e by ring]
    exact hend

/-- An edge has no crossing inside. -/
theorem notMem_crossings_of_covers {e : P.Dart} {v : Bool} (h : P.Covers e c i θ v) :
    P.path c i θ ∉ P.crossings := by
  obtain ⟨rfl, rfl, rfl, u, hu, hθ⟩ := h
  rw [P.path_congr hθ.symm]
  exact (P.len_spec e).2.2 u hu

/-- Near a point of an edge the regions are those of its two sides. -/
theorem eventually_side (h : P.path c i θ ∉ P.crossings) :
    ∀ᶠ q in 𝓝 (P.path c i θ), q ∈ P.off → ∃ v, P.side c i θ v = P.regionOf q := by
  obtain ⟨T⟩ := P.nonempty_star (y := P.path c i θ) (by
    cases c
    exacts [Or.inl (P.path_mem_union _ i θ), Or.inr (P.path_mem_union _ i θ)])
  filter_upwards [T.chart.open_source.mem_nhds T.mem_source] with q hq hqo
  have hz : T.chart q ∈ ball (0 : ℂ) 1 := T.target_eq ▸ T.chart.map_source hq
  obtain ⟨p, hp, hzp⟩ := (T.mem_off_iff _ hz).1 (by rwa [T.chart.left_inv hq])
  obtain ⟨c', i', θ', v, hθ, -, hev⟩ := T.side_of_not_crossing h p hp
  have hs : P.side c' i' θ' v = P.regionOf q := by
    refine P.side_eq ((T.convex_fst p hp).isPreconnected.image _
      (T.chart.continuousOn_symm.mono fun w hw => T.mem_target (T.subset_ball p hp hw))) ?_
      ⟨_, hzp, T.chart.left_inv hq⟩ hev
    rintro _ ⟨w, hw, rfl⟩
    exact (T.mem_off_iff w (T.subset_ball p hp hw)).2 ⟨p, hp, hw⟩
  obtain rfl : c' = c := by
    by_contra hne
    refine h (P.path_mem_crossings_iff.2 ?_)
    rw [← Bool.eq_not.2 hne, ← hθ]
    exact P.path_mem_union c' i' θ'
  obtain ⟨rfl, hexp⟩ := P.eq_of_path_eq hθ
  exact ⟨v, by rw [← hs]; simp only [CurvePair.side, sidePoint, hexp]⟩

/-- The side points of a covered side enter the region of the covering dart. -/
theorem eventually_sidePoint_mem {e : P.Dart} {v : Bool} (he : P.Covers e c i θ v) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), sidePoint (P.curve c i) θ (sgn v * ε) ∈ P.cornerRegion e := by
  have hmem : P.cornerPoint e ∈ P.side c i θ v :=
    he.side_eq.symm ▸ mem_connectedComponentIn (P.cornerPoint_mem_off e)
  exact hmem.2

/-- A point of an edge is in the closure of the complement of the curves. -/
theorem mem_closure_off {e : P.Dart} {v : Bool} (he : P.Covers e c i θ v) :
    P.path c i θ ∈ closure P.off :=
  mem_closure_of_tendsto (P.tendsto_sidePoint c i θ v)
    ((eventually_sidePoint_mem he).mono fun _ hq => connectedComponentIn_subset _ _ hq)

/-- **Jumps read near a point**: the two darts of an edge have one value exactly when the function
has one value near an inner point of the edge. -/
theorem dartValue_eq_iff_eventually {f : S → ℤ} (hf : P.IsRegionConstant f) {e : P.Dart}
    {v : Bool} (he : P.Covers e c i θ v) :
    P.dartValue f e = P.dartValue f (P.flipDart e) ↔
      ∃ m, ∀ᶠ q in 𝓝 (P.path c i θ), q ∈ P.off → f q = m := by
  have hval : ∀ (g : P.Dart), ∀ q ∈ P.cornerRegion g, f q = P.dartValue f g := fun g q hq =>
    hf _ (P.cornerPoint_mem_off g) q hq
  constructor
  · intro heq
    refine ⟨P.dartValue f e, ?_⟩
    filter_upwards [eventually_side (notMem_crossings_of_covers he)] with q hq hqo
    obtain ⟨w, hw⟩ := hq hqo
    have hqs : q ∈ P.side c i θ w := hw.symm ▸ mem_connectedComponentIn hqo
    by_cases hwv : w = v
    · subst hwv
      exact hval e q (he.side_eq ▸ hqs)
    · obtain rfl : w = !v := Bool.eq_not.2 hwv
      rw [heq]
      exact hval _ q (he.flip.side_eq ▸ hqs)
  · rintro ⟨m, hm⟩
    suffices key : ∀ (g : P.Dart) (w : Bool), P.Covers g c i θ w → P.dartValue f g = m by
      rw [key e v he, key _ _ he.flip]
    intro g w hg
    obtain ⟨ε, h1, h2⟩ := ((eventually_sidePoint_mem hg).and
      ((P.tendsto_sidePoint c i θ w).eventually hm)).exists
    rw [← hval g _ h1]
    exact h2 (connectedComponentIn_subset _ _ h1)

end FloerTheory.BorderedPairing
