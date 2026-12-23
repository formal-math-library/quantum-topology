/-
The regular part of a bifold is connected.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Stabiliser
import Canon.Lemmas.Topology.Grid.SideFunction

/-!
# The regular part of a bifold

A point of a chart of a bifold is singular when two of the coordinates of its axes vanish, so the
singular points lie in subspaces of codimension two.  From two regular points of a convex open set
almost every third one is seen along regular segments.  So an open connected set stays connected
without the singular set.

## Main results

* `FurtherTheorems.DottedFoams.isConnected_sdiff_singular`.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb

noncomputable section

namespace FurtherTheorems.DottedFoams

variable {n : ℕ} {T : Finset (Fin n)}

/-- A point is free unless two of the coordinates of the axes vanish. -/
theorem isFree_iff_forall_pair {x : Coord n} :
    IsFree T x ↔ ∀ k ∈ T, ∀ l ∈ T, k ≠ l → x k = 0 → x l ≠ 0 := by
  constructor
  · intro h k hk l hl hkl hxk hxl
    have hs : (fun j => if j = k ∨ j = l then (-1 : ℤˣ) else 1) = 1 := by
      refine h _ ⟨fun j hj => if_neg ?_, ?_⟩ ?_
      · rintro (rfl | rfl) <;> contradiction
      · rw [Fintype.prod_eq_mul k l hkl fun j hj => if_neg (not_or.2 hj)]
        simp
      · ext j
        by_cases hj : j = k ∨ j = l
        · rcases hj with rfl | rfl <;> simp [signAct, *]
        · simp [signAct, hj]
    simpa using congrFun hs k
  · intro h s hs hx
    by_contra hne
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    have hz : ∀ j, s j ≠ 1 → j ∈ T ∧ x j = 0 := fun j hj => by
      refine ⟨by_contra fun h' => hj (hs.1 j h'), ?_⟩
      have e : ((s j : ℤ) : ℝ) * x j = x j := congrArg (fun v : Coord n => v j) hx
      rw [(Int.units_eq_one_or (s j)).resolve_left hj] at e
      norm_num at e
      linarith
    have hl : ∃ l, l ≠ k ∧ s l ≠ 1 := by
      by_contra! hl
      exact hk ((Fintype.prod_eq_single k hl).symm.trans hs.2)
    obtain ⟨l, hlk, hl⟩ := hl
    exact h k (hz k hk).1 l (hz l hl).1 hlk.symm (hz k hk).2 (hz l hl).2

/-- From a free point almost every point is seen along free points. -/
theorem dense_segment_isFree {a : Coord n} (ha : IsFree T a) :
    ∃ D : Set (Coord n), IsOpen D ∧ Dense D ∧ ∀ z ∈ D, ∀ w ∈ segment ℝ a z, IsFree T w := by
  let D : Fin n × Fin n → Set (Coord n) := fun p => {z | a p.1 * z p.2 ≠ a p.2 * z p.1}
  let P : Set (Fin n × Fin n) := {p | p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2}
  have hDo : ∀ p, IsOpen (D p) := fun p => isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hDd : ∀ p ∈ P, Dense (D p) := fun p hp => by
    let L : Submodule ℝ (Coord n) := LinearMap.eqLocus
      (a p.1 • (EuclideanSpace.proj p.2 : Coord n →L[ℝ] ℝ).toLinearMap)
      (a p.2 • (EuclideanSpace.proj p.1 : Coord n →L[ℝ] ℝ).toLinearMap)
    rw [show D p = (L : Set (Coord n))ᶜ from rfl, ← interior_eq_empty_iff_dense_compl,
      ← not_nonempty_iff_eq_empty]
    intro h
    have hL : ∀ z : Coord n, a p.1 * z p.2 = a p.2 * z p.1 := fun z =>
      (Submodule.eq_top_iff'.1 (Submodule.eq_top_of_nonempty_interior' L h)) z
    refine isFree_iff_forall_pair.1 ha p.1 hp.1 p.2 hp.2.1 hp.2.2 ?_ ?_
    · simpa [hp.2.2] using hL (EuclideanSpace.single p.2 1)
    · simpa [hp.2.2.symm] using (hL (EuclideanSpace.single p.1 1)).symm
  refine ⟨⋂ p ∈ P, D p, ?_, ?_, fun z hz w hw => ?_⟩
  · exact (Set.toFinite P).isOpen_biInter fun p _ => hDo p
  · exact dense_biInter_of_isOpen (fun p _ => hDo p) (Set.toFinite P).countable hDd
  · obtain ⟨s, t, -, -, hst, rfl⟩ := hw
    refine isFree_iff_forall_pair.2 fun k hk l hl hkl hk0 hl0 => ?_
    have h := mem_iInter₂.1 hz (k, l) ⟨hk, hl, hkl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk0 hl0
    have ht : t * (a k * z l - a l * z k) = 0 := by linear_combination a k * hl0 - a l * hk0
    rcases mul_eq_zero.1 ht with rfl | ht
    · rw [add_zero] at hst
      subst hst
      simp only [one_mul, zero_mul, add_zero] at hk0 hl0
      exact isFree_iff_forall_pair.1 ha k hk l hl hkl hk0 hl0
    · exact h (sub_eq_zero.1 ht)

/-- The free points of a convex open set are connected. -/
theorem isPreconnected_inter_isFree {B : Set (Coord n)} (hB : IsOpen B) (hc : Convex ℝ B) :
    IsPreconnected (B ∩ {x | IsFree T x}) := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨D, hD, hDd, hDs⟩ := dense_segment_isFree hx.2
  obtain ⟨D', -, hDd', hDs'⟩ := dense_segment_isFree hy.2
  obtain ⟨z, hz, hzD, hzD'⟩ := (hDd.inter_of_isOpen_left hDd' hD).inter_open_nonempty B hB ⟨x, hx.1⟩
  refine ⟨segment ℝ x z ∪ segment ℝ y z, union_subset
    (fun w hw => ⟨hc.segment_subset hx.1 hz hw, hDs z hzD w hw⟩)
    (fun w hw => ⟨hc.segment_subset hy.1 hz hw, hDs' z hzD' w hw⟩),
    Or.inl (left_mem_segment ℝ x z), Or.inr (left_mem_segment ℝ y z),
    (convex_segment x z).isPreconnected.union z (right_mem_segment ℝ x z)
      (right_mem_segment ℝ y z) (convex_segment y z).isPreconnected⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}

/-- The regular points of an open set form an open set. -/
theorem isOpen_sdiff_singular (A : BifoldAtlas n I M S) {O : Set M} (hO : IsOpen O) :
    IsOpen (O \ S) := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
  have hU := A.isOpen_image i _ ((A.isOpen_domain i).inter
    (GaugeAnalysis.isOpen_setOf_isFree (A.axes i))) inter_subset_left
  filter_upwards [hO.mem_nhds hp.1, hU.mem_nhds ⟨x, ⟨hx, not_not.1 fun h =>
    hp.2 ((A.chart_mem_iff i x hx).2 h)⟩, rfl⟩]
  rintro _ hq ⟨y, hy, rfl⟩
  exact ⟨hq, fun h => (A.chart_mem_iff i y hy.1).1 h hy.2⟩

/-- **The regular part is connected.**  An open connected set of a bifold stays connected without
the singular set. -/
theorem isConnected_sdiff_singular (A : BifoldAtlas n I M S) {O : Set M} (hO : IsOpen O)
    (hc : IsConnected O) : IsConnected (O \ S) := by
  have hloc : ∀ z ∈ O, ∀ U ∈ 𝓝 z, ∃ W ∈ 𝓝 z, W ⊆ U ∧ IsPreconnected ((W ∩ O) \ S) ∧
      ((W ∩ O) \ S).Nonempty := by
    intro z hz U hU
    obtain ⟨i, x, hx, rfl⟩ := A.exists_chart z
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ((A.continuousOn_chart i).isOpen_inter_preimage
      (A.isOpen_domain i) (isOpen_interior.inter hO)) x ⟨hx, mem_interior_iff_mem_nhds.2 hU, hz⟩
    have hd : Metric.ball x ε ⊆ A.domain i := fun y hy => (hb hy).1
    have e : (A.chart i '' Metric.ball x ε ∩ O) \ S =
        A.chart i '' (Metric.ball x ε ∩ {y | IsFree (A.axes i) y}) := by
      ext p
      constructor
      · rintro ⟨⟨⟨y, hy, rfl⟩, -⟩, hp⟩
        exact ⟨y, ⟨hy, not_not.1 fun h => hp ((A.chart_mem_iff i y (hd hy)).2 h)⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hf⟩, rfl⟩
        exact ⟨⟨⟨y, hy, rfl⟩, (hb hy).2.2⟩, fun h => (A.chart_mem_iff i y (hd hy)).1 h hf⟩
    refine ⟨_, (A.isOpen_image i _ Metric.isOpen_ball hd).mem_nhds
      ⟨x, Metric.mem_ball_self hε, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact interior_subset (hb hy).2.1
    all_goals rw [e]
    · exact (isPreconnected_inter_isFree Metric.isOpen_ball (convex_ball x ε)).image _
        ((A.continuousOn_chart i).mono fun y hy => hd hy.1)
    · exact ((GaugeAnalysis.BifoldConnection.dense_setOf_isFree _).inter_open_nonempty _
        Metric.isOpen_ball ⟨x, Metric.mem_ball_self hε⟩).image _
  obtain ⟨z, hz⟩ := hc.nonempty
  obtain ⟨_, -, -, -, w, hw⟩ := hloc z hz univ Filter.univ_mem
  exact ⟨⟨w, hw.1.2, hw.2⟩, hc.isPreconnected.sdiff_of_forall_exists_nhds fun y hy => hloc y hy.1⟩

end FurtherTheorems.DottedFoams
