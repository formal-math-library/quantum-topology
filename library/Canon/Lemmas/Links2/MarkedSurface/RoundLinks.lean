import Canon.Lemmas.Skein.CrossedRoundArc
import Canon.MarkedSurface.Skein
import Canon.Skein.MulticurveLinkRelations

/-!
# Links of a round arc and two concentric circles

In the plane with the marked points `1` and `±2i` consider the arc that runs once around the unit
circle from `1` to `1`, and the circles of radius `1` and `2` about `5`.  These three curves are
disjoint, and any of them together form a link, once it is said which end of the arc is on top.

## Main definitions

* `Published2.MarkedSurface.RoundLinks.curve`: the arc and the two circles.
* `Published2.MarkedSurface.RoundLinks.link X h`: the link of the curves in `X`, a strand lying at
  or above another when the function `h` is at least as big at its parameter.
-/

open Set Skein Skein.HomotopicMulticurves Skein.PlaneMarkedCurve
open scoped Manifold ContDiff

namespace Published2.MarkedSurface.RoundLinks

open CrossedRoundArc (marked round)

attribute [local instance] Complex.finrank_real_complex_fact

noncomputable section

/-- The radius of the inner (`true`) and of the outer circle. -/
def radius (b : Bool) : ℝ := if b then 1 else 2

/-- The radii are positive and at most `2`. -/
theorem radius_mem (b : Bool) : 0 < radius b ∧ radius b ≤ 2 := by
  cases b <;> norm_num [radius]

/-- The marked points are far from the circles. -/
theorem lt_dist_of_mem_marked {w : ℂ} (hw : w ∈ marked) : 3 < ‖w - 5‖ := by
  have key : 3 ^ 2 < ‖w - 5‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [marked, mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> norm_num [Complex.normSq_apply]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) key

/-- The round arc (`none`), the inner circle (`some true`) and the outer one (`some false`). -/
def curve : Option Bool → MarkedCurve 𝓘(ℝ, ℂ) ℂ marked
  | none => round
  | some b => circleLoop marked 5 (radius b) (radius_mem b).1.ne' fun _ hw => by
      have h1 := lt_dist_of_mem_marked hw
      have h2 := radius_mem b
      rw [abs_of_pos h2.1]
      linarith

/-- The points of the three curves. -/
theorem range_curve (i : Option Bool) :
    range (curve i).toFun = i.elim (Metric.sphere 0 1) fun b => Metric.sphere 5 (radius b) := by
  cases i with
  | none =>
    refine (range_toFun_of_arc_eq (c := round) rfl fun _ => CrossedRoundArc.round_apply).trans ?_
    rw [image_circlePath 0 one_ne_zero]
    simp
  | some b =>
    refine (range_circlePath 5 (radius_mem b).1.ne').trans ?_
    rw [abs_of_pos (radius_mem b).1]
    rfl

/-- The three curves are disjoint. -/
theorem disjoint_curve {i j : Option Bool} (h : i ≠ j) :
    Disjoint (range (curve i).toFun) (range (curve j).toFun) := by
  have key : ∀ b, Disjoint (Metric.sphere (0 : ℂ) 1) (Metric.sphere 5 (radius b)) := fun b => by
    rw [Set.disjoint_left]
    intro z h1 h2
    rw [mem_sphere_zero_iff_norm] at h1
    rw [mem_sphere_iff_norm] at h2
    have h3 := norm_sub_norm_le (5 : ℂ) z
    rw [norm_sub_rev, h2, h1] at h3
    have := (radius_mem b).2
    norm_num at h3
    linarith
  rw [range_curve, range_curve]
  cases i with
  | none =>
    cases j with
    | none => exact absurd rfl h
    | some b => exact key b
  | some a =>
    cases j with
    | none => exact (key a).symm
    | some b =>
      rw [Set.disjoint_left]
      intro z h1 h2
      have h3 : radius a = radius b := (mem_sphere_iff_norm.1 h1).symm.trans (mem_sphere_iff_norm.1 h2)
      cases a <;> cases b <;> first | exact h rfl | norm_num [radius] at h3

/-- The three curves are different. -/
theorem curve_injective : Function.Injective curve := fun i j h => by
  by_contra hne
  exact Set.disjoint_left.1 (disjoint_curve hne) (mem_range_self 0) (h ▸ mem_range_self 0)

/-- Two different strands of the three curves meet only at the end of the arc, which they leave
along different rays. -/
theorem meet {i j : Option Bool} {t u : ℝ} (ht : t ∈ MarkedCurve.params (curve i).loop)
    (hu : u ∈ MarkedCurve.params (curve j).loop) (he : (curve i).toFun t = (curve j).toFun u)
    (hne : curve i ≠ curve j ∨ t ≠ u) :
    (curve i).toFun t ∈ marked ∧ ¬SameRay ℝ ((curve i).outward t) ((curve j).outward u) := by
  have hij : i = j := by
    by_contra h
    exact Set.disjoint_left.1 (disjoint_curve h) (mem_range_self t) (he ▸ mem_range_self u)
  subst hij
  cases i with
  | none =>
    have h := CrossedRoundArc.meet (Or.inl rfl) (Or.inl rfl) ht hu he hne
    have hm : (curve none).toFun t ∈ marked := by
      by_contra hm
      exact (h.2 hm).2 rfl
    exact ⟨hm, h.1 hm⟩
  | some b =>
    exact absurd (injOn_circlePath 5 (radius_mem b).1.ne' ht hu he) (hne.resolve_left (· rfl))

open Classical in
/-- The curves of a link form a collection without repetition. -/
theorem nodup_map (X : Finset (Option Bool)) : (X.val.map curve).Nodup :=
  X.nodup.map curve_injective

open Classical in
/-- The curves in `X` form a transverse multicurve without crossings. -/
theorem transverse_map (X : Finset (Option Bool)) (p : ℂ) :
    (∀ s ∈ multicurveStrands (X.val.map curve) p, ∀ s' ∈ multicurveStrands (X.val.map curve) p,
      s ≠ s' → (p ∈ marked → ¬SameRay ℝ (s.1.1.outward s.2) (s'.1.1.outward s'.2)) ∧
        (p ∉ marked → Submodule.span ℝ {s.1.1.outward s.2} ≠
          Submodule.span ℝ {s'.1.1.outward s'.2})) ∧
      (p ∉ marked → (multicurveStrands (X.val.map curve) p).encard ≤ 2) ∧
      (p ∉ marked → (multicurveStrands (X.val.map curve) p).Subsingleton) :=
  strands_of_nodup (nodup_map X) (fun c => MarkedCurve.params c.loop) (fun c t => c.toFun t)
    (fun c t => c.outward t) marked (fun c hc d hd t ht u hu he hne => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hc
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hd
      exact meet ht hu he hne) p

open Classical in
/-- The **link** of the curves in `X`.  Of two strands at one point the first lies at or above the
second when `h` is at least as big at its parameter. -/
def link (X : Finset (Option Bool)) (h : ℝ → ℝ) : MulticurveLink 𝓘(ℝ, ℂ) marked where
  curves := X.val.map curve
  transverse p := ⟨(transverse_map X p).1, (transverse_map X p).2.1⟩
  Over a b := (∃ p, a ∈ multicurveStrands _ p ∧ b ∈ multicurveStrands _ p) ∧ h b.2 ≤ h a.2
  mem_of_over _ _ h := h.1
  over_total p a ha b hb :=
    (le_total (h b.2) (h a.2)).imp (fun h => ⟨⟨p, ha, hb⟩, h⟩) fun h => ⟨⟨p, hb, ha⟩, h⟩
  over_trans a b c := by
    rintro ⟨⟨p, ha, hb⟩, h1⟩ ⟨⟨q, hb', hc⟩, h2⟩
    exact ⟨⟨p, ha, (hb.2.symm.trans hb'.2 : p = q) ▸ hc⟩, h2.trans h1⟩
  over_antisymm p hp _ ha _ hb _ _ := (transverse_map X p).2.2 hp ha hb

/-- The points of the link. -/
theorem carrier_link (X : Finset (Option Bool)) (h : ℝ → ℝ) :
    (link X h).carrier = ⋃ i ∈ X, range (curve i).toFun := by
  ext z
  simp [MulticurveLink.carrier, link]

/-- The vector `v` at `p` is a direction of the curve `i` at the parameter `t`. -/
def IsDirection (p : ℂ) (i : Option Bool) (t : ℝ) (v : ℂ) : Prop :=
  t ∈ MarkedCurve.params (curve i).loop ∧ (curve i).toFun t = p ∧ v ≠ 0 ∧
    (SameRay ℝ v ((curve i).outward t) ∨ p ∉ marked ∧ SameRay ℝ v (-(curve i).outward t))

/-- Which directions are on top. -/
theorem above_iff {X : Finset (Option Bool)} {h : ℝ → ℝ} {p v w : ℂ} :
    (link X h).Above p v w ↔ ∃ i ∈ X, ∃ j ∈ X, ∃ t u, IsDirection p i t v ∧ IsDirection p j u w ∧
      h u ≤ h t := by
  classical
  constructor
  · rintro ⟨a, b, ⟨ha, hv, ha'⟩, ⟨hb, hw, hb'⟩, -, hab⟩
    obtain ⟨i, hi, ei⟩ := Multiset.mem_map.1 (Multiset.coe_mem (x := a.1))
    obtain ⟨j, hj, ej⟩ := Multiset.mem_map.1 (Multiset.coe_mem (x := b.1))
    refine ⟨i, hi, j, hj, a.2, b.2, ?_, ?_, hab⟩
    · rw [IsDirection, ei]; exact ⟨ha.1, ha.2, hv, ha'⟩
    · rw [IsDirection, ej]; exact ⟨hb.1, hb.2, hw, hb'⟩
  · rintro ⟨i, hi, j, hj, t, u, hv, hw, htu⟩
    obtain ⟨x, hx⟩ := exists_coe_eq (Multiset.mem_map_of_mem curve hi)
    obtain ⟨y, hy⟩ := exists_coe_eq (Multiset.mem_map_of_mem curve hj)
    rw [IsDirection, ← hx] at hv
    rw [IsDirection, ← hy] at hw
    exact ⟨(x, t), (y, u), ⟨⟨hv.1, hv.2.1⟩, hv.2.2⟩, ⟨⟨hw.1, hw.2.1⟩, hw.2.2⟩,
      ⟨p, ⟨hv.1, hv.2.1⟩, ⟨hw.1, hw.2.1⟩⟩, htu⟩

/-- Links that differ by curves inside `U` agree outside `U`. -/
theorem agreeOff {X Y : Finset (Option Bool)} (h : ℝ → ℝ) {U : Set ℂ}
    (hXY : ∀ i, ¬(i ∈ X ↔ i ∈ Y) → range (curve i).toFun ⊆ U) :
    (link X h).AgreeOff (link Y h) U := by
  have key : ∀ i t, (curve i).toFun t ∉ U → (i ∈ X ↔ i ∈ Y) := fun i t hp => by
    by_contra h
    exact hp (hXY i h (mem_range_self t))
  refine ⟨?_, fun p hp v w => ?_⟩
  · rw [carrier_link, carrier_link]
    ext z
    simp only [mem_sdiff, mem_iUnion, mem_range, exists_prop]
    constructor <;> rintro ⟨⟨i, hi, t, rfl⟩, hz⟩
    · exact ⟨⟨i, (key i t hz).1 hi, t, rfl⟩, hz⟩
    · exact ⟨⟨i, (key i t hz).2 hi, t, rfl⟩, hz⟩
  · rw [above_iff, above_iff]
    constructor <;> rintro ⟨i, hi, j, hj, t, u, hv, hw, htu⟩
    · exact ⟨i, (key i t (hv.2.1.symm ▸ hp)).1 hi, j, (key j u (hw.2.1.symm ▸ hp)).1 hj, t, u, hv,
        hw, htu⟩
    · exact ⟨i, (key i t (hv.2.1.symm ▸ hp)).2 hi, j, (key j u (hw.2.1.symm ▸ hp)).2 hj, t, u, hv,
        hw, htu⟩

/-- The circles are unknots. -/
theorem isUnknot_circle (b : Bool) : (curve (some b)).IsUnknot := by
  have hr := (radius_mem b).1
  refine ⟨rfl, injOn_circlePath 5 hr.ne', discMap 5 (radius b), isEmbedding_discMap 5 hr.ne', ?_,
    fun z hz => ?_⟩
  · rw [image_discMap_sphere 5 hr.ne', range_curve, abs_of_pos hr]
    rfl
  · have h1 := lt_dist_of_mem_marked hz
    have h2 := norm_discMap_sub_le 5 (radius b) z
    rw [abs_of_pos hr] at h2
    linarith [(radius_mem b).2]

/-- Adding a circle to a link that does not contain it is undone by the removal of an unknot, in
the sense in which other curves may lie inside the unknot. -/
theorem isUnknotRemoval_insert {Y : Finset (Option Bool)} {b : Bool} (hb : some b ∉ Y)
    (h : ℝ → ℝ) : (link (insert (some b) Y) h).IsUnknotRemoval (link Y h) := by
  refine ⟨curve (some b), Multiset.mem_map_of_mem curve (Finset.mem_insert_self _ Y),
    isUnknot_circle b, fun d hd hne => ?_, ?_, agreeOff h fun i hi => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hd
    exact disjoint_curve fun e => hne (congrArg curve e)
  · rw [carrier_link, carrier_link, Finset.set_biUnion_insert, union_sdiff_left,
      sdiff_eq_left.2]
    rw [disjoint_iUnion₂_left]
    exact fun i hi => disjoint_curve fun e => hb (e ▸ hi)
  · have : i = some b := by
      by_contra hne
      exact hi ⟨fun h => (Finset.mem_insert.1 h).resolve_left hne, fun h => Finset.mem_insert_of_mem h⟩
    rw [this]

/-- The inner circle bounds a disc which misses the two other curves. -/
theorem isLoopRemoval_inner {Y : Finset (Option Bool)} (hY : some true ∉ Y) (h k : ℝ → ℝ) :
    _root_.MarkedSurface.IsLoopRemoval marked (link (insert (some true) Y) h).carrier
      (link Y k).carrier ∅ := by
  refine ⟨range (discMap 5 1), range (curve (some true)).toFun,
    ⟨_, isEmbedding_discMap 5 one_ne_zero, rfl, ?_⟩, ?_, ?_, ?_, empty_inter _⟩
  · rw [image_discMap_sphere 5 one_ne_zero, range_curve, abs_one]
    rfl
  · rw [carrier_link, carrier_link, Finset.set_biUnion_insert, union_comm]
  · rw [carrier_link, ← disjoint_iff_inter_eq_empty, disjoint_iUnion₂_right]
    intro i hi
    rw [range_curve, Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ hz
    have h1 := norm_discMap_sub_le 5 1 z
    rw [abs_one] at h1
    match i, hi, hz with
    | none, _, hz =>
      have h2 := norm_sub_norm_le (5 : ℂ) (discMap 5 1 z)
      rw [norm_sub_rev, mem_sphere_zero_iff_norm.1 hz] at h2
      norm_num at h2
      linarith
    | some false, _, hz =>
      have h2 : ‖discMap 5 1 z - 5‖ = 2 := mem_sphere_iff_norm.1 hz
      linarith
    | some true, hi, _ => exact hY hi
  · rw [← disjoint_iff_inter_eq_empty, Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ hz
    have h1 := norm_discMap_sub_le 5 1 z
    rw [abs_one] at h1
    linarith [lt_dist_of_mem_marked hz]

end

end Published2.MarkedSurface.RoundLinks
