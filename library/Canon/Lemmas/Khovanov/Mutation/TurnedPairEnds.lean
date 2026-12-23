/-
The eight ends at the wall of the arcs of a turned pair.
-/
import Canon.Lemmas.Khovanov.Mutation.TurnedPairReach

/-!
# The ends at the wall

Suppose that between any two meetings of a component with the wall there is a crossing.  Then
each of the four points on the wall lies on an arc of the code from a crossing inside to a
crossing outside, these are the only arcs that cross the wall, and their ends are distinct.  The
hypothesis passes to the second link of a turned pair.

## Main definitions and results

* `Knot.IsWallEnd`: a dart whose arc runs to a point on the wall.
* `Knot.TurnedPair.existsUnique_wallEnd`, `Knot.TurnedPair.edge_eq_of_isWallEnd`,
  `Knot.TurnedPair.exists_isWallEnd_of_edge`: the arcs through the wall.
* `Knot.TurnedPair.exists_mem_crossings_symm`: the hypothesis passes to the second link.
-/

open Set Filter Diagram
open scoped Manifold Topology

noncomputable section

namespace Knot

/-- The arc of the dart `e` runs from its crossing to the `k`-th point on the wall, without
meeting a crossing before. -/
def IsWallEnd {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {P : PD} (o : P.Orientation) (D : PlaneDiagram n) (comp : P.Dart → Fin n)
    (par : P.Dart → ℝ) (e : P.Dart) (k : ZMod 4) : Prop :=
  ∃ i a s, L i s = wallPoint k ∧ P.Reaches o D comp par e i a s

namespace TurnedPair

variable {n n' : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
  (hM : TurnedPair L L') {D : PlaneDiagram n} {D' : PlaneDiagram n'}
  {P : PD} {o : P.Orientation} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
  (hD : D.IsProjectionOf L)
  (hcross : ∀ i s t, s < t → ‖D i s‖ = 1 → ‖D i t‖ = 1 → ∃ u ∈ Ioo s t, D i u ∈ D.crossings)

include hM hD in
/-- A point of the wall is no crossing. -/
theorem notMem_crossings_of_wallPoint {i : Fin n} {s : ℝ} {k : ZMod 4}
    (hs : L i s = wallPoint k) : D i s ∉ D.crossings := fun hc =>
  hM.norm_ne_one_of_mem_crossings hD hc (by rw [hD.1, hs, norm_vertProj_wallPoint])

include hD hcross in
/-- A stretch that ends on the wall does not meet it before. -/
theorem norm_ne_one_of_reaches {e : P.Dart} {i : Fin n} {a s : ℝ}
    (he : P.Reaches o D comp par e i a s) (hs : ‖vertProj (L i s)‖ = 1) :
    ∀ x ∈ uIoo a s, ‖vertProj (L i x)‖ ≠ 1 := by
  intro x hx hx1
  rw [← hD.1] at hs hx1
  rcases he.2.1.lt_or_gt with has | hsa
  · rw [uIoo_of_lt has] at hx
    obtain ⟨u, hu, hc⟩ := hcross i x s hx.2 hx1 hs
    exact he.2.2.2 u (uIoo_of_lt has ▸ ⟨hx.1.trans hu.1, hu.2⟩) hc
  · rw [uIoo_of_gt hsa] at hx
    obtain ⟨u, hu, hc⟩ := hcross i s x hx.1 hs hx1
    exact he.2.2.2 u (uIoo_of_gt hsa ▸ ⟨hu.1, hu.2.trans hx.2⟩) hc

include hM hD hcross in
/-- The side of a stretch that ends on the wall is given by its direction and the velocity at its
end. -/
theorem norm_lt_one_iff_of_reaches (h : P.IsMarking o D comp par) {e : P.Dart} {i : Fin n}
    {a s c : ℝ} {k : ZMod 4} (hs : L i s = wallPoint k) (he : P.Reaches o D comp par e i a s)
    (hev : ∀ᶠ t in 𝓝[≠] s, 0 < c * (t - s) * (‖vertProj (L i t)‖ - 1)) :
    ‖vertProj (L (comp e) (par e))‖ < 1 ↔ (a < s ↔ 0 < c) := by
  have hpa : L (comp e) (par e) = L i a := PlaneDiagram.link_apply_eq_of_sameParam L he.1
  have ha1 : ‖vertProj (L i a)‖ ≠ 1 := by
    rw [← hpa, ← hD.1]
    exact hM.norm_ne_one_of_mem_crossings hD (h.mem_crossings e)
  have hside := norm_ne_one_of_reaches hD hcross he (by rw [hs, norm_vertProj_wallPoint])
  rcases he.2.1.lt_or_gt with has | hsa
  · obtain ⟨t, ht, htI⟩ := ((hev.filter_mono (nhdsLT_le_nhdsNE s)).and
      (Ioo_mem_nhdsLT has)).exists
    have hd := decide_norm_eq_of_mem_Icc (L := L) (uIoo_of_lt has ▸ hside)
      ⟨le_rfl, has.le⟩ htI ha1
    rw [hpa, decide_eq_decide.1 hd]
    simp only [has, true_iff]
    have hneg : c * (‖vertProj (L i t)‖ - 1) < 0 :=
      neg_of_mul_pos_left (by rwa [mul_right_comm] at ht) (sub_neg.2 htI.2).le
    rcases mul_neg_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      constructor <;> intro <;> linarith
  · obtain ⟨t, ht, htI⟩ := ((hev.filter_mono (nhdsGT_le_nhdsNE s)).and
      (Ioo_mem_nhdsGT hsa)).exists
    have hd := decide_norm_eq_of_mem_Icc (L := L) (uIoo_of_gt hsa ▸ hside)
      ⟨hsa.le, le_rfl⟩ htI ha1
    rw [hpa, decide_eq_decide.1 hd]
    simp only [hsa.asymm, false_iff, not_lt]
    have hpos : 0 < c * (‖vertProj (L i t)‖ - 1) :=
      pos_of_mul_pos_left (by rwa [mul_right_comm] at ht) (sub_pos.2 htI.1).le
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      constructor <;> intro <;> linarith

include hM hD hcross in
/-- **Each point on the wall is the end of one stretch from inside and of one from outside.** -/
theorem existsUnique_wallEnd (h : P.IsMarking o D comp par) (k : ZMod 4) (b : Bool) :
    ∃! e, decide (‖vertProj (L (comp e) (par e))‖ < 1) = b ∧
      IsWallEnd L o D comp par e k := by
  obtain ⟨i, s, hs⟩ := exists_apply_eq_wallPoint hM.width_pos.le hM.mem_wall k
  obtain ⟨c, -, -, hev⟩ := exists_radial_crossing hM.width_pos hM.mem_wall hs
  have hsc := hM.notMem_crossings_of_wallPoint hD hs
  have hn : ‖D i s‖ = 1 := by rw [hD.1, hs, norm_vertProj_wallPoint]
  obtain ⟨u, -, hu⟩ := hcross i s (s + 2 * Real.pi) (by linarith [Real.two_pi_pos]) hn
    (by rw [D.periodic i s, hn])
  obtain ⟨d, a, a', has, hsa', hdo, hd, hd', hfree⟩ := h.exists_free_Ioo hsc ⟨u, hu⟩
  have r₁ : P.Reaches o D comp par d i a s :=
    ⟨hd, has.ne, iff_of_true hdo has,
      uIoo_of_lt has ▸ fun t ht => hfree t ⟨ht.1, ht.2.trans hsa'⟩⟩
  have r₂ : P.Reaches o D comp par (P.edge d) i a' s :=
    ⟨hd', hsa'.ne', iff_of_false (by simp [o.out_edge, hdo]) hsa'.asymm,
      uIoo_of_gt hsa' ▸ fun t ht => hfree t ⟨has.trans ht.1, ht.2⟩⟩
  have s₁ : ‖vertProj (L (comp d) (par d))‖ < 1 ↔ 0 < c := by
    simpa [has] using hM.norm_lt_one_iff_of_reaches hD hcross h hs r₁ hev
  have s₂ : ‖vertProj (L (comp (P.edge d)) (par (P.edge d)))‖ < 1 ↔ ¬ 0 < c := by
    simpa [hsa'.asymm] using hM.norm_lt_one_iff_of_reaches hD hcross h hs r₂ hev
  refine existsUnique_of_exists_of_unique ?_ ?_
  · cases hb : decide (0 < c) <;> cases b <;>
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hb ⊢
    · exact ⟨d, s₁.not.2 hb, i, a, s, hs, r₁⟩
    · exact ⟨P.edge d, s₂.2 hb, i, a', s, hs, r₂⟩
    · exact ⟨P.edge d, s₂.not.2 (not_not.2 hb), i, a', s, hs, r₂⟩
    · exact ⟨d, s₁.2 hb, i, a, s, hs, r₁⟩
  · rintro e e' ⟨hb, j, x, t, ht, hr⟩ ⟨hb', j', x', t', ht', hr'⟩
    have h1 := hr.of_sameParam (show SameParam j i t s from L.injective (ht.trans hs.symm))
    have h2 := hr'.of_sameParam (show SameParam j' i t' s from L.injective (ht'.trans hs.symm))
    refine h.eq_of_reaches_alike h1 h2 ?_
    have e1 := hM.norm_lt_one_iff_of_reaches hD hcross h hs h1 hev
    have e2 := hM.norm_lt_one_iff_of_reaches hD hcross h hs h2 hev
    rw [← hb', decide_eq_decide, e1, e2] at hb
    tauto

include hM hD hcross in
/-- **The inner and the outer stretch at a point on the wall make an arc.** -/
theorem edge_eq_of_isWallEnd (h : P.IsMarking o D comp par) {e e' : P.Dart} {k : ZMod 4}
    (he : IsWallEnd L o D comp par e k) (he' : IsWallEnd L o D comp par e' k)
    (hne : decide (‖vertProj (L (comp e) (par e))‖ < 1) ≠
      decide (‖vertProj (L (comp e') (par e'))‖ < 1)) : P.edge e = e' := by
  obtain ⟨i, a, s, hs, hr⟩ := he
  obtain ⟨j, b, t, ht, hr'⟩ := he'
  have h2 := hr'.of_sameParam (show SameParam j i t s from L.injective (ht.trans hs.symm))
  obtain ⟨c, -, -, hev⟩ := exists_radial_crossing hM.width_pos hM.mem_wall hs
  refine h.edge_eq_of_reaches_opposite hr h2 ?_ (hM.notMem_crossings_of_wallPoint hD hs)
  rw [ne_eq, decide_eq_decide, hM.norm_lt_one_iff_of_reaches hD hcross h hs hr hev,
    hM.norm_lt_one_iff_of_reaches hD hcross h hs h2 hev] at hne
  rcases h2.2.1.lt_or_gt with hh | hh
  · simp only [hh, hh.asymm, iff_false] at hne ⊢
    tauto
  · simp only [hh, hh.asymm, iff_true] at hne ⊢
    tauto

include hD hcross in
/-- A dart is the end at one point on the wall at most. -/
theorem wallEnd_unique {e : P.Dart} {k k' : ZMod 4}
    (he : IsWallEnd L o D comp par e k) (he' : IsWallEnd L o D comp par e k') : k = k' := by
  obtain ⟨i, a, s, hs, hr⟩ := he
  obtain ⟨j, b, t, ht, hr'⟩ := he'
  obtain ⟨hij, m, hm⟩ := hr'.1.symm.trans hr.1
  subst hij
  have hst : SameParam j j t (t + (a - b)) := ⟨rfl, m, by linarith⟩
  have h2 := hr'.of_sameParam hst
  rw [show b + (t + (a - b) - t) = a from by ring] at h2
  have ht' : L j (t + (a - b)) = wallPoint k' :=
    (PlaneDiagram.link_apply_eq_of_sameParam L hst).symm.trans ht
  rcases lt_trichotomy s (t + (a - b)) with hlt | heq | hgt
  · rcases hr.2.1.lt_or_gt with has | hsa
    · exact absurd (by rw [hs, norm_vertProj_wallPoint])
        (norm_ne_one_of_reaches hD hcross h2 (by rw [ht', norm_vertProj_wallPoint]) s
          (uIoo_of_lt (has.trans hlt) ▸ ⟨has, hlt⟩))
    · have hlt' : t + (a - b) < a := lt_of_le_of_ne
        (le_of_not_gt fun hh => hsa.asymm (hr.2.2.1.1 (h2.2.2.1.2 hh))) h2.2.1.symm
      exact absurd (by rw [ht', norm_vertProj_wallPoint])
        (norm_ne_one_of_reaches hD hcross hr (by rw [hs, norm_vertProj_wallPoint])
          (t + (a - b)) (by rw [uIoo_of_gt hsa]; exact ⟨hlt, hlt'⟩))
  · exact injective_vertProj_wallPoint (congrArg vertProj (by rw [← hs, ← ht', ← heq]))
  · rcases hr.2.1.lt_or_gt with has | hsa
    · exact absurd (by rw [ht', norm_vertProj_wallPoint])
        (norm_ne_one_of_reaches hD hcross hr (by rw [hs, norm_vertProj_wallPoint])
          (t + (a - b))
          (by rw [uIoo_of_lt has]; exact ⟨h2.2.2.1.1 (hr.2.2.1.2 has), hgt⟩))
    · exact absurd (by rw [hs, norm_vertProj_wallPoint])
        (norm_ne_one_of_reaches hD hcross h2 (by rw [ht', norm_vertProj_wallPoint]) s
          (uIoo_of_gt (hgt.trans hsa) ▸ ⟨hgt, hsa⟩))

include hM hD in
/-- An arc from one side to the other runs through a point on the wall. -/
theorem exists_isWallEnd_of_edge (h : P.IsMarking o D comp par) {d : P.Dart}
    (hd : decide (‖vertProj (L (comp (P.edge d)) (par (P.edge d)))‖ < 1) ≠
      decide (‖vertProj (L (comp d) (par d))‖ < 1)) :
    ∃ k, IsWallEnd L o D comp par d k := by
  have key : ∀ d : P.Dart, o.out d = true →
      decide (‖vertProj (L (comp (P.edge d)) (par (P.edge d)))‖ < 1) ≠
        decide (‖vertProj (L (comp d) (par d))‖ < 1) →
      (∃ k, IsWallEnd L o D comp par d k ∧ IsWallEnd L o D comp par (P.edge d) k) := by
    intro d hdo hd
    obtain ⟨b, hr, hr'⟩ := h.exists_reaches_edge hdo
    have hpb : L (comp (P.edge d)) (par (P.edge d)) = L (comp d) b :=
      PlaneDiagram.link_apply_eq_of_sameParam L hr'.1
    rw [hpb] at hd
    obtain ⟨s, hs, hs1⟩ := exists_norm_eq_one_of_ne hd.symm
    have hlt : par d < b := hr.2.2.1.1 hdo
    rw [uIcc_of_le hlt.le] at hs
    have ha : par d ≠ s := fun h0 => hM.norm_ne_one_of_mem_crossings hD (h.mem_crossings d)
      (by rw [hD.1, h0, hs1])
    have hb : s ≠ b := fun h0 => hM.norm_ne_one_of_mem_crossings hD
      (h.mem_crossings (P.edge d)) (by rw [hD.1, hpb, ← h0, hs1])
    obtain ⟨k, hk⟩ := exists_eq_wallPoint_of_norm_eq_one hM.width_pos.le hM.mem_wall hs1
    have h1 : par d < s := lt_of_le_of_ne hs.1 ha
    have h2 : s < b := lt_of_le_of_ne hs.2 hb
    have hfree : ∀ t ∈ Ioo (par d) b, D (comp d) t ∉ D.crossings := uIoo_of_lt hlt ▸ hr.2.2.2
    exact ⟨k, ⟨_, _, s, hk, hr.1, h1.ne, iff_of_true hdo h1,
        uIoo_of_lt h1 ▸ fun t ht => hfree t ⟨ht.1, ht.2.trans h2⟩⟩,
      ⟨_, _, s, hk, hr'.1, h2.ne', iff_of_false (by simp [o.out_edge, hdo]) h2.asymm,
        uIoo_of_gt h2 ▸ fun t ht => hfree t ⟨h1.trans ht.1, ht.2⟩⟩⟩
  cases ho : o.out d
  · obtain ⟨k, -, hk⟩ := key (P.edge d) (by simp [o.out_edge, ho])
      (by rw [P.edge_edge]; exact hd.symm)
    exact ⟨k, P.edge_edge d ▸ hk⟩
  · obtain ⟨k, hk, -⟩ := key d ho hd
    exact ⟨k, hk⟩

include hM hD hcross in
/-- An arc whose ends lie on one side does not meet the wall. -/
theorem norm_ne_one_of_edge (h : P.IsMarking o D comp par) {d : P.Dart} {i : Fin n} {a b : ℝ}
    (hd : P.Reaches o D comp par d i a b) (hd' : P.Reaches o D comp par (P.edge d) i b a)
    (hside : decide (‖vertProj (L (comp (P.edge d)) (par (P.edge d)))‖ < 1) =
      decide (‖vertProj (L (comp d) (par d))‖ < 1)) :
    ∀ x ∈ uIoo a b, ‖vertProj (L i x)‖ ≠ 1 := by
  intro x hx hx1
  obtain ⟨k, hk⟩ := exists_eq_wallPoint_of_norm_eq_one hM.width_pos.le hM.mem_wall hx1
  obtain ⟨c, -, -, hev⟩ := exists_radial_crossing hM.width_pos hM.mem_wall hk
  simp only [uIoo, mem_Ioo, min_lt_iff, lt_max_iff] at hx
  have r₁ : P.Reaches o D comp par d i a x := by
    refine ⟨hd.1, ?_, hd.2.2.1.trans ?_, fun t ht => hd.2.2.2 t ?_⟩
    · grind
    · grind
    · simp only [uIoo, mem_Ioo, min_lt_iff, lt_max_iff] at ht ⊢
      grind
  have r₂ : P.Reaches o D comp par (P.edge d) i b x := by
    refine ⟨hd'.1, ?_, hd'.2.2.1.trans ?_, fun t ht => hd.2.2.2 t ?_⟩
    · grind
    · grind
    · simp only [uIoo, mem_Ioo, min_lt_iff, lt_max_iff] at ht ⊢
      grind
  rw [decide_eq_decide, hM.norm_lt_one_iff_of_reaches hD hcross h hk r₂ hev,
    hM.norm_lt_one_iff_of_reaches hD hcross h hk r₁ hev] at hside
  have : b < x ↔ ¬ a < x := by grind
  tauto

include hM hD hcross in
/-- **Two meetings of the second link with the wall are separated by a crossing**, too. -/
theorem exists_mem_crossings_symm (hD' : D'.IsProjectionOf L') :
    ∀ i s t, s < t → ‖D' i s‖ = 1 → ‖D' i t‖ = 1 → ∃ u ∈ Ioo s t, D' i u ∈ D'.crossings := by
  intro i s t hst hs ht
  rw [hD'.1] at hs ht
  obtain ⟨k, hk⟩ := exists_eq_wallPoint_of_norm_eq_one hM.width_pos.le hM.mem_wall' hs
  obtain ⟨c, -, -, hev⟩ := exists_radial_crossing hM.width_pos hM.mem_wall' hk
  obtain ⟨w, hw, hwI⟩ := ((hev.filter_mono (nhdsGT_le_nhdsNE s)).and
    (Ioo_mem_nhdsGT hst)).exists
  have hw1 : ‖vertProj (L' i w)‖ ≠ 1 := fun h0 => by simp [h0] at hw
  have hclosed : IsClosed {x : ℝ | ‖vertProj (L' i x)‖ = 1} :=
    isClosed_eq (vertProjL.continuous.comp (L'.contDiff i).continuous).norm continuous_const
  obtain ⟨s₁, ⟨hs₁, hs₁1⟩, hmax⟩ := ((isCompact_Icc (a := s) (b := w)).inter_right
    hclosed).exists_isGreatest ⟨s, ⟨le_rfl, hwI.1.le⟩, hs⟩
  obtain ⟨s₂, ⟨hs₂, hs₂1⟩, hmin⟩ := ((isCompact_Icc (a := w) (b := t)).inter_right
    hclosed).exists_isLeast ⟨t, ⟨hwI.2.le, le_rfl⟩, ht⟩
  have h₁ : s₁ < w := lt_of_le_of_ne hs₁.2 fun h0 => hw1 (h0 ▸ hs₁1)
  have h₂ : w < s₂ := lt_of_le_of_ne hs₂.1 fun h0 => hw1 (h0.symm ▸ hs₂1)
  have hne : ∀ x ∈ Ioo s₁ s₂, ‖vertProj (L' i x)‖ ≠ 1 := fun x hx h1 => by
    rcases le_total x w with h0 | h0
    · exact (hmax ⟨⟨hs₁.1.trans hx.1.le, h0⟩, h1⟩).not_gt hx.1
    · exact (hmin ⟨⟨h0, hx.2.le.trans hs₂.2⟩, h1⟩).not_gt hx.2
  obtain ⟨j, ψ, hψ, hval, hmono⟩ := hM.symm.exists_lift (h₁.trans h₂) fun x hx =>
    ⟨hne x hx, decide_norm_eq_of_mem_Icc hne (Ioo_subset_Icc_self hx) ⟨h₁, h₂⟩ (hne x hx)⟩
  have hnorm : ∀ x ∈ Icc s₁ s₂, ‖D j (ψ x)‖ = ‖vertProj (L' i x)‖ := fun x hx => by
    rw [hD.1, hval x hx, norm_vertProj_sideTurn]
  have hmem₁ := left_mem_Icc.2 (h₁.trans h₂).le
  have hmem₂ := right_mem_Icc.2 (h₁.trans h₂).le
  have hne' : ψ s₁ ≠ ψ s₂ := fun h0 => (h₁.trans h₂).ne (by
    split_ifs at hmono <;> exact hmono.injOn hmem₁ hmem₂ h0)
  obtain ⟨u, hu, huc⟩ : ∃ u ∈ uIoo (ψ s₁) (ψ s₂), D j u ∈ D.crossings := by
    rcases hne'.lt_or_gt with hh | hh
    · rw [uIoo_of_lt hh]
      exact hcross j _ _ hh ((hnorm _ hmem₁).trans hs₁1) ((hnorm _ hmem₂).trans hs₂1)
    · rw [uIoo_of_gt hh]
      exact hcross j _ _ hh ((hnorm _ hmem₂).trans hs₂1) ((hnorm _ hmem₁).trans hs₁1)
  obtain ⟨x, hx, rfl⟩ := intermediate_value_uIcc (a := s₁) (b := s₂) hψ.continuousOn
    (uIoo_subset_uIcc_self hu)
  rw [uIcc_of_le (h₁.trans h₂).le] at hx
  have hx' : x ∈ Ioo s₁ s₂ := by
    refine ⟨lt_of_le_of_ne hx.1 fun h0 => ?_, lt_of_le_of_ne hx.2 fun h0 => ?_⟩
    · simp only [← h0, uIoo, mem_Ioo, min_lt_iff, lt_max_iff] at hu
      grind
    · simp only [h0, uIoo, mem_Ioo, min_lt_iff, lt_max_iff] at hu
      grind
  refine ⟨x, ⟨hs₁.1.trans_lt hx'.1, hx'.2.trans_le hs₂.2⟩, ?_⟩
  refine (hM.mem_crossings_iff hD hD' (i := j) (s := ψ x) ?_).2 huc
  rw [hval x hx]
  show _ = hM.sideTurn _ _
  rw [decide_norm_eq_of_mem_Icc hne hx ⟨h₁, h₂⟩ (hne x hx')]
  rfl

end TurnedPair

end Knot
