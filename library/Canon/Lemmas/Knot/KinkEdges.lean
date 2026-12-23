import Canon.Lemmas.Knot.DiagramEdges
import Canon.Lemmas.Knot.KinkPlaneDiagram

/-!
# The edges of the kinked diagrams

The crossing of a kinked diagram cuts its picture into two edges, the upper loop and the lower
loop.  This file names the two edges and finds the sign of the crossing and the edges of its four
legs.  For a positive height factor the crossing has the sign `-1`, the under-strand comes in along
the upper loop and goes out along the lower loop, and the over-strand comes in along the lower
loop and goes out along the upper loop; for a negative height factor the crossing has the sign
`+1` and the two loops change places.

## Main results

* `Khovanov.PlaneDiagram.kinkUpperEdge`, `Khovanov.PlaneDiagram.kinkLowerEdge`: the two edges.
* `Khovanov.PlaneDiagram.eq_kinkUpperEdge_or_eq_kinkLowerEdge`: there is no other edge.
* `Khovanov.PlaneDiagram.kink_legOn_iff_of_pos`, `Khovanov.PlaneDiagram.kink_legOn_iff_of_neg`:
  the edges of the four legs at the crossing.
-/

noncomputable section

namespace Khovanov.PlaneDiagram

open Set Real

/-- `sin (2 π t)` is positive for `0 < t < 1 / 2`. -/
theorem sin_two_pi_mul_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 2) : 0 < sin (2 * π * t) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])

/-- `sin (2 π t)` is negative for `1 / 2 < t < 1`. -/
theorem sin_two_pi_mul_neg {t : ℝ} (h0 : 1 / 2 < t) (h1 : t < 1) : sin (2 * π * t) < 0 := by
  have h : 0 < sin (2 * π * t - π) :=
    sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  rw [sin_sub_pi] at h
  linarith

/-- The picture of a kinked diagram is the range of the projection of the kinked curve. -/
theorem kink_image (c : ℝ) (hc : c ≠ 0) : (kink c hc).image = range fun t => (kinkMap c t).1 := by
  ext x
  simp only [PlaneDiagram.image, mem_iUnion, mem_range]
  exact ⟨fun ⟨_, t, ht⟩ => ⟨t, ht⟩, fun ⟨t, ht⟩ => ⟨(0 : Fin 1), t, ht⟩⟩

/-- The projection of the kinked curve is continuous. -/
theorem continuous_kinkMap_fst (c : ℝ) : Continuous fun t => (kinkMap c t).1 := by
  unfold kinkMap
  fun_prop

/-- A point of the kinked curve whose second coordinate is not zero lies off the crossing. -/
theorem kinkMap_fst_mem_diff {c : ℝ} (hc : c ≠ 0) {t : ℝ} (h : sin (2 * π * t) ≠ 0) :
    (kinkMap c t).1 ∈ (kink c hc).image \ (kink c hc).crossings := by
  rw [kink_image, kink_crossings]
  exact ⟨mem_range_self t, fun h0 => h (congrArg Prod.snd h0)⟩

/-- A point of the picture of a kinked diagram off the crossing is a point of the kinked curve
with a parameter `t` in `[0, 1)` at which `sin (2 π t)` is its second coordinate. -/
theorem exists_kinkMap_fst_eq {c : ℝ} {hc : c ≠ 0}
    (x : ↥((kink c hc).image \ (kink c hc).crossings)) :
    ∃ t, 0 ≤ t ∧ t < 1 ∧ sin (2 * π * t) = x.1.2 ∧ sin (2 * π * t) ≠ 0 := by
  obtain ⟨x, hx, hx'⟩ := x
  rw [kink_image] at hx
  rw [kink_crossings, mem_singleton_iff] at hx'
  obtain ⟨t, rfl⟩ := hx
  have hs : sin (2 * π * Int.fract t) = sin (2 * π * t) := by
    rw [Int.fract, show 2 * π * (t - ⌊t⌋) = 2 * π * t - ⌊t⌋ * (2 * π) by ring,
      sin_sub_int_mul_two_pi]
  refine ⟨Int.fract t, Int.fract_nonneg t, Int.fract_lt_one t, hs, fun h0 => hx' ?_⟩
  rw [hs] at h0
  simp only [kinkMap, h0, zero_mul]

/-- The second coordinate of a point of the picture off the crossing is not zero. -/
theorem kink_snd_ne_zero {c : ℝ} {hc : c ≠ 0}
    (x : ↥((kink c hc).image \ (kink c hc).crossings)) : x.1.2 ≠ 0 := by
  obtain ⟨t, -, -, ht, ht'⟩ := exists_kinkMap_fst_eq x
  rwa [← ht]

/-- The upper loop of a kinked diagram, the edge through the point at the parameter `1 / 4`. -/
def kinkUpperEdge (c : ℝ) (hc : c ≠ 0) : (kink c hc).Edge :=
  ConnectedComponents.mk ⟨(kinkMap c (1 / 4)).1, kinkMap_fst_mem_diff hc
    (sin_two_pi_mul_pos (by norm_num) (by norm_num)).ne'⟩

/-- The lower loop of a kinked diagram, the edge through the point at the parameter `3 / 4`. -/
def kinkLowerEdge (c : ℝ) (hc : c ≠ 0) : (kink c hc).Edge :=
  ConnectedComponents.mk ⟨(kinkMap c (3 / 4)).1, kinkMap_fst_mem_diff hc
    (sin_two_pi_mul_neg (by norm_num) (by norm_num)).ne⟩

/-- The points of the picture off the crossing with positive second coordinate make up the upper
loop. -/
theorem mk_eq_kinkUpperEdge_iff {c : ℝ} {hc : c ≠ 0}
    (x : ↥((kink c hc).image \ (kink c hc).crossings)) :
    ConnectedComponents.mk x = kinkUpperEdge c hc ↔ 0 < x.1.2 := by
  constructor
  · intro h
    have hopen : IsOpen {y : ↥((kink c hc).image \ (kink c hc).crossings) | 0 < y.1.2} :=
      isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
    have hclosed : IsClosed {y : ↥((kink c hc).image \ (kink c hc).crossings) | 0 < y.1.2} := by
      have key : ∀ y : ↥((kink c hc).image \ (kink c hc).crossings), 0 < y.1.2 ↔ 0 ≤ y.1.2 :=
        fun y => ⟨le_of_lt, fun hy => lt_of_le_of_ne hy (kink_snd_ne_zero y).symm⟩
      rw [show {y : ↥((kink c hc).image \ (kink c hc).crossings) | 0 < y.1.2} = {y | 0 ≤ y.1.2}
        from Set.ext key]
      exact isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val)
    exact IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩
      (show (0 : ℝ) < sin (2 * π * (1 / 4)) from sin_two_pi_mul_pos (by norm_num) (by norm_num))
      (ConnectedComponents.coe_eq_coe'.1 h)
  · intro h
    obtain ⟨x, hx, hx'⟩ := x
    have hx0 := hx
    rw [kink_image] at hx0
    obtain ⟨t, rfl⟩ := hx0
    have hs : sin (2 * π * Int.fract t) = sin (2 * π * t) := by
      rw [Int.fract, show 2 * π * (t - ⌊t⌋) = 2 * π * t - ⌊t⌋ * (2 * π) by ring,
        sin_sub_int_mul_two_pi]
    have hc' : cos (2 * π * Int.fract t) = cos (2 * π * t) := by
      rw [Int.fract, show 2 * π * (t - ⌊t⌋) = 2 * π * t - ⌊t⌋ * (2 * π) by ring,
        cos_sub_int_mul_two_pi]
    have hpos : 0 < sin (2 * π * Int.fract t) := by rw [hs]; exact h
    have ht0 : 0 < Int.fract t := by
      rcases (Int.fract_nonneg t).eq_or_lt with h0 | h0
      · rw [← h0] at hpos
        simp at hpos
      · exact h0
    have ht1 : Int.fract t < 1 / 2 := by
      by_contra hge
      rcases (not_lt.1 hge).eq_or_lt with heq | hlt
      · rw [← heq, show 2 * π * (1 / 2 : ℝ) = π by ring, sin_pi] at hpos
        exact lt_irrefl _ hpos
      · exact lt_asymm hpos (sin_two_pi_mul_neg hlt (Int.fract_lt_one t))
    have hT : IsPreconnected ((fun t => (kinkMap c t).1) '' Ioo 0 (1 / 2)) :=
      isPreconnected_Ioo.image _ (continuous_kinkMap_fst c).continuousOn
    have hTS : (fun t => (kinkMap c t).1) '' Ioo 0 (1 / 2) ⊆
        (kink c hc).image \ (kink c hc).crossings := by
      rintro _ ⟨s, hs, rfl⟩
      exact kinkMap_fst_mem_diff hc (sin_two_pi_mul_pos hs.1 hs.2).ne'
    exact connectedComponents_mk_eq_of_isPreconnected hT hTS (p := (kinkMap c t).1)
      (q := (kinkMap c (1 / 4)).1)
      ⟨Int.fract t, ⟨ht0, ht1⟩, by simp only [kinkMap, hs, hc']⟩
      ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- The points of the picture off the crossing with negative second coordinate make up the lower
loop. -/
theorem mk_eq_kinkLowerEdge_iff {c : ℝ} {hc : c ≠ 0}
    (x : ↥((kink c hc).image \ (kink c hc).crossings)) :
    ConnectedComponents.mk x = kinkLowerEdge c hc ↔ x.1.2 < 0 := by
  constructor
  · intro h
    have hopen : IsOpen {y : ↥((kink c hc).image \ (kink c hc).crossings) | y.1.2 < 0} :=
      isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const
    have hclosed : IsClosed {y : ↥((kink c hc).image \ (kink c hc).crossings) | y.1.2 < 0} := by
      have key : ∀ y : ↥((kink c hc).image \ (kink c hc).crossings), y.1.2 < 0 ↔ y.1.2 ≤ 0 :=
        fun y => ⟨le_of_lt, fun hy => lt_of_le_of_ne hy (kink_snd_ne_zero y)⟩
      rw [show {y : ↥((kink c hc).image \ (kink c hc).crossings) | y.1.2 < 0} = {y | y.1.2 ≤ 0}
        from Set.ext key]
      exact isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const
    exact IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩
      (show sin (2 * π * (3 / 4)) < 0 from sin_two_pi_mul_neg (by norm_num) (by norm_num))
      (ConnectedComponents.coe_eq_coe'.1 h)
  · intro h
    obtain ⟨x, hx, hx'⟩ := x
    have hx0 := hx
    rw [kink_image] at hx0
    obtain ⟨t, rfl⟩ := hx0
    have hs : sin (2 * π * Int.fract t) = sin (2 * π * t) := by
      rw [Int.fract, show 2 * π * (t - ⌊t⌋) = 2 * π * t - ⌊t⌋ * (2 * π) by ring,
        sin_sub_int_mul_two_pi]
    have hc' : cos (2 * π * Int.fract t) = cos (2 * π * t) := by
      rw [Int.fract, show 2 * π * (t - ⌊t⌋) = 2 * π * t - ⌊t⌋ * (2 * π) by ring,
        cos_sub_int_mul_two_pi]
    have hneg : sin (2 * π * Int.fract t) < 0 := by rw [hs]; exact h
    have ht1 : 1 / 2 < Int.fract t := by
      by_contra hle
      rcases (not_lt.1 hle).eq_or_lt with heq | hlt
      · rw [heq, show 2 * π * (1 / 2 : ℝ) = π by ring, sin_pi] at hneg
        exact lt_irrefl _ hneg
      · rcases (Int.fract_nonneg t).eq_or_lt with h0 | h0
        · rw [← h0] at hneg
          simp at hneg
        · exact lt_asymm hneg (sin_two_pi_mul_pos h0 hlt)
    have hT : IsPreconnected ((fun t => (kinkMap c t).1) '' Ioo (1 / 2) 1) :=
      isPreconnected_Ioo.image _ (continuous_kinkMap_fst c).continuousOn
    have hTS : (fun t => (kinkMap c t).1) '' Ioo (1 / 2) 1 ⊆
        (kink c hc).image \ (kink c hc).crossings := by
      rintro _ ⟨s, hs, rfl⟩
      exact kinkMap_fst_mem_diff hc (sin_two_pi_mul_neg hs.1 hs.2).ne
    exact connectedComponents_mk_eq_of_isPreconnected hT hTS (p := (kinkMap c t).1)
      (q := (kinkMap c (3 / 4)).1)
      ⟨Int.fract t, ⟨ht1, Int.fract_lt_one t⟩, by simp only [kinkMap, hs, hc']⟩
      ⟨3 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- The upper loop and the lower loop are different edges. -/
theorem kinkUpperEdge_ne_kinkLowerEdge (c : ℝ) (hc : c ≠ 0) :
    kinkUpperEdge c hc ≠ kinkLowerEdge c hc := fun h =>
  lt_asymm ((mk_eq_kinkUpperEdge_iff _).1 h.symm)
    (show sin (2 * π * (3 / 4)) < 0 from sin_two_pi_mul_neg (by norm_num) (by norm_num))

/-- A kinked diagram has no other edge than the upper loop and the lower loop. -/
theorem eq_kinkUpperEdge_or_eq_kinkLowerEdge {c : ℝ} {hc : c ≠ 0} (E : (kink c hc).Edge) :
    E = kinkUpperEdge c hc ∨ E = kinkLowerEdge c hc := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe E
  rcases lt_or_gt_of_ne (kink_snd_ne_zero x) with h | h
  · exact Or.inr ((mk_eq_kinkLowerEdge_iff x).2 h)
  · exact Or.inl ((mk_eq_kinkUpperEdge_iff x).2 h)

/-- The second coordinate of the kinked curve just after (`e = 1`) or before (`e = -1`) a
parameter `p` of the crossing. -/
theorem sin_two_pi_mul_add {p : ℝ} (hp : sin (2 * π * p) = 0) (e δ : ℝ) :
    sin (2 * π * (p + e * δ)) = cos (2 * π * p) * sin (2 * π * (e * δ)) := by
  rw [mul_add, sin_add, hp, zero_mul, zero_add]

/-- At a parameter `p` of the crossing, the leg in the direction `e` with `e * cos (2 π p) > 0`
lies on the upper loop. -/
theorem kink_legOn_kinkUpperEdge {c : ℝ} {hc : c ≠ 0} {i : Fin (kink c hc).n} {p : ℝ}
    (hp : sin (2 * π * p) = 0) {e : SignType} (h : 0 < (e : ℝ) * cos (2 * π * p)) :
    (kink c hc).LegOn i p e (kinkUpperEdge c hc) := by
  refine ⟨1 / 4, by norm_num, fun δ hδ => ?_⟩
  have hδ' : 0 < sin (2 * π * δ) := sin_two_pi_mul_pos hδ.1 (by linarith [hδ.2])
  have hs : 0 < sin (2 * π * (p + e * δ)) := by
    rw [sin_two_pi_mul_add hp]
    obtain rfl | rfl | rfl := e.trichotomy
    · rw [SignType.coe_neg_one] at h ⊢
      rw [show 2 * π * (-1 * δ) = -(2 * π * δ) by ring, sin_neg]
      nlinarith
    · simp at h
    · rw [SignType.coe_one] at h ⊢
      rw [one_mul] at h ⊢
      exact mul_pos h hδ'
  exact ⟨kinkMap_fst_mem_diff hc hs.ne', (mk_eq_kinkUpperEdge_iff _).2 hs⟩

/-- At a parameter `p` of the crossing, the leg in the direction `e` with `e * cos (2 π p) < 0`
lies on the lower loop. -/
theorem kink_legOn_kinkLowerEdge {c : ℝ} {hc : c ≠ 0} {i : Fin (kink c hc).n} {p : ℝ}
    (hp : sin (2 * π * p) = 0) {e : SignType} (h : (e : ℝ) * cos (2 * π * p) < 0) :
    (kink c hc).LegOn i p e (kinkLowerEdge c hc) := by
  refine ⟨1 / 4, by norm_num, fun δ hδ => ?_⟩
  have hδ' : 0 < sin (2 * π * δ) := sin_two_pi_mul_pos hδ.1 (by linarith [hδ.2])
  have hs : sin (2 * π * (p + e * δ)) < 0 := by
    rw [sin_two_pi_mul_add hp]
    obtain rfl | rfl | rfl := e.trichotomy
    · rw [SignType.coe_neg_one] at h ⊢
      rw [show 2 * π * (-1 * δ) = -(2 * π * δ) by ring, sin_neg]
      nlinarith
    · simp at h
    · rw [SignType.coe_one] at h ⊢
      rw [one_mul] at h ⊢
      exact mul_neg_of_neg_of_pos h hδ'
  exact ⟨kinkMap_fst_mem_diff hc hs.ne, (mk_eq_kinkLowerEdge_iff _).2 hs⟩

/-- At a crossing of a kinked diagram with over-strand at `p` and under-strand at `q`, both
parameters lie over the origin, the height `c cos (2 π p)` of the over-strand is positive, and
the under-strand lies at the opposite angle. -/
theorem kink_isCrossing {c : ℝ} {hc : c ≠ 0} {x : ℝ × ℝ} {i j : Fin (kink c hc).n} {p q : ℝ}
    (h : (kink c hc).IsCrossing x i p j q) :
    sin (2 * π * p) = 0 ∧ sin (2 * π * q) = 0 ∧ cos (2 * π * q) = -cos (2 * π * p) ∧
      (cos (2 * π * p) = 1 ∨ cos (2 * π * p) = -1) ∧ 0 < c * cos (2 * π * p) := by
  obtain ⟨hp, hq, hlt⟩ := h
  change (kinkMap c p).1 = x at hp
  change (kinkMap c q).1 = x at hq
  change c * cos (2 * π * q) < c * cos (2 * π * p) at hlt
  obtain ⟨hp0, hq0, hqp, hcp⟩ := kinkMap_double (hp.trans hq.symm) (fun e => by
    have e2 : c * cos (2 * π * p) = c * cos (2 * π * q) := congrArg Prod.snd e
    rw [e2] at hlt
    exact lt_irrefl _ hlt)
  refine ⟨hp0, hq0, hqp, hcp, ?_⟩
  rw [hqp] at hlt
  linarith

/-- The crossing of a kinked diagram with positive height factor has the sign `-1`. -/
theorem kink_crossingSign_of_pos {c : ℝ} {hc : c ≠ 0} (hc' : 0 < c) {x : ℝ × ℝ}
    {i j : Fin (kink c hc).n} {p q : ℝ} (h : (kink c hc).IsCrossing x i p j q) :
    (kink c hc).crossingSign i p j q = -1 := by
  obtain ⟨hp0, hq0, hqp, hcp, hpos⟩ := kink_isCrossing h
  have hp1 : cos (2 * π * p) = 1 := by
    rcases hcp with h1 | h1
    · exact h1
    · rw [h1] at hpos
      linarith
  show SignType.sign ((deriv (fun t => (kinkMap c t).1) p).1 *
    (deriv (fun t => (kinkMap c t).1) q).2 - (deriv (fun t => (kinkMap c t).1) p).2 *
      (deriv (fun t => (kinkMap c t).1) q).1) = -1
  rw [deriv_kinkMap_fst, deriv_kinkMap_fst, hp0, hq0, hqp, hp1, sign_eq_neg_one_iff]
  nlinarith [pi_pos]

/-- The crossing of a kinked diagram with negative height factor has the sign `+1`. -/
theorem kink_crossingSign_of_neg {c : ℝ} {hc : c ≠ 0} (hc' : c < 0) {x : ℝ × ℝ}
    {i j : Fin (kink c hc).n} {p q : ℝ} (h : (kink c hc).IsCrossing x i p j q) :
    (kink c hc).crossingSign i p j q = 1 := by
  obtain ⟨hp0, hq0, hqp, hcp, hpos⟩ := kink_isCrossing h
  have hp1 : cos (2 * π * p) = -1 := by
    rcases hcp with h1 | h1
    · rw [h1] at hpos
      linarith
    · exact h1
  show SignType.sign ((deriv (fun t => (kinkMap c t).1) p).1 *
    (deriv (fun t => (kinkMap c t).1) q).2 - (deriv (fun t => (kinkMap c t).1) p).2 *
      (deriv (fun t => (kinkMap c t).1) q).1) = 1
  rw [deriv_kinkMap_fst, deriv_kinkMap_fst, hp0, hq0, hqp, hp1, sign_eq_one_iff]
  nlinarith [pi_pos]

/-- The four legs at the crossing of a kinked diagram with positive height factor, for any
choice of the parameters `p` of the over-strand and `q` of the under-strand: the under-strand
comes in along the upper loop and goes out along the lower loop, and the over-strand comes in
along the lower loop and goes out along the upper loop. -/
theorem kink_legOn_iff_of_pos {c : ℝ} {hc : c ≠ 0} (hc' : 0 < c) {x : ℝ × ℝ}
    {i j : Fin (kink c hc).n} {p q : ℝ} (h : (kink c hc).IsCrossing x i p j q)
    (E : (kink c hc).Edge) :
    ((kink c hc).LegOn j q (-1) E ↔ E = kinkUpperEdge c hc) ∧
      ((kink c hc).LegOn j q 1 E ↔ E = kinkLowerEdge c hc) ∧
      ((kink c hc).LegOn i p (-1) E ↔ E = kinkLowerEdge c hc) ∧
      ((kink c hc).LegOn i p 1 E ↔ E = kinkUpperEdge c hc) := by
  obtain ⟨hp0, hq0, hqp, hcp, hpos⟩ := kink_isCrossing h
  have hp1 : cos (2 * π * p) = 1 := by
    rcases hcp with h1 | h1
    · exact h1
    · rw [h1] at hpos
      linarith
  have hq1 : cos (2 * π * q) = -1 := by rw [hqp, hp1]
  have h1 : (kink c hc).LegOn j q (-1) (kinkUpperEdge c hc) :=
    kink_legOn_kinkUpperEdge hq0 (by rw [hq1]; simp)
  have h2 : (kink c hc).LegOn j q 1 (kinkLowerEdge c hc) :=
    kink_legOn_kinkLowerEdge hq0 (by rw [hq1]; simp)
  have h3 : (kink c hc).LegOn i p (-1) (kinkLowerEdge c hc) :=
    kink_legOn_kinkLowerEdge hp0 (by rw [hp1]; simp)
  have h4 : (kink c hc).LegOn i p 1 (kinkUpperEdge c hc) :=
    kink_legOn_kinkUpperEdge hp0 (by rw [hp1]; simp)
  exact ⟨⟨fun hE => hE.unique h1, fun hE => hE ▸ h1⟩, ⟨fun hE => hE.unique h2, fun hE => hE ▸ h2⟩,
    ⟨fun hE => hE.unique h3, fun hE => hE ▸ h3⟩, ⟨fun hE => hE.unique h4, fun hE => hE ▸ h4⟩⟩

/-- The four legs at the crossing of a kinked diagram with negative height factor, for any
choice of the parameters `p` of the over-strand and `q` of the under-strand: the under-strand
comes in along the lower loop and goes out along the upper loop, and the over-strand comes in
along the upper loop and goes out along the lower loop. -/
theorem kink_legOn_iff_of_neg {c : ℝ} {hc : c ≠ 0} (hc' : c < 0) {x : ℝ × ℝ}
    {i j : Fin (kink c hc).n} {p q : ℝ} (h : (kink c hc).IsCrossing x i p j q)
    (E : (kink c hc).Edge) :
    ((kink c hc).LegOn j q (-1) E ↔ E = kinkLowerEdge c hc) ∧
      ((kink c hc).LegOn j q 1 E ↔ E = kinkUpperEdge c hc) ∧
      ((kink c hc).LegOn i p (-1) E ↔ E = kinkUpperEdge c hc) ∧
      ((kink c hc).LegOn i p 1 E ↔ E = kinkLowerEdge c hc) := by
  obtain ⟨hp0, hq0, hqp, hcp, hpos⟩ := kink_isCrossing h
  have hp1 : cos (2 * π * p) = -1 := by
    rcases hcp with h1 | h1
    · rw [h1] at hpos
      linarith
    · exact h1
  have hq1 : cos (2 * π * q) = 1 := by rw [hqp, hp1, neg_neg]
  have h1 : (kink c hc).LegOn j q (-1) (kinkLowerEdge c hc) :=
    kink_legOn_kinkLowerEdge hq0 (by rw [hq1]; simp)
  have h2 : (kink c hc).LegOn j q 1 (kinkUpperEdge c hc) :=
    kink_legOn_kinkUpperEdge hq0 (by rw [hq1]; simp)
  have h3 : (kink c hc).LegOn i p (-1) (kinkUpperEdge c hc) :=
    kink_legOn_kinkUpperEdge hp0 (by rw [hp1]; simp)
  have h4 : (kink c hc).LegOn i p 1 (kinkLowerEdge c hc) :=
    kink_legOn_kinkLowerEdge hp0 (by rw [hp1]; simp)
  exact ⟨⟨fun hE => hE.unique h1, fun hE => hE ▸ h1⟩, ⟨fun hE => hE.unique h2, fun hE => hE ▸ h2⟩,
    ⟨fun hE => hE.unique h3, fun hE => hE ▸ h3⟩, ⟨fun hE => hE.unique h4, fun hE => hE ▸ h4⟩⟩

/-- The crossing of a kinked diagram with positive height factor: the branch at `t = 0` passes
over the branch at `t = 1 / 2`. -/
theorem kink_isCrossing_of_pos {c : ℝ} {hc : c ≠ 0} (hc' : 0 < c) :
    (kink c hc).IsCrossing (0, 0) (0 : Fin 1) 0 (0 : Fin 1) (1 / 2) := by
  obtain ⟨h0, h1⟩ := kinkMap_zero_half c
  exact ⟨congrArg Prod.fst h0, congrArg Prod.fst h1, by
    show (kinkMap c (1 / 2)).2 < (kinkMap c 0).2
    rw [h0, h1]
    linarith⟩

/-- The crossing of a kinked diagram with negative height factor: the branch at `t = 1 / 2`
passes over the branch at `t = 0`. -/
theorem kink_isCrossing_of_neg {c : ℝ} {hc : c ≠ 0} (hc' : c < 0) :
    (kink c hc).IsCrossing (0, 0) (0 : Fin 1) (1 / 2) (0 : Fin 1) 0 := by
  obtain ⟨h0, h1⟩ := kinkMap_zero_half c
  exact ⟨congrArg Prod.fst h1, congrArg Prod.fst h0, by
    show (kinkMap c 0).2 < (kinkMap c (1 / 2)).2
    rw [h0, h1]
    linarith⟩

/-- The component of a kinked diagram passes through the crossing. -/
theorem kink_free_eq_empty (c : ℝ) (hc : c ≠ 0) :
    {i : Fin (kink c hc).n | ∀ t, ((kink c hc).toFun i t).1 ∉ (kink c hc).crossings} = ∅ := by
  ext i
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_not]
  exact ⟨0, by rw [kink_crossings]; exact congrArg Prod.fst (kinkMap_zero_half c).1⟩

/-- The crossings of a kinked diagram are numbered by `Fin 1`. -/
def kinkCrossingEquiv (c : ℝ) (hc : c ≠ 0) : Fin 1 ≃ (kink c hc).crossings :=
  haveI : Unique (kink c hc).crossings :=
    ⟨⟨⟨(0, 0), by rw [kink_crossings]; exact mem_singleton _⟩⟩, fun ⟨x, hx⟩ => Subtype.ext (by
      rw [kink_crossings] at hx
      exact hx)⟩
  Equiv.ofUnique _ _

/-- The crossing of a kinked diagram is the origin. -/
theorem coe_kinkCrossingEquiv (c : ℝ) (hc : c ≠ 0) (r : Fin 1) :
    (kinkCrossingEquiv c hc r : ℝ × ℝ) = (0, 0) := by
  generalize kinkCrossingEquiv c hc r = y
  obtain ⟨x, hx⟩ := y
  rw [kink_crossings] at hx
  exact hx

end Khovanov.PlaneDiagram
