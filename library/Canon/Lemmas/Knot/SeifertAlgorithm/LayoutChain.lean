/-
Layouts: the Seifert circles of the picture of a layout.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.LayoutCycle
import Canon.Lemmas.Knot.SeifertAlgorithm.Window

/-!
# Layouts: the Seifert circles

The Seifert circles of the picture of a layout (`Knot.SeifertAlgorithm.layoutPicture`) are
pairwise disjoint; together they consist of the curve off the middle parts of the windows and of
the arcs of the smoothings in the windows.

## Main statements

* `Knot.SeifertAlgorithm.IsLayout.iUnion_circle`: the union of the Seifert circles.
* `Knot.SeifertAlgorithm.IsLayout.iUnion_circle_diff`: off the middle parts of the windows it is
  the curve.
* `Knot.SeifertAlgorithm.IsLayout.inter_win`: inside a window it consists of the two arcs of the
  smoothing.
* `Knot.SeifertAlgorithm.IsLayout.disjoint_circle`: the circles are pairwise disjoint.
* `Knot.SeifertAlgorithm.IsLayout.exists_free`: every circle leaves the middle parts of the
  windows.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Knot.SeifertAlgorithm

open Diagram

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram 1} {par step : P.Dart → ℝ} {l : ℝ}

/-- The side after a side lies on the same Seifert circle. -/
theorem circleRoot_sidePerm (x : P.Dart × Bool) :
    P.circleRoot (P.seifertResolution o) (sidePerm o x).1 =
      P.circleRoot (P.seifertResolution o) x.1 := by
  obtain ⟨d, b⟩ := x
  cases b
  · rfl
  · have h1 := P.dartCircle_smooth (P.seifertResolution o) (P.edge d)
    rw [P.dartCircle_edge] at h1
    exact congrArg Subtype.val (Sum.inl.inj h1)

namespace IsLayout

/-- Near the parameter of a dart the curve runs along a diagonal of the window of the crossing of
the dart. -/
theorem exists_apply_add_eq_win (h : IsLayout o D par step l) (d : P.Dart) {ϑ : ℝ}
    (hϑ : |ϑ| ≤ l) :
    ∃ p : E2, D 0 (par d + ϑ) = (layoutWindows o D par l).win d.1 p ∧ p 1 = ϑ / l ∧
      |p 0| = |ϑ / l| := by
  rcases Bool.eq_false_or_eq_true (P.isOver d) with hd | hd
  · exact ⟨_, h.apply_add_of_isOver hd hϑ, rfl, rfl⟩
  · exact ⟨_, h.apply_add_of_not_isOver hd hϑ, rfl, abs_neg _⟩

/-- A point of a diagonal of the window of a crossing lies on the curve. -/
theorem win_mem_range_of_abs_eq (h : IsLayout o D par step l) (c : P.Crossing) {p : E2}
    (hp : |p 0| = |p 1|) (hp1 : |p 1| ≤ 1) :
    (layoutWindows o D par l).win c p ∈ range (D 0) := by
  have hl := h.l_pos
  have hϑ : |l * p 1| ≤ l := by
    rw [abs_mul, abs_of_pos hl]
    nlinarith [abs_nonneg (p 1)]
  have hdiv : l * p 1 / l = p 1 := by field_simp
  rcases abs_eq_abs.1 hp with h0 | h0
  · refine ⟨par (overOut o c) + l * p 1, ?_⟩
    rw [h.apply_add_of_isOver (isOver_overOut o c) hϑ, overOut_fst, hdiv]
    congr 1
    ext i
    fin_cases i
    · exact h0.symm
    · rfl
  · refine ⟨par (underOut o c) + l * p 1, ?_⟩
    rw [h.apply_add_of_not_isOver (isOver_underOut o c) hϑ, underOut_fst, hdiv]
    congr 1
    ext i
    fin_cases i
    · exact h0.symm
    · rfl

/-- The points of the free part of the run of an outgoing dart lie in the middle part of no
window. -/
theorem notMem_zone_of_mem_Icc (h : IsLayout o D par step l) {d : P.Dart} (hd : o.out d = true)
    {θ : ℝ} (hθ : θ ∈ Icc (3 / 4 * l) (step d - 3 / 4 * l)) :
    D 0 (par d + θ) ∉ ⋃ c, (layoutWindows o D par l).win c '' zone := by
  have hl := h.l_pos
  have hstep := h.two_mul_le_step d hd
  intro hmem
  obtain ⟨c, hc⟩ := mem_iUnion.1 hmem
  obtain ⟨p, hp, hpe⟩ := hc
  have hpsq : p ∈ square := ⟨hp.1, hp.2.le.trans (by norm_num)⟩
  have hθ' : θ ∈ Ioo 0 (step d) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  rcases h.mem_square_run hd hθ' ⟨p, hpsq, hpe⟩ with ⟨hc, hle⟩ | ⟨hc, hle⟩
  · obtain ⟨p', hp', hp'1, -⟩ := h.exists_apply_add_eq_win d
      (show |θ| ≤ l by rw [abs_of_pos hθ'.1]; exact hle)
    rw [hc, ← hpe] at hp'
    rw [SeifertPicture.win_injective _ c hp'] at hp
    have h1 : |p' 1| < 3 / 4 := hp.2
    rw [hp'1, abs_of_pos (div_pos hθ'.1 hl), div_lt_iff₀ hl] at h1
    linarith [hθ.1]
  · obtain ⟨p', hp', hp'1, -⟩ := h.exists_apply_add_eq_win (P.edge d)
      (show |θ - step d| ≤ l by rw [abs_of_neg (by linarith [hθ'.2])]; linarith)
    rw [← h.apply_add_step hd, hc, ← hpe] at hp'
    rw [SeifertPicture.win_injective _ c hp'] at hp
    have h1 : |p' 1| < 3 / 4 := hp.2
    rw [hp'1, abs_of_neg (div_neg_of_neg_of_pos (by linarith [hθ'.2]) hl), ← neg_div,
      div_lt_iff₀ hl] at h1
    linarith [hθ.2]

/-- A point of the curve which lies in the middle part of no window lies on the free part of the
run of an outgoing dart. -/
theorem exists_mem_Icc_of_notMem_zone (h : IsLayout o D par step l) (hne : Nonempty P.Crossing)
    {θ : ℝ} (hθ : D 0 θ ∉ ⋃ c, (layoutWindows o D par l).win c '' zone) :
    ∃ d : P.Dart, o.out d = true ∧ ∃ θ' ∈ Icc (3 / 4 * l) (step d - 3 / 4 * l),
      D 0 θ = D 0 (par d + θ') := by
  have hl := h.l_pos
  obtain ⟨d, hd, θ', hθ', k, rfl⟩ := h.exists_run hne θ
  have hper : D 0 (par d + θ' + k * (2 * Real.pi)) = D 0 (par d + θ') :=
    (D.periodic 0).int_mul k _
  rw [hper] at hθ
  refine ⟨d, hd, θ', ⟨?_, ?_⟩, hper⟩
  · by_contra hlt
    have hlt' : θ' < 3 / 4 * l := not_le.1 hlt
    obtain ⟨p, hp, hp1, hp0⟩ := h.exists_apply_add_eq_win d
      (show |θ'| ≤ l by rw [abs_of_nonneg hθ'.1]; linarith)
    have hq : |θ' / l| < 3 / 4 := by
      rw [abs_of_nonneg (div_nonneg hθ'.1 hl.le), div_lt_iff₀ hl]
      exact hlt'
    exact hθ (mem_iUnion.2 ⟨d.1, p, ⟨by rw [hp0]; linarith, by rw [hp1]; exact hq⟩, hp.symm⟩)
  · by_contra hlt
    have hlt' : step d - 3 / 4 * l < θ' := not_le.1 hlt
    obtain ⟨p, hp, hp1, hp0⟩ := h.exists_apply_add_eq_win (P.edge d)
      (show |θ' - step d| ≤ l by rw [abs_of_neg (by linarith [hθ'.2])]; linarith)
    rw [← h.apply_add_step hd] at hp
    have hq : |(θ' - step d) / l| < 3 / 4 := by
      rw [abs_of_neg (div_neg_of_neg_of_pos (by linarith [hθ'.2]) hl), ← neg_div,
        div_lt_iff₀ hl]
      linarith
    exact hθ (mem_iUnion.2 ⟨(P.edge d).1, p, ⟨by rw [hp0]; linarith, by rw [hp1]; exact hq⟩,
      hp.symm⟩)

/-- The arc of the smoothing after the free arc of a dart lies on the two arcs of the model in
the next window. -/
theorem range_sideArc_true_subset (h : IsLayout o D par step l) (M : BandModel) (d : P.Dart) :
    range (sideArc o D par step l M (d, true)) ⊆
      (layoutWindows o D par l).win (P.edge d).1 '' (arcs M.ρ ∩ {p | |p 1| ≤ 3 / 4}) := by
  rcases Bool.eq_false_or_eq_true (P.isOver (P.edge d)) with hd | hd
  · rw [h.range_sideArc_true_of_isOver M hd]
    refine image_mono ?_
    rintro p ⟨hp0, hp1⟩
    refine ⟨?_, hp1⟩
    show |p 0| = M.ρ (p 1)
    rw [hp0, abs_neg, abs_of_pos (M.ρ_pos _)]
  · rw [h.range_sideArc_true_of_not_isOver M hd]
    refine image_mono ?_
    rintro p ⟨hp0, hp1⟩
    refine ⟨?_, hp1⟩
    show |p 0| = M.ρ (p 1)
    rw [hp0, abs_of_pos (M.ρ_pos _)]

/-- Every point of the two arcs of the model in the middle part of a window lies on the arc of
the smoothing after the free arc of an outgoing dart. -/
theorem exists_mem_range_sideArc_true (h : IsLayout o D par step l) (M : BandModel)
    (c : P.Crossing) {p : E2} (hp : p ∈ arcs M.ρ) (hp1 : |p 1| ≤ 3 / 4) :
    ∃ d : P.Dart, o.out d = true ∧
      (layoutWindows o D par l).win c p ∈ range (sideArc o D par step l M (d, true)) := by
  have hp' : |p 0| = M.ρ (p 1) := hp
  have isOver_opp : ∀ d : P.Dart, P.isOver (P.opp d) = P.isOver d := by
    intro d
    have h1 := P.isOver_rot d.1 (d.2 + 1)
    have h2 := P.isOver_rot d.1 d.2
    rw [h2, Bool.not_not, add_assoc, one_add_one_eq_two] at h1
    exact h1
  rcases (abs_eq (M.ρ_pos _).le).1 hp' with h0 | h0
  · refine ⟨P.edge (P.opp (underOut o c)), ?_, ?_⟩
    · rw [o.out_edge, o.out_opp, out_underOut]
      rfl
    · have hd : P.isOver (P.edge (P.edge (P.opp (underOut o c)))) = false := by
        rw [P.edge_edge, isOver_opp, isOver_underOut]
      rw [h.range_sideArc_true_of_not_isOver M hd, P.edge_edge]
      have hc : (P.opp (underOut o c)).1 = c := underOut_fst o c
      rw [hc]
      exact ⟨p, ⟨h0, hp1⟩, rfl⟩
  · refine ⟨P.edge (P.opp (overOut o c)), ?_, ?_⟩
    · rw [o.out_edge, o.out_opp, out_overOut]
      rfl
    · have hd : P.isOver (P.edge (P.edge (P.opp (overOut o c)))) = true := by
        rw [P.edge_edge, isOver_opp, isOver_overOut]
      rw [h.range_sideArc_true_of_isOver M hd, P.edge_edge]
      have hc : (P.opp (overOut o c)).1 = c := overOut_fst o c
      rw [hc]
      exact ⟨p, ⟨h0, hp1⟩, rfl⟩

/-- If the code has a crossing, the Seifert circles together consist of the sides of the outgoing
darts. -/
theorem iUnion_circle_eq_biUnion (h : IsLayout o D par step l) (M : BandModel)
    (hne : Nonempty P.Crossing) :
    ⋃ j, (layoutPicture o D par step l M).circle j =
      ⋃ x ∈ {x : P.Dart × Bool | o.out x.1 = true}, range (sideArc o D par step l M x) := by
  ext p
  simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj⟩
    rcases j with ⟨r, hr⟩ | i
    · rw [circle_inl D par step l M hr] at hj
      simp only [mem_iUnion, exists_prop, mem_ofPred_eq] at hj
      obtain ⟨x, hx, hp⟩ := hj
      exact ⟨x, hx.1, hp⟩
    · exact ((h.isEmpty_crossing_of_loops i).false hne.some).elim
  · rintro ⟨x, hx, hp⟩
    refine ⟨Sum.inl ⟨P.circleRoot (P.seifertResolution o) x.1,
      P.isFirstOnCircle_circleRoot _ _⟩, ?_⟩
    rw [circle_inl D par step l M]
    simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
    exact ⟨x, ⟨hx, rfl⟩, hp⟩

/-- A knot diagram whose code has no crossing has one component without crossings. -/
theorem loops_eq_one (h : IsLayout o D par step l) (hne : IsEmpty P.Crossing) : P.loops = 1 := by
  rw [h.isMarking.2.2.2.2.2.2]
  have : Unique {i : Fin 1 // ∀ t, D i t ∉ D.crossings} :=
    { default := ⟨0, fun t => h.notMem_crossings_of_isEmpty hne t⟩
      uniq := fun i => Subtype.ext (Subsingleton.elim _ _) }
  exact Nat.card_unique

/-- **The Seifert circles of a layout**: together they consist of the curve off the middle parts
of the windows and of the two arcs of the smoothing in the middle part of every window. -/
theorem iUnion_circle (h : IsLayout o D par step l) (M : BandModel) :
    ⋃ j, (layoutPicture o D par step l M).circle j =
      (range (D 0) \ ⋃ c, (layoutWindows o D par l).win c '' zone) ∪
        ⋃ c, (layoutWindows o D par l).win c '' (arcs M.ρ ∩ {p | |p 1| ≤ 3 / 4}) := by
  rcases isEmpty_or_nonempty P.Crossing with hne | hne
  · have hloops := h.loops_eq_one hne
    have hz : ⋃ c, (layoutWindows o D par l).win c '' zone = ∅ := iUnion_of_empty _
    have ha : ⋃ c, (layoutWindows o D par l).win c '' (arcs M.ρ ∩ {p | |p 1| ≤ 3 / 4}) = ∅ :=
      iUnion_of_empty _
    rw [hz, ha, sdiff_empty, union_empty]
    ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      rcases j with ⟨r, hr⟩ | i
      · exact (hne.false r.1).elim
      · rwa [circle_inr o D par step l M] at hj
    · intro hp
      exact ⟨Sum.inr ⟨0, by omega⟩, by rwa [circle_inr o D par step l M]⟩
  · rw [h.iUnion_circle_eq_biUnion M hne]
    ext p
    simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨d, b⟩, hd, hp⟩
      cases b
      · left
        rw [h.range_sideArc_false M hd] at hp
        obtain ⟨t, ht, rfl⟩ := hp
        have h1 := h.notMem_zone_of_mem_Icc hd (θ := t - par d)
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [add_sub_cancel] at h1
        exact ⟨mem_range_self _, h1⟩
      · right
        obtain ⟨q, hq, rfl⟩ := h.range_sideArc_true_subset M d hp
        exact mem_iUnion.2 ⟨_, q, hq, rfl⟩
    · rintro (⟨⟨θ, rfl⟩, hz⟩ | hq)
      · obtain ⟨d, hd, θ', hθ', he⟩ := h.exists_mem_Icc_of_notMem_zone hne hz
        refine ⟨(d, false), hd, ?_⟩
        rw [h.range_sideArc_false M hd, he]
        exact ⟨par d + θ', ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩, rfl⟩
      · obtain ⟨c, hc⟩ := mem_iUnion.1 hq
        obtain ⟨q, ⟨hqa, hq1⟩, rfl⟩ := hc
        obtain ⟨d, hd, hmem⟩ := h.exists_mem_range_sideArc_true M c hqa hq1
        exact ⟨(d, true), hd, hmem⟩

/-- Off the middle parts of the windows the Seifert circles are the curve. -/
theorem iUnion_circle_diff (h : IsLayout o D par step l) (M : BandModel) :
    (⋃ j, (layoutPicture o D par step l M).circle j) \
        ⋃ c, (layoutWindows o D par l).win c '' zone =
      range (D 0) \ ⋃ c, (layoutWindows o D par l).win c '' zone := by
  rw [h.iUnion_circle M, union_sdiff_distrib, sdiff_sdiff, union_self]
  refine union_eq_left.2 ?_
  rintro q ⟨hq, hqz⟩
  obtain ⟨c, hc⟩ := mem_iUnion.1 hq
  obtain ⟨p, ⟨hp, hp1⟩, rfl⟩ := hc
  have hp0 : |p 0| = M.ρ (p 1) := hp
  have hp1' : |p 1| ≤ 3 / 4 := hp1
  have h34 : 3 / 4 ≤ |p 1| := by
    by_contra hlt
    exact hqz (mem_iUnion.2 ⟨c, p, ⟨by rw [hp0]; exact (M.ρ_le _ hp1').trans (by norm_num),
      not_le.1 hlt⟩, rfl⟩)
  have hρ : M.ρ (p 1) = |p 1| := M.ρ_eq _ (by linarith)
  exact ⟨h.win_mem_range_of_abs_eq c (by rw [hp0, hρ]) (hp1'.trans (by norm_num)), hqz⟩

/-- Inside a window the Seifert circles are the two arcs of the smoothing. -/
theorem inter_win (h : IsLayout o D par step l) (M : BandModel) (c : P.Crossing) :
    (⋃ j, (layoutPicture o D par step l M).circle j) ∩
        (layoutWindows o D par l).win c '' square =
      (layoutWindows o D par l).win c '' (arcs M.ρ ∩ square) := by
  rw [h.iUnion_circle M]
  ext q
  constructor
  · rintro ⟨hq | hq, ⟨p, hp, rfl⟩⟩
    · obtain ⟨⟨θ, hθ⟩, hz⟩ := hq
      obtain ⟨d, hdc, ϑ, k, hϑ, rfl⟩ := h.exists_of_mem_square c θ (hθ ▸ ⟨p, hp, rfl⟩)
      have hper : D 0 (par d + ϑ + k * (2 * Real.pi)) = D 0 (par d + ϑ) :=
        (D.periodic 0).int_mul k _
      obtain ⟨p', hp', hp'1, hp'0⟩ := h.exists_apply_add_eq_win d hϑ
      rw [hper, hp', hdc] at hθ
      have hpp : p' = p := SeifertPicture.win_injective _ c hθ
      subst hpp
      refine ⟨p', ⟨?_, hp⟩, rfl⟩
      have h34 : 3 / 4 ≤ |p' 1| := by
        by_contra hlt
        exact hz (mem_iUnion.2 ⟨c, p', ⟨hp.1, not_le.1 hlt⟩, rfl⟩)
      show |p' 0| = M.ρ (p' 1)
      rw [M.ρ_eq _ (by linarith), hp'0, hp'1]
    · obtain ⟨c', hc'⟩ := mem_iUnion.1 hq
      obtain ⟨p', ⟨hp', hp'1⟩, he⟩ := hc'
      have hp'0 : |p' 0| = M.ρ (p' 1) := hp'
      have hp'1' : |p' 1| ≤ 3 / 4 := hp'1
      have hsq : p' ∈ square :=
        ⟨by rw [hp'0]; exact (M.ρ_le _ hp'1').trans (by norm_num), hp'1'.trans (by norm_num)⟩
      have hcc : c' = c := by
        by_contra hne
        exact (Set.disjoint_left.1 (h.win_disjoint hne)) ⟨p', hsq, he⟩ ⟨p, hp, rfl⟩
      subst hcc
      exact ⟨p', ⟨hp', hsq⟩, he⟩
  · rintro ⟨p, ⟨hp, hsq⟩, rfl⟩
    refine ⟨?_, ⟨p, hsq, rfl⟩⟩
    rcases le_or_gt |p 1| (3 / 4) with h1 | h1
    · exact Or.inr (mem_iUnion.2 ⟨c, p, ⟨hp, h1⟩, rfl⟩)
    · left
      have hp0 : |p 0| = M.ρ (p 1) := hp
      have hρ : M.ρ (p 1) = |p 1| := M.ρ_eq _ (by linarith)
      refine ⟨h.win_mem_range_of_abs_eq c (by rw [hp0, hρ]) hsq.2, ?_⟩
      intro hz
      obtain ⟨c', hc'⟩ := mem_iUnion.1 hz
      obtain ⟨p', hp', he⟩ := hc'
      by_cases hcc : c' = c
      · subst hcc
        rw [SeifertPicture.win_injective _ c' he] at hp'
        exact absurd hp'.2 (not_lt.2 h1.le)
      · exact (Set.disjoint_left.1 (h.win_disjoint hcc))
          ⟨p', ⟨hp'.1, hp'.2.le.trans (by norm_num)⟩, he⟩ ⟨p, hsq, rfl⟩

/-- The Seifert circles of the picture of a layout are pairwise disjoint. -/
theorem disjoint_circle (h : IsLayout o D par step l) (M : BandModel) :
    Pairwise fun j j' : P.Circle (P.seifertResolution o) =>
      Disjoint ((layoutPicture o D par step l M).circle j)
        ((layoutPicture o D par step l M).circle j') := by
  intro j j' hjj'
  rw [Set.disjoint_left]
  intro p hp hp'
  apply hjj'
  rcases isEmpty_or_nonempty P.Crossing with hne | hne
  · have hloops := h.loops_eq_one hne
    rcases j with ⟨r, hr⟩ | i
    · exact (hne.false r.1).elim
    rcases j' with ⟨r', hr'⟩ | i'
    · exact (hne.false r'.1).elim
    congr 1
    ext
    have := i.2
    have := i'.2
    omega
  · rcases j with ⟨r, hr⟩ | i
    swap
    · exact ((h.isEmpty_crossing_of_loops i).false hne.some).elim
    rcases j' with ⟨r', hr'⟩ | i'
    swap
    · exact ((h.isEmpty_crossing_of_loops i').false hne.some).elim
    rw [circle_inl D par step l M hr] at hp
    rw [circle_inl D par step l M hr'] at hp'
    simp only [mem_iUnion, exists_prop, mem_ofPred_eq] at hp hp'
    obtain ⟨x, ⟨hx, hxr⟩, s, hs⟩ := hp
    obtain ⟨y, ⟨hy, hyr⟩, t, ht⟩ := hp'
    have hrr : r = r' := by
      by_cases hxy : x = y
      · rw [← hxr, ← hyr, hxy]
      · rcases h.sideArc_eq_imp M hx hy hxy (hs.trans ht.symm) with ⟨h1, -, -⟩ | ⟨h1, -, -⟩
        · rw [← hxr, ← hyr, h1, circleRoot_sidePerm]
        · rw [← hxr, ← hyr, h1, circleRoot_sidePerm]
    subst hrr
    rfl

/-- Every Seifert circle has a point off the middle parts of the windows. -/
theorem exists_free (h : IsLayout o D par step l) (M : BandModel)
    (j : P.Circle (P.seifertResolution o)) :
    ∃ p ∈ (layoutPicture o D par step l M).circle j,
      p ∉ ⋃ c, (layoutWindows o D par l).win c '' zone := by
  rcases j with ⟨r, hr⟩ | i
  · have hd := out_outEnd o r
    have hstep := h.two_mul_le_step _ hd
    have hl := h.l_pos
    have hI : 3 / 4 * l ∈ Icc (3 / 4 * l) (step (outEnd o r) - 3 / 4 * l) :=
      ⟨le_rfl, by linarith⟩
    refine ⟨D 0 (par (outEnd o r) + 3 / 4 * l), ?_, h.notMem_zone_of_mem_Icc hd hI⟩
    rw [circle_inl D par step l M hr]
    simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
    refine ⟨(outEnd o r, false), (exists_pow_sidePerm_eq_iff hr _).1 ⟨0, rfl⟩, ?_⟩
    rw [h.range_sideArc_false M hd]
    exact ⟨_, ⟨le_rfl, by linarith⟩, rfl⟩
  · have hne : IsEmpty P.Crossing := h.isEmpty_crossing_of_loops i
    refine ⟨D 0 0, by rw [circle_inr o D par step l M]; exact mem_range_self _, ?_⟩
    rw [iUnion_of_empty]
    exact notMem_empty _

end IsLayout

end Knot.SeifertAlgorithm
