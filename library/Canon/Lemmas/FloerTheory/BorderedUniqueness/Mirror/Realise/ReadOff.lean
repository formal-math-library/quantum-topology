/-
The code read off the diagram of a realisable code.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Nice

/-!
# The code of the diagram

The charts at the crossings and the middle of the face of the base point show the diagram of a
realisable code to have that code.  An arc is pushed off along the two axes of the big squares of
the corners beside it.

## Main results

* `FloerTheory.BorderedUniqueness.Realise.isBorderedCodeAt_diagram`: the code is read off.
-/

noncomputable section

open Set Function Equiv Metric Complex BorderedFloer BorderedFloer.CodeGluing
  BorderedFloer.AnalyticDiagramTest HeegaardFloer
open scoped Real

namespace FloerTheory.BorderedUniqueness.Realise

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  (h : IsRealisableCode p₀ edge low up P) {ρ : Perm (Fin m × ZMod 4)}
  (hρ : IsSlit (facePerm edge h.involutive_edge) ρ P (P.image (faceOf edge)).card)

theorem pt_side_first (d : Fin m × ZMod 4) (u : Icc (0 : ℝ) 1) :
    (slitSquares h ρ).pt ((slitSquares h ρ).side ((d, 0), 0) u) =
      bigPt (facePerm edge h.involutive_edge) (facePerm edge h.involutive_edge * ρ) d (u : ℝ) := by
  rw [show ((u : ℝ) : ℂ) = toBig 0 (sidePoint 0 u) by
      refine Complex.ext ?_ ?_ <;> simp [toBig, sidePoint, turn_zero] <;> ring,
    bigPt_toBig d 0 (sidePoint_mem 0 u.2)]
  rfl

/-- A point near a crossing in the direction of an end. -/
theorem symm_ray (d : Fin m × ZMod 4) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (((codeChart h ρ d.1).symm (r * I ^ d.2.val) : (univ : Set (slitSquares h ρ).Space)) :
        (slitSquares h ρ).Space) =
      bigPt (facePerm edge h.involutive_edge) (facePerm edge h.involutive_edge * ρ) d
        ((r / 4 : ℝ) : ℂ) := by
  rw [codeChart_symm, mul_comm, show I ^ d.2.val = turn d.2 from rfl,
    symm_turn_mul d.1 d.2 (by simpa using hr.1.le) (by simp)
      (by rw [norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2)]
  push_cast
  rfl

theorem iUnion_alpha_union_arc :
    ((⋃ i, range ((diagram h ρ hρ).alpha i)) ∪
        ⋃ s : Fin 2, range ((diagram h ρ hρ).arc s.rev)) = (diagram h ρ hρ).alphaSet := by
  have hrev : (⋃ s : Fin 2, range ((diagram h ρ hρ).arc s.rev)) =
      ⋃ t, range ((diagram h ρ hρ).arc t) :=
    Fin.rev_surjective.iUnion_comp fun t => range ((diagram h ρ hρ).arc t)
  have hp : (diagram h ρ hρ).puncture ∈ ⋃ t, range ((diagram h ρ hρ).arc t) :=
    mem_iUnion.2 ⟨0, 1, ((diagram h ρ hρ).arc_spec.1 0).2.1⟩
  rw [hrev, AnalyticBorderedDiagram.alphaSet, union_assoc,
    union_eq_self_of_subset_left (singleton_subset_iff.2 (mem_union_right _ hp))]

theorem iUnion_beta_cast :
    (⋃ j : Fin (g + 1), range ((diagram h ρ hρ).beta (Fin.cast (add_comm g 1) j))) =
      (diagram h ρ hρ).betaSet :=
  (finCongr (add_comm g 1)).surjective.iUnion_comp fun j => range ((diagram h ρ hρ).beta j)

theorem range_arc_rev (s : Fin 2) : range ((diagram h ρ hρ).arc s.rev) =
    curveSet h.involutive_edge (facePerm edge h.involutive_edge * ρ)
      (endsOf p₀ low up (Sum.inl (Sum.inr s))) := by
  show range (curveOf h ρ (Sum.inl (Sum.inr s.rev.rev))) = _
  rw [Fin.rev_rev]
  exact range_codeCurve h _

/-- The loops leave the extra point along their first ends. -/
theorem exists_arc_start (s : Fin 2) : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
    (diagram h ρ hρ).arc s.rev (Circle.exp (2 * Real.pi * -t)) =
      (((codeChart h ρ p₀).symm (r * I ^ ((s.val : ZMod 4)).val) :
        (univ : Set (slitSquares h ρ).Space)) : (slitSquares h ρ).Space) := by
  set S := slitSquares h ρ
  set c : Sub m × ZMod 4 := ((startEnd h (Sum.inl (Sum.inr s)), 0), 0)
  have hL : (0 : ℝ) < S.length c := by exact_mod_cast S.length_pos c
  refine ⟨1 / (4 * S.length c), by positivity, fun t ht => ⟨4 * S.length c * t, ?_, ?_⟩⟩
  · refine ⟨by have := ht.1; positivity, ?_⟩
    have := mul_lt_mul_of_pos_left ht.2 (show (0 : ℝ) < 4 * S.length c by positivity)
    rwa [mul_one_div, div_self (by positivity)] at this
  · have hlt : 4 * S.length c * t < 1 := by
      have := mul_lt_mul_of_pos_left ht.2 (show (0 : ℝ) < 4 * S.length c by positivity)
      rwa [mul_one_div, div_self (by positivity)] at this
    have hpos : 0 < S.length c * t := mul_pos hL ht.1
    show curveOf h ρ (Sum.inl (Sum.inr s.rev.rev)) _ = _
    rw [Fin.rev_rev, curveOf, codeCurve, SquareGluing.circle_exp,
      show -((S.length c : ℝ) / (2 * π)) * (2 * π * -t) = S.length c * t by field_simp,
      S.line_eq 0 (by simp only [Int.cast_zero, sub_zero]; constructor <;> linarith)]
    simp only [zpow_zero, Equiv.Perm.coe_one, id_eq, Int.cast_zero, sub_zero]
    rw [symm_ray h (p₀, (s.val : ZMod 4)) ⟨by linarith, hlt⟩, pt_side_first]
    congr 1
    push_cast
    ring

/-- The middle of the face of the base point. -/
def baseMiddle : (slitSquares h ρ).Space :=
  bigPt (facePerm edge h.involutive_edge) (facePerm edge h.involutive_edge * ρ) (p₀, 0) (2 + 2 * I)

include hρ in
theorem region_baseMiddle :
    region univ ((diagram h ρ hρ).alphaSet ∪ (diagram h ρ hρ).betaSet) (baseMiddle h) =
      regionSet h.involutive_edge ρ P (p₀, 0) := by
  rw [alphaSet_union_betaSet_diagram]
  exact region_eq h hρ (regionSet_nonempty h hρ (p₀, 0))

/-- An arc pushed to the side, along the real axis of the square at its first end and down the
imaginary axis of the next. -/
def pushedArc (d : Fin m × ZMod 4) (t s : ℝ) : (slitSquares h ρ).Space :=
  if t ≤ 1 / 2 then
    bigPt (facePerm edge h.involutive_edge) (facePerm edge h.involutive_edge * ρ) d
      (((4 * t + (1 - 2 * t) * (s / 8) : ℝ) : ℂ) + ((s / 8 : ℝ) : ℂ) * I)
  else
    bigPt (facePerm edge h.involutive_edge) (facePerm edge h.involutive_edge * ρ)
      (facePerm edge h.involutive_edge d)
      (((s / 8 : ℝ) : ℂ) + ((4 - 4 * t + (2 * t - 1) * (s / 8) : ℝ) : ℂ) * I)

theorem continuousOn_pushedArc (d : Fin m × ZMod 4) :
    ContinuousOn (uncurry (pushedArc h (ρ := ρ) d)) (Icc 0 1 ×ˢ Icc 0 1) := by
  unfold Function.uncurry pushedArc
  refine ContinuousOn.if (fun x hx => ?_)
    (((continuous_bigPt d).comp (by fun_prop)).continuousOn)
    (((continuous_bigPt _).comp (by fun_prop)).continuousOn)
  have ht : x.1 = 1 / 2 :=
    frontier_le_subset_eq continuous_fst continuous_const hx.2
  rw [ht]
  norm_num
  convert bigPt_near (ν := facePerm edge h.involutive_edge)
    (σ := facePerm edge h.involutive_edge * ρ) d (v := x.2 / 8)
    ⟨by linarith [hx.1.2.1], by linarith [hx.1.2.2]⟩ using 2 <;> push_cast <;> ring

theorem bigPt_real_notMem_range (d : Fin m × ZMod 4) {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) 2) :
    bigPt (facePerm edge h.involutive_edge) (facePerm edge h.involutive_edge * ρ) d (v : ℂ) ∉
      range (codePoint h ρ) := by
  rintro ⟨p, hp⟩
  have e : bigPt (facePerm edge h.involutive_edge) (facePerm edge h.involutive_edge * ρ) d (v : ℂ) =
      bigPt (facePerm edge h.involutive_edge) (facePerm edge h.involutive_edge * ρ) (p, 0)
        ((0 : ℝ) : ℂ) := by simpa [codePoint] using hp.symm
  exact hv.1.ne' (bigPt_real_eq ⟨hv.1.le, hv.2⟩ (by norm_num) e).1

/-- The right half of a pushed arc, on the axis. -/
theorem pushedArc_zero_right (d : Fin m × ZMod 4) {t : ℝ} (ht : t ∈ Ioc (1 / 2 : ℝ) 1) :
    pushedArc h (ρ := ρ) d t 0 =
      bigPt (facePerm edge h.involutive_edge) (facePerm edge h.involutive_edge * ρ) (edge d)
        ((4 - 4 * t : ℝ) : ℂ) := by
  rw [pushedArc, if_neg (not_le.2 ht.1)]
  have e := bigPt_axis (ν := facePerm edge h.involutive_edge)
    (σ := facePerm edge h.involutive_edge * ρ) (facePerm edge h.involutive_edge d)
    (v := 4 - 4 * t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simp only [facePerm_apply, faceNext, sub_add_cancel, Prod.mk.eta] at e ⊢
  rw [← e]
  congr 1
  push_cast
  ring

include hρ in
/-- **The code is read off the diagram.** -/
theorem isBorderedCodeAt_diagram :
    IsBorderedCodeAt univ (fun i => (diagram h ρ hρ).alpha i)
      (fun j => (diagram h ρ hρ).beta (Fin.cast (add_comm g 1) j))
      (fun s : Fin 2 => (diagram h ρ hρ).arc s.rev)
      p₀ edge low up P (codePoint h ρ) (codeChart h ρ) (baseMiddle h) := by
  have : ConnectedSpace (slitSquares h ρ).Space := connectedSpace_codeSquares h hρ
  have hA := iUnion_alpha_union_arc h hρ
  have hB := iUnion_beta_cast h hρ
  simp only [IsBorderedCodeAt, hA, hB]
  have hl1 : ∀ s : Fin 2, (diagram h ρ hρ).arc s.rev 1 = codePoint h ρ p₀ :=
    fun s => ((diagram h ρ hρ).arc_spec.1 s.rev).2.1
  have hcurves : ∀ y, y ∈ (diagram h ρ hρ).alphaSet ∪ (diagram h ρ hρ).betaSet ↔
      y ∈ curveSet h.involutive_edge (facePerm edge h.involutive_edge * ρ) univ := fun y => by
    rw [alphaSet_union_betaSet_diagram]
  refine ⟨⟨bigPt_zero_injective, (hl1 0).symm, fun hp => ?_, fun y => ?_⟩, fun p hp => ?_,
    fun p => ⟨?_, codeChart_zero p, fun z hz => ⟨?_, ?_, fun e => ?_, fun e => ?_⟩⟩, ?_, ?_,
    fun d => ⟨h.edge_edge d, h.edge_ne d, pushedArc h d, continuousOn_pushedArc h d, ?_, ?_,
      fun t ht => ?_, ?_, ?_, fun s hs => ⟨?_, ?_, fun t ht => ?_⟩⟩, ?_, fun d => ?_⟩
  · rw [← codeChart_zero, symm_mem_beta_iff h hρ p₀ (mem_ball_self one_pos)] at hp
    simp [IsAlphaEnd] at hp
  · rw [mem_crossings_iff h hρ y,
      show curveOf h ρ (Sum.inl (Sum.inr (Fin.rev (0 : Fin 2)).rev)) 1 = codePoint h ρ p₀ from
        hl1 0]
    constructor
    · rintro ⟨p, rfl⟩
      by_cases hp : p = p₀
      exacts [Or.inl (congrArg (codePoint h ρ) hp), Or.inr ⟨p, hp, rfl⟩]
    · rintro (rfl | ⟨p, -, rfl⟩) <;> exact mem_range_self _
  · obtain ⟨h0, h1⟩ := isAlphaEnd_iff_of_ne (p₀ := p₀) hp
    constructor
    · have hm : codePoint h ρ p ∈ range (curveOf h ρ (Sum.inl (low p))) := by
        rw [curveOf, range_codeCurve h]
        exact bigPt_zero_mem_curveSet (d := (p, 0))
          (mem_endsOf_inl.2 ⟨h0, by simp [alphaLabel, hp]⟩)
      obtain ⟨u, hu⟩ := hm
      refine ⟨u, ?_⟩
      rcases hx : low p with i | s
      · simp only [Sum.elim_inl]; rw [hx] at hu; exact hu
      · simp only [Sum.elim_inr]; rw [hx] at hu
        show curveOf h ρ (Sum.inl (Sum.inr s.rev.rev)) u = _
        rw [Fin.rev_rev]; exact hu
    · have hm : codePoint h ρ p ∈ range (curveOf h ρ (Sum.inr (up p))) := by
        rw [curveOf, range_codeCurve h]
        exact bigPt_zero_mem_curveSet (d := (p, 1)) (mem_endsOf_inr.2 ⟨h1, rfl⟩)
      exact hm
  · rw [codeChart, FloerAnalysis.CornerChart.onUniv]
    simp [(crossingChart_spec h.involutive_edge (facePerm edge h.involutive_edge * ρ) p).2.1]
  · split_ifs with hp
    · rw [range_arc_rev h hρ 0, hp, codeChart_symm, symm_mem_curveSet_iff
        (fun d hd => edge_mem_endsOf h hd) (fun d hd => add_two_mem_endsOf hd) hz]
      simp +decide [mem_endsOf_inl, IsAlphaEnd, alphaLabel]
    · rw [symm_mem_sets_iff h hρ p hz]
      simp [(isAlphaEnd_iff_of_ne hp).1, (isAlphaEnd_iff_of_ne hp).2]
  · split_ifs with hp
    · rw [range_arc_rev h hρ 1, hp, codeChart_symm, symm_mem_curveSet_iff
        (fun d hd => edge_mem_endsOf h hd) (fun d hd => add_two_mem_endsOf hd) hz]
      simp +decide [mem_endsOf_inl, IsAlphaEnd, alphaLabel]
    · rw [symm_mem_beta_iff h hρ p hz]
      simp [(isAlphaEnd_iff_of_ne hp).1, (isAlphaEnd_iff_of_ne hp).2]
  · rw [e, symm_mem_sets_iff h hρ p₀ hz]
    simp [IsAlphaEnd]
  · rw [e, symm_mem_beta_iff h hρ p₀ hz]
    simp [IsAlphaEnd]
  · obtain ⟨ε₀, hε₀, H₀⟩ := exists_arc_start h hρ 0
    obtain ⟨ε₁, hε₁, H₁⟩ := exists_arc_start h hρ 1
    refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun t ht => ⟨?_, ?_⟩⟩
    · obtain ⟨r, hr, e⟩ := H₀ t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
      exact ⟨r, hr, by simpa using e⟩
    · obtain ⟨r, hr, e⟩ := H₁ t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
      refine ⟨r, hr, e.trans ?_⟩
      simp [show (1 : ZMod 4).val = 1 from rfl]
  · exact areCoherentlyOriented_crossingChart
  · show pushedArc h d 0 0 = _
    rw [pushedArc, if_pos (by norm_num)]
    simp only [mul_zero, zero_div, sub_zero, add_zero, ofReal_zero, zero_mul]
    exact bigPt_zero d.1 d.2
  · show pushedArc h d 1 0 = _
    rw [pushedArc_zero_right h d ⟨by norm_num, le_rfl⟩]
    norm_num
    exact bigPt_zero _ _
  · rw [hcurves]
    rcases le_or_gt t (1 / 2) with h' | h'
    · have e : pushedArc h (ρ := ρ) d t 0 = bigPt (facePerm edge h.involutive_edge)
          (facePerm edge h.involutive_edge * ρ) d ((4 * t : ℝ) : ℂ) := by
        rw [pushedArc, if_pos h']
        simp
      rw [e]
      exact ⟨(mem_curveSet_univ (by simp [bigSquare]; constructor <;> linarith [ht.1])).2
        (Or.inr (by simp)), bigPt_real_notMem_range h d ⟨by linarith [ht.1], by linarith⟩⟩
    · rw [pushedArc_zero_right h d ⟨h', ht.2.le⟩]
      exact ⟨(mem_curveSet_univ (by simp [bigSquare]; constructor <;> linarith [ht.2])).2
        (Or.inr (by simp)), bigPt_real_notMem_range h _ ⟨by linarith [ht.2], by linarith⟩⟩
  · refine ⟨1 / 32, by norm_num, fun t ht => ⟨16 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩⟩
    rw [symm_ray h d ⟨by linarith [ht.1], by linarith [ht.2]⟩, pushedArc,
      if_pos (by linarith [ht.2])]
    congr 1
    simp
    ring
  · refine ⟨1 / 32, by norm_num, fun t ht =>
      ⟨16 * (1 - t), ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩⟩
    rw [symm_ray h (edge d) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      pushedArc_zero_right h d ⟨by linarith [ht.1], ht.2.le⟩]
    congr 2
    ring
  · rw [codeChart, cornerSet_crossingChart, pushedArc, if_pos (by norm_num)]
    refine ⟨((s / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * I,
      ⟨by simp; linarith [hs.1], by simp; linarith [hs.1], ?_⟩, ?_⟩
    · rw [Complex.norm_def, Real.sqrt_lt' one_pos]
      simp [Complex.normSq_apply]
      nlinarith [hs.1, hs.2]
    · show bigPt _ _ (d.1, d.2) _ = _
      congr 1
      push_cast
      ring
  · rw [codeChart, cornerSet_crossingChart, pushedArc, if_neg (by norm_num)]
    refine ⟨((s / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * I,
      ⟨by simp; linarith [hs.1], by simp; linarith [hs.1], ?_⟩, ?_⟩
    · rw [Complex.norm_def, Real.sqrt_lt' one_pos]
      simp [Complex.normSq_apply]
      nlinarith [hs.1, hs.2]
    · show bigPt _ _ (faceNext edge d) _ = _
      congr 1
      push_cast
      ring
  · refine ⟨trivial, fun hm => ?_⟩
    rw [hcurves, pushedArc] at hm
    split_ifs at hm with h'
    · have h1 : 0 ≤ (1 - 2 * t) * (s / 8) := mul_nonneg (by linarith) (by linarith [hs.1])
      have h2 : (1 - 2 * t) * (s / 8) ≤ (1 - 2 * t) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by linarith)
      have hpos : 0 < 4 * t + (1 - 2 * t) * (s / 8) := by
        rcases ht.1.eq_or_lt with rfl | h0
        · simp; linarith [hs.1]
        · linarith
      rw [mem_curveSet_univ (by simp [bigSquare]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
        linarith [hs.1, hs.2, ht.1])] at hm
      simp at hm
      rcases hm with hm | hm <;> linarith [hs.1]
    · have h1 : 0 ≤ (2 * t - 1) * (s / 8) := mul_nonneg (by linarith) (by linarith [hs.1])
      have h2 : (2 * t - 1) * (s / 8) ≤ (2 * t - 1) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by linarith)
      have hpos : 0 < 4 - 4 * t + (2 * t - 1) * (s / 8) := by
        rcases ht.2.eq_or_lt with rfl | h0
        · norm_num; linarith [hs.1]
        · linarith
      rw [mem_curveSet_univ (by simp [bigSquare]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
        linarith [hs.1, hs.2, ht.2])] at hm
      simp at hm
      rcases hm with hm | hm <;> linarith [hs.1]
  · rw [region_baseMiddle h hρ]
    exact (cornerSet_subset_regionSet_iff h hρ (p₀, 0) (p₀, 0)).2 rfl
  · rw [region_baseMiddle h hρ, cornerSet_subset_regionSet_iff h hρ]
    by_cases hd : d ∈ P <;> simp [faceKey, hd, h.base_mem]

end FloerTheory.BorderedUniqueness.Realise

end
