/-
The bordered diagram of a realisable code.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.BorderedFloer.TorusDiagrams
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Genus
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Labels

/-!
# The bordered diagram of a realisable code

The glued squares of a realisable code, with its curves and with the chart at the extra point
turned by an eighth of a turn, make a bordered diagram for the reversed torus circle.

## Main definitions

* `FloerTheory.BorderedUniqueness.Realise.diagram`: the diagram.

## Main results

* `FloerTheory.BorderedUniqueness.Realise.alphaSet_diagram`, `betaSet_diagram`: its curves.
-/

noncomputable section

open Set Function Equiv Metric Complex BorderedFloer BorderedFloer.CodeGluing
  BorderedFloer.AnalyticDiagramTest HeegaardFloer
open scoped Real Manifold ContDiff

namespace FloerTheory.BorderedUniqueness

/-- The other end of an arc is an involution. -/
theorem IsRealisableCode.involutive_edge {m g : ℕ} {p₀ : Fin m}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
    {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
    (h : IsRealisableCode p₀ edge low up P) : Involutive edge :=
  h.edge_edge

namespace Realise

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- The glued squares of a realisable code with joined marked faces. -/
abbrev slitSquares (h : IsRealisableCode p₀ edge low up P) (ρ : Perm (Fin m × ZMod 4)) :
    SquareGluing (Sub m) :=
  codeSquares h.involutive_edge (facePerm edge h.involutive_edge * ρ)

/-- An eighth of a turn clockwise. -/
def eighthTurn : ℂ ≃ₜ ℂ :=
  Homeomorph.mulLeft₀ (Complex.exp ((-(π / 4) : ℝ) * Complex.I)) (Complex.exp_ne_zero _)

theorem norm_eighthTurn (z : ℂ) : ‖eighthTurn z‖ = ‖z‖ := by
  simp [eighthTurn, Complex.norm_exp]

theorem norm_eighthTurn_symm (z : ℂ) : ‖eighthTurn.symm z‖ = ‖z‖ := by
  rw [← norm_eighthTurn, eighthTurn.apply_symm_apply]

/-- The directions of the ends of the arcs. -/
def endAngle (q : Fin (4 * 1)) : ℝ :=
  -(π / 4 + (q : ℝ) * (π / 2))

theorem exp_endAngle (q : Fin (4 * 1)) :
    Complex.exp ((endAngle q : ℂ) * Complex.I) = eighthTurn ((-I) ^ q.val) := by
  have e : Complex.exp (((-(π / 2) : ℝ) : ℂ) * I) = -I := by
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [eighthTurn, Homeomorph.coe_mulLeft₀, ← e, ← Complex.exp_nat_mul]
  beta_reduce
  rw [← Complex.exp_add]
  congr 1
  simp only [endAngle]
  push_cast
  ring

/-- A point of an axis is its distance times a direction of that axis. -/
theorem re_im_eq_zero_iff (u : ℂ) :
    (u.im = 0 ↔ u = ‖u‖ * (-I) ^ 0 ∨ u = ‖u‖ * (-I) ^ 2) ∧
      (u.re = 0 ↔ u = ‖u‖ * (-I) ^ 1 ∨ u = ‖u‖ * (-I) ^ 3) := by
  simp only [pow_zero, mul_one, pow_one, neg_sq, I_sq,
    show (-I) ^ 3 = I by rw [pow_succ, neg_sq, I_sq]; ring]
  refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · rw [← Complex.re_add_im u, h]
    simp only [ofReal_zero, zero_mul, add_zero, norm_real, Real.norm_eq_abs]
    rcases le_total 0 u.re with h' | h'
    · exact Or.inl (by rw [abs_of_nonneg h'])
    · exact Or.inr (by rw [abs_of_nonpos h']; push_cast; ring)
  · rintro (h | h) <;> rw [h] <;> simp
  · rw [← Complex.re_add_im u, h]
    simp only [ofReal_zero, zero_add, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs]
    rcases le_total 0 u.im with h' | h'
    · exact Or.inr (by rw [abs_of_nonneg h'])
    · exact Or.inl (by rw [abs_of_nonpos h']; push_cast; ring)
  · rintro (h | h) <;> rw [h] <;> simp

variable (h : IsRealisableCode p₀ edge low up P) (ρ : Perm (Fin m × ZMod 4))

/-- The chart at the puncture. -/
def endChartOf : OpenPartialHomeomorph (slitSquares h ρ).Space ℂ :=
  (crossingChart h.involutive_edge (facePerm edge h.involutive_edge * ρ) p₀).transHomeomorph eighthTurn

/-- A curve of the code on the glued squares. -/
def curveOf (c : CodeCurve g) : Circle → (slitSquares h ρ).Space :=
  codeCurve h.involutive_edge (facePerm edge h.involutive_edge * ρ) h c

/-- The puncture. -/
def punctureOf : (slitSquares h ρ).Space :=
  bigPt (facePerm edge h.involutive_edge) (facePerm edge h.involutive_edge * ρ) (p₀, 0) 0

variable {h ρ}

theorem endChartOf_symm (z : ℂ) : (endChartOf h ρ).symm z =
    (crossingChart h.involutive_edge (facePerm edge h.involutive_edge * ρ) p₀).symm (eighthTurn.symm z) :=
  rfl

theorem pt_vert_end (d : Fin m × ZMod 4) :
    (slitSquares h ρ).pt ((slitSquares h ρ).vert ((d, 0), 0)) =
      bigPt (facePerm edge h.involutive_edge) (facePerm edge h.involutive_edge * ρ) d 0 := by
  rw [show (0 : ℂ) = toBig 0 (sidePoint 0 0) by
      simp [toBig, sidePoint, turn_zero]; ring,
    bigPt_toBig d 0 (sidePoint_mem 0 (by norm_num))]
  rfl

theorem curveOf_one (c : CodeCurve g) : curveOf h ρ c 1 =
    bigPt (facePerm edge h.involutive_edge) (facePerm edge h.involutive_edge * ρ) (startEnd h c) 0 := by
  rw [← Circle.exp_zero, curveOf, codeCurve, SquareGluing.circle_exp, mul_zero,
    show (0 : ℝ) = ((0 : ℤ) : ℝ) by simp, SquareGluing.line_intCast, zpow_zero]
  exact pt_vert_end _

theorem disjoint_endChartOf (c : CodeCurve g) (hc : ∀ d ∈ endsOf p₀ low up c, d.1 ≠ p₀) :
    Disjoint (range (curveOf h ρ c)) (endChartOf h ρ).source := by
  rw [curveOf, range_codeCurve h, endChartOf, OpenPartialHomeomorph.transHomeomorph_source]
  refine disjoint_right.2 fun x hx hxc => ?_
  set χ := crossingChart h.involutive_edge (facePerm edge h.involutive_edge * ρ) p₀
  have hz := χ.map_source hx
  rw [(crossingChart_spec _ _ p₀).2.1] at hz
  rw [← χ.left_inv hx, symm_mem_curveSet_iff (fun d hd => edge_mem_endsOf h hd)
    (fun d hd => add_two_mem_endsOf hd) hz] at hxc
  rcases hxc with ⟨-, hd⟩ | ⟨-, hd⟩ <;> exact hc _ hd rfl

theorem ne_base_of_alphaCircle {i : Fin g} {d : Fin m × ZMod 4}
    (hd : d ∈ endsOf p₀ low up (Sum.inl (Sum.inl i))) : d.1 ≠ p₀ := fun e => by
  simpa [alphaLabel, e] using (mem_endsOf_inl.1 hd).2

theorem ne_base_of_beta {j : Fin (g + 1)} {d : Fin m × ZMod 4}
    (hd : d ∈ endsOf p₀ low up (Sum.inr j)) : d.1 ≠ p₀ := fun e =>
  (mem_endsOf_inr.1 hd).1 (Or.inl e)

theorem eq_base_of_alpha_neighbours {x y : Fin g ⊕ Fin 2} {d : Fin m × ZMod 4}
    (hd : d ∈ endsOf p₀ low up (Sum.inl x))
    (hd' : (d.1, d.2 + 1) ∈ endsOf p₀ low up (Sum.inl y)) : d.1 = p₀ := by
  have h1 := (mem_endsOf_inl.1 hd).1
  have h2 := (mem_endsOf_inl.1 hd').1
  obtain ⟨p, j⟩ := d
  rcases zmod_four_cases j with rfl | rfl | rfl | rfl <;>
    simp +decide [IsAlphaEnd] at h1 h2 ⊢ <;> first | exact h1 | exact h2

theorem not_beta_neighbours {j j' : Fin (g + 1)} {d : Fin m × ZMod 4}
    (hd : d ∈ endsOf p₀ low up (Sum.inr j)) :
    (d.1, d.2 + 1) ∉ endsOf p₀ low up (Sum.inr j') := fun hd' => by
  have h1 := (mem_endsOf_inr.1 hd).1
  have h2 := (mem_endsOf_inr.1 hd').1
  obtain ⟨p, i⟩ := d
  rcases zmod_four_cases i with rfl | rfl | rfl | rfl <;> simp +decide [IsAlphaEnd] at h1 h2

theorem disjoint_range_alpha (i : Fin g) (x : Fin g ⊕ Fin 2) (hne : x ≠ Sum.inl i) :
    Disjoint (range (curveOf h ρ (Sum.inl x))) (range (curveOf h ρ (Sum.inl (Sum.inl i)))) := by
  simp only [curveOf, range_codeCurve h]
  refine disjoint_left.2 fun y hy hy' => ?_
  obtain ⟨d, hd, hd', -⟩ := exists_crossing_of_mem h
    (fun e => hne (Sum.inl_injective e)) hy hy'
  have hbase := eq_base_of_alpha_neighbours hd hd'
  exact ne_base_of_alphaCircle hd' hbase

theorem transverse_curveOf (x : Fin g ⊕ Fin 2) (j : Fin (g + 1)) {s t : Circle}
    (e : curveOf h ρ (Sum.inl x) s = curveOf h ρ (Sum.inr j) t) :
    ((starRingEnd ℂ) (velocity (curveOf h ρ (Sum.inl x)) s) *
      velocity (curveOf h ρ (Sum.inr j)) t).im ≠ 0 := by
  have hx : curveOf h ρ (Sum.inl x) s ∈ range (curveOf h ρ (Sum.inl x)) := mem_range_self s
  have hy : curveOf h ρ (Sum.inl x) s ∈ range (curveOf h ρ (Sum.inr j)) := e ▸ mem_range_self t
  simp only [curveOf, range_codeCurve h] at hx hy
  obtain ⟨d, hd, hd', hp⟩ := exists_crossing_of_mem h (by simp) hx hy
  exact (isCurveClass_endsOf h (Sum.inl x)).transverse (isCurveClass_endsOf h (Sum.inr j))
    h.edge_ne (startEnd_mem h _) (startEnd_mem h _) hd hd' hp (e.symm.trans hp)

theorem iUnion_range_curveOf_inl :
    ({punctureOf h ρ} ∪ (⋃ i, range (curveOf h ρ (Sum.inl (Sum.inl i))))) ∪
        ⋃ t : Fin 2, range (curveOf h ρ (Sum.inl (Sum.inr t.rev))) =
      curveSet h.involutive_edge (facePerm edge h.involutive_edge * ρ) {d | IsAlphaEnd p₀ d} := by
  have hsub : ∀ x, curveSet h.involutive_edge (facePerm edge h.involutive_edge * ρ)
      (endsOf p₀ low up (Sum.inl x)) ⊆
      curveSet h.involutive_edge (facePerm edge h.involutive_edge * ρ) {d | IsAlphaEnd p₀ d} :=
    fun x => curveSet_mono fun d hd => (mem_endsOf_inl.1 hd).1
  simp only [curveOf, range_codeCurve h]
  refine subset_antisymm (union_subset (union_subset ?_ (iUnion_subset fun i => hsub _))
    (iUnion_subset fun t => hsub _)) fun y hy => ?_
  · exact singleton_subset_iff.2 (bigPt_zero_mem_curveSet (d := (p₀, 0)) (Or.inl rfl))
  · obtain ⟨d, hd, hy⟩ := mem_iUnion₂.1 hy
    rcases hl : alphaLabel p₀ low d with i | t
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨d, mem_endsOf_inl.2 ⟨hd, hl⟩, hy⟩⟩))
    · exact Or.inr (mem_iUnion.2 ⟨t.rev, mem_iUnion₂.2 ⟨d,
        mem_endsOf_inl.2 ⟨hd, by rw [hl, Fin.rev_rev]⟩, hy⟩⟩)

theorem iUnion_range_curveOf_inr :
    (⋃ j : Fin (1 + g), range (curveOf h ρ (Sum.inr (Fin.cast (add_comm 1 g) j)))) =
      curveSet h.involutive_edge (facePerm edge h.involutive_edge * ρ) {d | ¬IsAlphaEnd p₀ d} := by
  simp only [curveOf, range_codeCurve h]
  refine subset_antisymm
    (iUnion_subset fun j => curveSet_mono fun d hd => (mem_endsOf_inr.1 hd).1) fun y hy => ?_
  obtain ⟨d, hd, hy⟩ := mem_iUnion₂.1 hy
  exact mem_iUnion.2 ⟨Fin.cast (add_comm g 1) (up d.1),
    mem_iUnion₂.2 ⟨d, mem_endsOf_inr.2 ⟨hd, rfl⟩, hy⟩⟩

theorem arc_rays_curveOf (i : Fin (2 * 1)) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    (endChartOf h ρ).symm z ∈ range (curveOf h ρ (Sum.inl (Sum.inr i.rev))) ↔
      z = 0 ∨ ∃ q, torusCircle.reverse.matching q = i ∧
        z = (‖z‖ : ℂ) * Complex.exp ((endAngle q : ℂ) * Complex.I) := by
  obtain ⟨u, rfl⟩ : ∃ u, z = eighthTurn u :=
    ⟨eighthTurn.symm z, (eighthTurn.apply_symm_apply z).symm⟩
  have hu : u ∈ ball (0 : ℂ) 1 := by
    rwa [mem_ball_zero_iff, norm_eighthTurn, ← mem_ball_zero_iff] at hz
  have hmul : ∀ (r : ℝ) (v : ℂ), (r : ℂ) * eighthTurn v = eighthTurn ((r : ℂ) * v) :=
    fun r v => mul_left_comm _ _ _
  have h0 : eighthTurn u = 0 ↔ u = 0 := by simp [eighthTurn]
  simp only [exp_endAngle, norm_eighthTurn, hmul, eighthTurn.injective.eq_iff, h0, curveOf,
    range_codeCurve h, endChartOf_symm, eighthTurn.symm_apply_apply]
  rw [symm_mem_curveSet_iff (fun d hd => edge_mem_endsOf h hd)
    (fun d hd => add_two_mem_endsOf hd) hu]
  obtain ⟨him, hre⟩ := re_im_eq_zero_iff u
  rw [mem_endsOf_inl, mem_endsOf_inl]
  fin_cases i
  · simp +decide [IsAlphaEnd, alphaLabel, Fin.exists_fin_succ, hre, torusCircle,
      PointedMatchedCircle.reverse]
    rintro rfl
    simp
  · simp +decide [IsAlphaEnd, alphaLabel, Fin.exists_fin_succ, him, torusCircle,
      PointedMatchedCircle.reverse]
    rintro rfl
    simp

theorem curveOf_arc_one (t : Fin 2) :
    curveOf h ρ (Sum.inl (Sum.inr t)) 1 = punctureOf h ρ :=
  (curveOf_one _).trans (bigPt_zero _ _)

theorem inter_arcs {s t : Fin 2} (hst : s ≠ t) :
    range (curveOf h ρ (Sum.inl (Sum.inr s))) ∩ range (curveOf h ρ (Sum.inl (Sum.inr t))) =
      {punctureOf h ρ} := by
  refine subset_antisymm (fun y hy => ?_) (singleton_subset_iff.2
    ⟨⟨1, curveOf_arc_one s⟩, ⟨1, curveOf_arc_one t⟩⟩)
  simp only [curveOf, range_codeCurve h] at hy
  obtain ⟨⟨p, k⟩, hd, hd', rfl⟩ := exists_crossing_of_mem h (by simpa using hst) hy.1 hy.2
  obtain rfl : p = p₀ := eq_base_of_alpha_neighbours hd hd'
  exact bigPt_zero p k

variable (h ρ) in
/-- **The bordered diagram of a realisable code.**  It is reducible, so that its surface is seen
to be the glued squares. -/
@[reducible] def diagram (hρ : IsSlit (facePerm edge h.involutive_edge) ρ P (P.image (faceOf edge)).card) :
    AnalyticBorderedDiagram torusCircle.reverse where
  Surface := (slitSquares h ρ).Space
  connectedSpace := connectedSpace_codeSquares h hρ
  alphaCount := g
  genus_spec := genus_spec h hρ
  puncture := punctureOf h ρ
  endChart := endChartOf h ρ
  endChart_spec := by
    obtain ⟨had, htgt, hval⟩ :=
      crossingChart_spec h.involutive_edge (facePerm edge h.involutive_edge * ρ) p₀
    obtain ⟨h1, h2⟩ := hval 0 0 le_rfl le_rfl (by simp)
    rw [zero_div] at h1 h2
    have hm := (had.transHomeomorph (L := eighthTurn)
      (a := Complex.exp ((-(π / 4) : ℝ) * Complex.I)) (b := 0) (Complex.exp_ne_zero _)
      fun w => (add_zero _).symm).mdifferentiableOn
    refine ⟨h1, ?_, ?_, hm.1, hm.2⟩
    · rw [endChartOf, OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply, punctureOf, h2]
      simp [eighthTurn]
    · show ((crossingChart _ _ p₀).transHomeomorph eighthTurn).target = _
      rw [OpenPartialHomeomorph.transHomeomorph_target, htgt]
      ext z
      simp [norm_eighthTurn_symm]
  angle := endAngle
  angle_spec := by
    refine ⟨fun a b hab => ?_, fun q => ?_⟩
    · have h' : ((a : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast hab
      simp only [endAngle]
      nlinarith [Real.pi_pos]
    · have h' : ((q : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ q.2
      constructor <;> simp only [endAngle] <;> nlinarith [Real.pi_pos]
  beta j := curveOf h ρ (Sum.inr (Fin.cast (add_comm 1 g) j))
  alpha i := curveOf h ρ (Sum.inl (Sum.inl i))
  arc t := curveOf h ρ (Sum.inl (Sum.inr t.rev))
  circle_spec := by
    refine ⟨fun j => ⟨(slitSquares h ρ).isSmoothEmbedding_circle (isStraightLine_codeCurve h _),
        disjoint_endChartOf _ fun d hd => ne_base_of_beta hd⟩,
      fun i => ⟨(slitSquares h ρ).isSmoothEmbedding_circle (isStraightLine_codeCurve h _),
        disjoint_endChartOf _ fun d hd => ne_base_of_alphaCircle hd⟩,
      fun j j' hne => ?_, fun i i' hne => disjoint_range_alpha i' (Sum.inl i) (by simpa using hne)⟩
    simp only [curveOf, range_codeCurve h]
    refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨d, hd, hd', -⟩ := exists_crossing_of_mem h (by simpa using hne) hy hy'
    exact not_beta_neighbours hd hd'
  arc_spec := ⟨fun t => ⟨((slitSquares h ρ).isSmoothEmbedding_circle
      (isStraightLine_codeCurve h _)).isEmbedding, curveOf_arc_one _,
      fun s _ => ⟨((slitSquares h ρ).isSmoothEmbedding_circle
        (isStraightLine_codeCurve h _)).contMDiff.contMDiffAt,
        (slitSquares h ρ).velocity_circle_ne_zero (isStraightLine_codeCurve h _) s⟩,
      fun i => disjoint_range_alpha i _ (by simp)⟩,
    fun t t' hne => inter_arcs (by simpa using hne)⟩
  arc_rays := arc_rays_curveOf
  transverse := ⟨fun i j _ _ e => transverse_curveOf _ _ e,
    fun t j _ _ e => transverse_curveOf _ _ e⟩
  connected := by
    rw [iUnion_range_curveOf_inl, iUnion_range_curveOf_inr]
    have h2 : ∀ d : Fin m × ZMod 4, IsAlphaEnd p₀ (d.1, d.2 + 2) ↔ IsAlphaEnd p₀ d := fun d => by
      obtain ⟨p, j⟩ := d
      rcases zmod_four_cases j with rfl | rfl | rfl | rfl <;> simp +decide [IsAlphaEnd]
    refine ⟨?_, ?_⟩
    · rw [← union_eq_self_of_subset_left (singleton_subset_iff.2
        (bigPt_zero_mem_curveSet (d := (p₀, 0)) (Or.inl rfl : IsAlphaEnd p₀ (p₀, 0))))]
      exact isConnected_compl_curveSet h hρ {d | IsAlphaEnd p₀ d} h.isAlphaEnd_edge
        (fun d hd => (h2 d).2 hd) h.alpha_complement
    · exact isConnected_compl_curveSet h hρ {d | ¬IsAlphaEnd p₀ d}
        (fun d hd e => hd (h.edge_edge d ▸ h.isAlphaEnd_edge _ e))
        (fun d hd e => hd ((h2 d).1 e))
        fun R hP hf hA => h.beta_complement R hP hf fun d hd => hA d fun hn => hn hd

variable (hρ : IsSlit (facePerm edge h.involutive_edge) ρ P (P.image (faceOf edge)).card)

/-- The points of the α-curves. -/
theorem alphaSet_diagram : (diagram h ρ hρ).alphaSet =
    curveSet h.involutive_edge (facePerm edge h.involutive_edge * ρ) {d | IsAlphaEnd p₀ d} :=
  iUnion_range_curveOf_inl

/-- The points of the β-circles. -/
theorem betaSet_diagram : (diagram h ρ hρ).betaSet =
    curveSet h.involutive_edge (facePerm edge h.involutive_edge * ρ) {d | ¬IsAlphaEnd p₀ d} :=
  iUnion_range_curveOf_inr

/-- The points of all curves. -/
theorem alphaSet_union_betaSet_diagram :
    (diagram h ρ hρ).alphaSet ∪ (diagram h ρ hρ).betaSet =
      curveSet h.involutive_edge (facePerm edge h.involutive_edge * ρ) univ := by
  rw [alphaSet_diagram, betaSet_diagram]
  refine subset_antisymm (union_subset (curveSet_mono (subset_univ _))
    (curveSet_mono (subset_univ _))) fun y hy => ?_
  obtain ⟨d, -, hy⟩ := mem_iUnion₂.1 hy
  by_cases hd : IsAlphaEnd p₀ d
  · exact Or.inl (mem_iUnion₂.2 ⟨d, hd, hy⟩)
  · exact Or.inr (mem_iUnion₂.2 ⟨d, hd, hy⟩)

end Realise

end FloerTheory.BorderedUniqueness

end
