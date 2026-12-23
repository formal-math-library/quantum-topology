/-
A skein triple of links of Euclidean 3-space in column position, and its three projections.
-/
import Canon.Lemmas.Knot.SkeinTriple.Reflection
import Canon.Lemmas.Knot.SkeinTriple.Standard
import Canon.Lemmas.Skein.Kauffman.ColumnSmoothing
import Canon.Lemmas.Diagram.ColumnCrossing
import Canon.Diagram.Skein

/-!
# A skein triple in column position

Three links of `ℝ³` forming a skein triple in a ball are moved by one slide to a position in
which the chart of the ball is the identity on the three pictures, the first link projects
regularly, and the column over the shadow of the box of half-side `5/2` contains nothing of the
first link but the crossing.  In this position the three links are compared through the
projection of the first one:

* the crossing of the ball sits at the point under the origin, and it is a positive crossing of
  every code placed on the projection;
* the second link has the same projection, with the heights of the two branches exchanged over
  this crossing and kept over the others, so it projects onto the diagram with this crossing
  changed;
* the third link is the first with the cross in the box replaced by its smoothing, and it has the
  direction of the first link at every common point off the column over the inner square: where
  this is not part of the data, on the four arms of the cross inside the ball, the direction is
  transported along the arm from a point beyond its end.

## Main definitions and results

* `Knot.IsColumnTriple`: a skein triple in column position.
* `Knot.IsSkeinTriple.exists_isColumnTriple`: a skein triple in a ball of `ℝ³` is moved to column
  position by a slide.
* `Knot.IsColumnTriple.exists_crossing`: the crossing is a positive crossing of the code.
* `Knot.IsColumnTriple.exists_presents_crossingChange`: the diagram of the second link.
* `Knot.IsColumnTriple.tan`: the direction of the third link off the inner column.
-/

open Set Function Metric
open scoped ContDiff Manifold Topology

open Diagram Knot.RegularProjection Skein Skein.KauffmanSphere

open Skein.BallStandard hiding E3

noncomputable section

namespace Knot

variable {n m : ℕ}

/-- The links `Kp`, `Km`, `K0` of `ℝ³` are a skein triple in column position: the chart of the
crossing is the identity, the two strands of the crossing are the affine pieces of the
components `i` and `j` of `Kp` about the parameters `a` and `b`, run with the speeds `c` and `d`,
and the column over the square of half-side `5/2` contains nothing of `Kp` but the crossing;
`Km` is `Kp` with the part in the box reflected in the plane of height `0`; and `K0` is `Kp`
with the cross in the box replaced by its smoothing, directed as `Kp` away from the two
strands. -/
structure IsColumnTriple (Kp Km : Link 𝓘(ℝ, E3) E3 n) (K0 : Link 𝓘(ℝ, E3) E3 m) (i j : Fin n)
    (a b c d : ℝ) : Prop where
  /-- The upper strand is run in its own direction. -/
  pos_fst : 0 < c
  /-- The lower strand is run in its own direction. -/
  pos_snd : 0 < d
  /-- The upper strand of the crossing is a piece of a component of `Kp`. -/
  over_eq : ∀ t ∈ Icc (-3 : ℝ) 3, Kp i (a + c * t) = overArc t
  /-- The lower strand of the crossing is a piece of a component of `Kp`. -/
  under_eq : ∀ t ∈ Icc (-3 : ℝ) 3, Kp j (b + d * t) = underArc t
  /-- The points of `Kp` over the shadow square of the box are the crossing in the box. -/
  column : Kp.carrier ∩ {q | |q 0| ≤ 5 / 2 ∧ |q 1| ≤ 5 / 2} = crossingArcs ∩ crossBox
  /-- In the box, `Km` is `Kp` reflected in the plane of height `0`. -/
  flip_in : ∀ k s, Kp k s ∈ crossBox → Km k s = mirrorMap (Kp k s)
  /-- Outside the box, `Km` is `Kp`. -/
  flip_out : ∀ k s, Kp k s ∉ crossBox → Km k s = Kp k s
  /-- `K0` is `Kp` with the crossing in the box replaced by its smoothing. -/
  smooth : K0.carrier = (Kp.carrier \ crossBox) ∪ (smoothingArcs ∩ crossBox)
  /-- At the common points away from the two strands, `K0` has the direction of `Kp`. -/
  dir : ∀ k u l s, K0 k u = Kp l s → Kp l s ∉ crossingArcs ∩ standardBall →
    ∃ r : ℝ, 0 < r ∧ deriv (K0 k) u = r • deriv (Kp l) s

/-! ### The pictures and the reflection -/

/-- The reflection in the plane of height `0` keeps the vertical projection. -/
theorem vertProj_mirrorMap (p : E3) : vertProj (mirrorMap p) = vertProj p := by
  simp [vertProj, mirrorMap_apply]

/-- The third coordinate of the reflected point. -/
theorem mirrorMap_apply_two (p : E3) : mirrorMap p 2 = -p 2 := by
  simp [mirrorMap_apply]

/-- The heights of the points of the standard crossing are at most `1` in absolute value. -/
theorem abs_apply_two_le_of_mem_crossingArcs {p : E3} (hp : p ∈ crossingArcs) : |p 2| ≤ 1 :=
  abs_apply_two_le_of_mem_crossingTangle (crossingArcs_subset_crossingTangle hp)

/-- Outside the box the standard smoothing is the standard crossing. -/
theorem mem_smoothingArcs_iff_of_notMem_crossBox {p : E3} (hb : p ∉ crossBox) :
    p ∈ smoothingArcs ↔ p ∈ crossingArcs := by
  rcases exists_lt_abs_of_notMem_crossBox hb with hk | hk | hk
  · exact zeroArcs_inter_iff (Or.inl (by linarith))
  · exact zeroArcs_inter_iff (Or.inr (by linarith))
  · constructor
    · intro hp
      have h2 : p 2 = 0 := hp.1
      rw [h2, abs_zero] at hk
      linarith
    · intro hp
      have := abs_apply_two_le_of_mem_crossingArcs hp
      linarith

/-! ### The slide to column position -/

/-- **A skein triple in a ball of `ℝ³` is moved to column position by a slide**, and its
first link then projects regularly onto a plane diagram. -/
theorem IsSkeinTriple.exists_isColumnTriple {Kp Km : Link 𝓘(ℝ, E3) E3 n}
    {K0 : Link 𝓘(ℝ, E3) E3 m}
    (h : IsSkeinTriple (Manifold.Orientation.euclidean 3) Kp Km K0) :
    ∃ (J : E3 → E3) (hJ : IsSlide J) (i j : Fin n) (a b c d : ℝ) (D : PlaneDiagram n),
      D.IsProjectionOf (hJ.mapLink Kp) ∧
        IsColumnTriple (hJ.mapLink Kp) (hJ.mapLink Km) (hJ.mapLink K0) i j a b c d := by
  obtain ⟨φ, hφ, ⟨i, j, a, b, c, d, hc, hd, hov, hun⟩, hp, hmout, h0, hout0, hdir⟩ := h
  obtain ⟨J, hJ, hfix, hout, hcol, D, hD⟩ := exists_isSlide_standard_link hφ Kp hc.ne' hd.ne'
    (fun t ht => (hov t ht).1) (fun t ht => (hun t ht).1) hp
  have hinj : Injective J := hJ.2.1
  have hfixp : ∀ p ∈ standardBall, p ∈ crossingArcs → J (φ p) = p := fun p hpB hpT =>
    hfix p hpB (Or.inl (Or.inl hpT))
  have hfix0 : ∀ p ∈ standardBall, p ∈ smoothingArcs → J (φ p) = p := fun p hpB hpT =>
    hfix p hpB (Or.inr hpT.1)
  -- the points of `Kp` and of `Km` in the ball
  have hball : ∀ k s, Kp k s ∈ φ '' standardBall → ∃ p ∈ crossingArcs ∩ standardBall,
      J (Kp k s) = p ∧ J (Km k s) = mirrorMap p := by
    intro k s hks
    have hmem : Kp k s ∈ φ '' (crossingArcs ∩ standardBall) := by
      rw [← hp]
      exact ⟨mem_iUnion.2 ⟨k, s, rfl⟩, hks⟩
    obtain ⟨p, ⟨hpT, hpB⟩, hpe⟩ := hmem
    have hfl : J (φ (mirrorMap p)) = mirrorMap p :=
      hfix _ (mirrorMap_mem_standardBall hpB) (Or.inl (Or.inr (mirrorMap_mem_oppositeArcs hpT)))
    refine ⟨p, ⟨hpT, hpB⟩, by rw [← hpe]; exact hfixp p hpB hpT, ?_⟩
    rcases hpT with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ht : p 0 ∈ Icc (-3 : ℝ) 3 := abs_le.1 (hpB 0)
      have e := eq_overArc_of_mem h1 h2
      have heq : Kp i (a + c * p 0) = Kp k s := by rw [(hov _ ht).1, ← e, hpe]
      obtain ⟨rfl, m', hm'⟩ := Kp.injective heq
      have hper : Km i s = Km i (a + c * p 0) := by
        rw [← ((Km.periodic i).int_mul m') s]
        congr 1
        linarith
      rw [hper, (hov _ ht).2, ← e]
      exact hfl
    · have ht : p 1 ∈ Icc (-3 : ℝ) 3 := abs_le.1 (hpB 1)
      have e := eq_underArc_of_mem h1 h2
      have heq : Kp j (b + d * p 1) = Kp k s := by rw [(hun _ ht).1, ← e, hpe]
      obtain ⟨rfl, m', hm'⟩ := Kp.injective heq
      have hper : Km j s = Km j (b + d * p 1) := by
        rw [← ((Km.periodic j).int_mul m') s]
        congr 1
        linarith
      rw [hper, (hun _ ht).2, ← e]
      exact hfl
  refine ⟨J, hJ, i, j, a, b, c, d, D, hD, ?_⟩
  refine
    { pos_fst := hc
      pos_snd := hd
      over_eq := fun t ht => ?_
      under_eq := fun t ht => ?_
      column := ?_
      flip_in := fun k s hks => ?_
      flip_out := fun k s hks => ?_
      smooth := ?_
      dir := fun k u l s hkl hnot => ?_ }
  · rw [hJ.mapLink_apply, (hov t ht).1]
    exact hfixp _ (overArc_mem_standardBall ht) (overArc_mem_crossingArcs t)
  · rw [hJ.mapLink_apply, (hun t ht).1]
    exact hfixp _ (underArc_mem_standardBall ht) (underArc_mem_crossingArcs t)
  · ext y
    constructor
    · rintro ⟨hy, hy0, hy1⟩
      rw [carrier_mapLink hJ] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hx
      by_cases hxφ : Kp k θ ∈ φ '' standardBall
      · obtain ⟨p, ⟨hpT, hpB⟩, hJp, -⟩ := hball k θ hxφ
        rw [hJp] at hy0 hy1 ⊢
        refine ⟨hpT, fun l => ?_⟩
        fin_cases l
        · exact hy0
        · exact hy1
        · exact (abs_apply_two_le_of_mem_crossingArcs hpT).trans (by norm_num)
      · rcases hcol k θ hxφ with h' | h'
        · exact absurd hy0 (not_le.2 h')
        · exact absurd hy1 (not_le.2 h')
    · rintro ⟨hyT, hyB⟩
      have hyS := crossBox_subset_standardBall hyB
      refine ⟨?_, hyB 0, hyB 1⟩
      rw [carrier_mapLink hJ]
      have hmem : φ y ∈ Kp.carrier ∩ φ '' standardBall := by
        rw [hp]
        exact ⟨y, ⟨hyT, hyS⟩, rfl⟩
      exact ⟨φ y, hmem.1, hfixp y hyS hyT⟩
  · rw [hJ.mapLink_apply] at hks
    rw [hJ.mapLink_apply, hJ.mapLink_apply]
    by_cases hxφ : Kp k s ∈ φ '' standardBall
    · obtain ⟨p, -, hJp, hJm⟩ := hball k s hxφ
      rw [hJm, hJp]
    · exact absurd hks (hout _ hxφ)
  · rw [hJ.mapLink_apply] at hks
    rw [hJ.mapLink_apply, hJ.mapLink_apply]
    by_cases hxφ : Kp k s ∈ φ '' standardBall
    · obtain ⟨p, ⟨hpT, -⟩, hJp, hJm⟩ := hball k s hxφ
      rw [hJp] at hks
      rw [hJm, hJp]
      exact mirrorMap_eq_self_of_notMem_crossBox hpT hks
    · rw [hmout k s hxφ]
  · rw [carrier_mapLink hJ, carrier_mapLink hJ]
    have h1 : J '' K0.carrier ∩ crossBox = smoothingArcs ∩ crossBox :=
      image_inter_crossBox h0 hfix0 fun y hy => hout y hy.2
    have h2 : J '' K0.carrier \ crossBox = J '' Kp.carrier \ crossBox :=
      Subset.antisymm
        (image_diff_crossBox_subset h0 hp hfix0 hfixp hout0 fun p hpb hpT =>
          (mem_smoothingArcs_iff_of_notMem_crossBox hpb).1 hpT)
        (image_diff_crossBox_subset hp h0 hfixp hfix0 hout0.symm fun p hpb hpT =>
          (mem_smoothingArcs_iff_of_notMem_crossBox hpb).2 hpT)
    rw [← h2, ← h1, Set.sdiff_union_inter]
  · have hkl' : K0 k u = Kp l s := hinj hkl
    have hnφ : Kp l s ∉ φ '' standardBall := by
      intro hin
      obtain ⟨p, hpm, hJp, -⟩ := hball l s hin
      apply hnot
      rw [hJ.mapLink_apply, hJp]
      exact hpm
    obtain ⟨r, hr, hder⟩ := hdir k u l s hkl' hnφ
    refine ⟨r, hr, ?_⟩
    have hK0 : HasDerivAt (K0 k) (deriv (K0 k) u) u :=
      ((K0.contDiff k).differentiable (by simp)).differentiableAt.hasDerivAt
    have hKp : HasDerivAt (Kp l) (deriv (Kp l) s) s :=
      ((Kp.contDiff l).differentiable (by simp)).differentiableAt.hasDerivAt
    have hJd : ∀ y, HasFDerivAt J (fderiv ℝ J y) y := fun y =>
      (hJ.1.differentiable (by simp)).differentiableAt.hasFDerivAt
    have e0 : deriv (fun t => J (K0 k t)) u = fderiv ℝ J (K0 k u) (deriv (K0 k) u) :=
      ((hJd _).comp_hasDerivAt u hK0).deriv
    have ep : deriv (fun t => J (Kp l t)) s = fderiv ℝ J (Kp l s) (deriv (Kp l) s) :=
      ((hJd _).comp_hasDerivAt s hKp).deriv
    have hder' : deriv (K0 k) u = r • deriv (Kp l) s := by
      rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at hder
      exact hder
    show deriv (fun t => J (K0 k t)) u = r • deriv (fun t => J (Kp l t)) s
    rw [e0, ep, hder', hkl', map_smul]

variable {Kp Km : Link 𝓘(ℝ, E3) E3 n} {K0 : Link 𝓘(ℝ, E3) E3 m} {i j : Fin n} {a b c d : ℝ}
  {D : PlaneDiagram n} {P : PD} {o : P.Orientation} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}

/-! ### The crossing -/

/-- The centre of the upper strand of a triple in column position. -/
theorem IsColumnTriple.apply_fst (h : IsColumnTriple Kp Km K0 i j a b c d) :
    Kp i a = !₂[0, 0, 1] := by
  have e := h.over_eq 0 (by norm_num)
  rw [mul_zero, add_zero] at e
  rw [e, overArc, KauffmanSphere.hill_zero]

/-- The centre of the lower strand of a triple in column position. -/
theorem IsColumnTriple.apply_snd (h : IsColumnTriple Kp Km K0 i j a b c d) :
    Kp j b = !₂[0, 0, -1] := by
  have e := h.under_eq 0 (by norm_num)
  rw [mul_zero, add_zero] at e
  rw [e, underArc, KauffmanSphere.hill_zero]

/-- The centres of the two strands of a triple in column position are different parameter
points. -/
theorem IsColumnTriple.not_sameParam (h : IsColumnTriple Kp Km K0 i j a b c d) :
    ¬ SameParam i j a b := by
  rintro ⟨rfl, k, hk⟩
  have hper : Kp i a = Kp i b := by
    rw [← ((Kp.periodic i).int_mul k) b]
    congr 1
    linarith
  rw [h.apply_fst, h.apply_snd] at hper
  have h2 : (1 : ℝ) = -1 := by simpa using congrArg (fun p : E3 => p 2) hper
  norm_num at h2

/-- The projection of the upper strand of a triple in column position near its centre. -/
theorem IsColumnTriple.deriv_fst (h : IsColumnTriple Kp Km K0 i j a b c d)
    (hD : D.IsProjectionOf Kp) : deriv (D i) a = c⁻¹ • !₂[(1 : ℝ), 0] := by
  have hc := h.pos_fst
  have hev : D i =ᶠ[𝓝 a] fun θ => ((θ - a) / c) • !₂[(1 : ℝ), 0] := by
    filter_upwards [Metric.ball_mem_nhds a (show (0 : ℝ) < 3 * c by positivity)] with θ hθ
    rw [Metric.mem_ball, Real.dist_eq] at hθ
    have h3 := abs_lt.1 hθ
    have ht : (θ - a) / c ∈ Icc (-3 : ℝ) 3 := by
      constructor
      · rw [le_div_iff₀ hc]
        linarith
      · rw [div_le_iff₀ hc]
        linarith
    have e := h.over_eq _ ht
    rw [mul_div_cancel₀ _ hc.ne', add_sub_cancel] at e
    rw [hD.1, e]
    ext k
    fin_cases k <;> simp [vertProj, overArc]
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun θ : ℝ => ((θ - a) / c) • !₂[(1 : ℝ), 0]) ((1 / c) • !₂[(1 : ℝ), 0]) a :=
    (((hasDerivAt_id a).sub_const a).div_const c).smul_const _
  rw [hd.deriv, one_div]

/-- The projection of the lower strand of a triple in column position near its centre. -/
theorem IsColumnTriple.deriv_snd (h : IsColumnTriple Kp Km K0 i j a b c d)
    (hD : D.IsProjectionOf Kp) : deriv (D j) b = d⁻¹ • !₂[(0 : ℝ), 1] := by
  have hd := h.pos_snd
  have hev : D j =ᶠ[𝓝 b] fun θ => ((θ - b) / d) • !₂[(0 : ℝ), 1] := by
    filter_upwards [Metric.ball_mem_nhds b (show (0 : ℝ) < 3 * d by positivity)] with θ hθ
    rw [Metric.mem_ball, Real.dist_eq] at hθ
    have h3 := abs_lt.1 hθ
    have ht : (θ - b) / d ∈ Icc (-3 : ℝ) 3 := by
      constructor
      · rw [le_div_iff₀ hd]
        linarith
      · rw [div_le_iff₀ hd]
        linarith
    have e := h.under_eq _ ht
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel] at e
    rw [hD.1, e]
    ext k
    fin_cases k <;> simp [vertProj, underArc]
  rw [hev.deriv_eq]
  have hd' : HasDerivAt (fun θ : ℝ => ((θ - b) / d) • !₂[(0 : ℝ), 1])
      ((1 / d) • !₂[(0 : ℝ), 1]) b :=
    (((hasDerivAt_id b).sub_const b).div_const d).smul_const _
  rw [hd'.deriv, one_div]

/-- **The crossing of a triple in column position is a positive crossing of every code
placed on the projection**: some crossing of the code sits at the point under the origin, and
its sign is `1`. -/
theorem IsColumnTriple.exists_crossing (h : IsColumnTriple Kp Km K0 i j a b c d)
    (hD : D.IsProjectionOf Kp) (hm : P.IsMarking o D comp par) :
    ∃ x : P.Crossing, D (comp (x, 0)) (par (x, 0)) = vertProj 0 ∧ P.sign o x = 1 := by
  have hDi : D i a = vertProj 0 := by
    rw [hD.1, h.apply_fst]
    ext k
    fin_cases k <;> simp [vertProj]
  have hDj : D j b = vertProj 0 := by
    rw [hD.1, h.apply_snd]
    ext k
    fin_cases k <;> simp [vertProj]
  have hne := h.not_sameParam
  have hmem : vertProj 0 ∈ D.crossings := hDi ▸ D.mem_crossings (hDi.trans hDj.symm) hne
  obtain ⟨x, -, hx⟩ := hm.bijOn.surjOn hmem
  refine ⟨x, hx, ?_⟩
  have hov : D.IsOver i a := (hD.2 i j a b (hDi.trans hDj.symm) hne).2 (by
    rw [h.apply_fst, h.apply_snd]
    simp)
  have hx' : D (comp (x, 0)) (par (x, 0)) = D i a := hx.trans hDi.symm
  have hc := h.pos_fst
  have hd := h.pos_snd
  have hpos : 0 < planeDet (deriv (D i) a) (deriv (D j) b) := by
    rw [h.deriv_fst hD, h.deriv_snd hD]
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    simp
    positivity
  rw [← hm.localWrithe_eq x, hx', D.localWrithe_of_over (hDi.trans hDj.symm) hne hov, if_pos hpos]

/-! ### The changed crossing -/

/-- A point of the first link of a triple in column position over the shadow square of the box
is a point of the standard crossing in the box. -/
theorem IsColumnTriple.mem_of_abs_le (h : IsColumnTriple Kp Km K0 i j a b c d) {k : Fin n}
    {s : ℝ} (h0 : |Kp k s 0| ≤ 5 / 2) (h1 : |Kp k s 1| ≤ 5 / 2) :
    Kp k s ∈ crossingArcs ∩ crossBox := by
  rw [← h.column]
  exact ⟨mem_iUnion.2 ⟨k, s, rfl⟩, h0, h1⟩

/-- Two points of the standard crossing with the same vertical projection are the same point or
the two points over the origin, at the heights `1` and `-1`. -/
theorem eq_or_of_mem_crossingArcs {p q : E3} (hp : p ∈ crossingArcs) (hq : q ∈ crossingArcs)
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q ∨ (p 0 = 0 ∧ p 1 = 0 ∧ ((p 2 = 1 ∧ q 2 = -1) ∨ (p 2 = -1 ∧ q 2 = 1))) := by
  rcases hp with ⟨hp1, hp2⟩ | ⟨hp0, hp2⟩ <;> rcases hq with ⟨hq1, hq2⟩ | ⟨hq0, hq2⟩
  · exact Or.inl (ext3 h0 h1 (by rw [hp2, hq2, h0]))
  · refine Or.inr ⟨by rw [h0, hq0], hp1, Or.inl ⟨?_, ?_⟩⟩
    · rw [hp2, h0, hq0, KauffmanSphere.hill_zero]
    · rw [hq2, ← h1, hp1, KauffmanSphere.hill_zero]
  · refine Or.inr ⟨hp0, by rw [h1, hq1], Or.inr ⟨?_, ?_⟩⟩
    · rw [hp2, h1, hq1, KauffmanSphere.hill_zero]
    · rw [hq2, ← h0, hp0, KauffmanSphere.hill_zero]
  · exact Or.inl (ext3 h0 h1 (by rw [hp2, hq2, h1]))

/-- **The link `Km` of a triple in column position projects onto the diagram of `Kp` with
the crossing changed**: for a code placed on the projection of `Kp`, with the crossing `x` at
the point under the origin, the code with `x` changed is placed on a projection of `Km`. -/
theorem IsColumnTriple.exists_presents_crossingChange (h : IsColumnTriple Kp Km K0 i j a b c d)
    (hD : D.IsProjectionOf Kp) (hm : P.IsMarking o D comp par) (x : P.Crossing)
    (hx : D (comp (x, 0)) (par (x, 0)) = vertProj 0) :
    ∃ D' : PlaneDiagram n, D'.IsProjectionOf Km ∧
      (P.crossingChange x).Presents (o.crossingChange x) D' := by
  have hflip : ∀ k s, Km k s = Kp k s ∨ Km k s = mirrorMap (Kp k s) := fun k s => by
    by_cases hb : Kp k s ∈ crossBox
    · exact Or.inr (h.flip_in k s hb)
    · exact Or.inl (h.flip_out k s hb)
  have hproj : ∀ k s, vertProj (Km k s) = vertProj (Kp k s) := fun k s => by
    rcases hflip k s with e | e
    · rw [e]
    · rw [e, vertProj_mirrorMap]
  refine Skein.KauffmanSphere.exists_presents_crossingChange hD hm x hproj
    fun k l s t hst hne => ?_
  rw [hx]
  have hpts : Kp k s ≠ Kp l t := fun e => hne (Kp.injective e)
  have hv : vertProj (Kp k s) = vertProj (Kp l t) := by rw [← hD.1, ← hD.1, hst]
  obtain ⟨hv0, hv1⟩ := vertProj_eq_iff.1 hv
  by_cases hcol : |Kp k s 0| ≤ 5 / 2 ∧ |Kp k s 1| ≤ 5 / 2
  · -- both points lie on the standard crossing in the box
    have hk := h.mem_of_abs_le hcol.1 hcol.2
    have hl := h.mem_of_abs_le (k := l) (s := t) (by rw [← hv0]; exact hcol.1)
      (by rw [← hv1]; exact hcol.2)
    rcases eq_or_of_mem_crossingArcs hk.1 hl.1 hv0 hv1 with e | ⟨e0, e1, e2⟩
    · exact absurd e hpts
    · have hD0 : D k s = vertProj 0 := by
        rw [hD.1]
        refine vertProj_eq_iff.2 ⟨?_, ?_⟩
        · rw [e0]
          simp
        · rw [e1]
          simp
      rw [h.flip_in k s hk.2, h.flip_in l t hl.2, mirrorMap_apply_two, mirrorMap_apply_two]
      rcases e2 with ⟨ek, el⟩ | ⟨ek, el⟩
      · rw [ek, el]
        simp [hD0]
      · rw [ek, el]
        simp [hD0]
  · -- both points lie outside the box
    have hk : Kp k s ∉ crossBox := fun hb => hcol ⟨hb 0, hb 1⟩
    have hl : Kp l t ∉ crossBox := fun hb =>
      hcol ⟨by rw [hv0]; exact hb 0, by rw [hv1]; exact hb 1⟩
    have hD0 : D k s ≠ vertProj 0 := by
      intro e
      rw [hD.1] at e
      obtain ⟨e0, e1⟩ := vertProj_eq_iff.1 e
      apply hcol
      rw [e0, e1]
      simp
      norm_num
    rw [h.flip_out k s hk, h.flip_out l t hl]
    simp [hD0]

/-! ### The directions on the arms -/

/-- The column of a triple in column position, in the form of the column lemmas. -/
theorem IsColumnTriple.column_boxChart (h : IsColumnTriple Kp Km K0 i j a b c d) :
    Kp.carrier ∩ {q | |q 0 - (0 : E3) 0| ≤ 5 / 2 * 1 ∧ |q 1 - (0 : E3) 1| ≤ 5 / 2 * 1} =
      boxChart 0 1 1 '' (crossArcs ∩ crossBox) := by
  rw [image_boxChart_zero_one_one]
  have e : {q : E3 | |q 0 - (0 : E3) 0| ≤ 5 / 2 * 1 ∧ |q 1 - (0 : E3) 1| ≤ 5 / 2 * 1} =
      {q | |q 0| ≤ 5 / 2 ∧ |q 1| ≤ 5 / 2} := by
    ext q
    simp
  rw [e]
  exact h.column

/-- The smoothed link of a triple in column position, in the form of the column lemmas. -/
theorem IsColumnTriple.smooth_boxChart (h : IsColumnTriple Kp Km K0 i j a b c d) :
    K0.carrier = (Kp.carrier \ boxChart 0 1 1 '' crossBox) ∪
      boxChart 0 1 1 '' (zeroArcs ∩ crossBox) := by
  rw [image_boxChart_zero_one_one, image_boxChart_zero_one_one]
  exact h.smooth

/-- Off the column over the inner square, `Kp` and `K0` have the same points. -/
theorem IsColumnTriple.carrier_iff (h : IsColumnTriple Kp Km K0 i j a b c d) (p : E3)
    (hp : vertProj p ∉ innerSquare 0 1) : p ∈ Kp.carrier ↔ p ∈ K0.carrier :=
  carrier_iff_of_column one_pos one_pos (Or.inl rfl) h.column_boxChart h.smooth_boxChart p hp

/-- A point with a horizontal coordinate exceeding `2` in absolute value is off the column over
the inner square. -/
theorem vertProj_notMem_innerSquare {p : E3} (h : 2 < |p 0| ∨ 2 < |p 1|) :
    vertProj p ∉ innerSquare 0 1 := by
  rintro ⟨h0, h1⟩
  simp [vertProj] at h0 h1
  rcases h with h | h <;> linarith

/-- **The direction on an arm.**  Let a strand `σ` of the crossing of a triple in column
position, which runs along the coordinate axis `ν`, be an affine piece of a component of `Kp`.
At a point of the strand between the inner square and the boundary of the standard ball, `K0`
has the direction of `Kp`: the direction is transported along the arm from a point of `Kp`
beyond the end of the strand, where it is given. -/
theorem IsColumnTriple.tan_of_strand (h : IsColumnTriple Kp Km K0 i j a b c d) {l : Fin n}
    {a' c' : ℝ} (hc' : 0 < c') {σ : ℝ → E3} {ν : Fin 3}
    (hν : ∀ p : E3, 2 < |p ν| → vertProj p ∉ innerSquare 0 1)
    (hσ : ∀ t ∈ Icc (-3 : ℝ) 3, Kp l (a' + c' * t) = σ t) (hσν : ∀ t, σ t ν = t)
    (hσmem : ∀ p ∈ crossingArcs ∩ standardBall, 2 < |p ν| → p = σ (p ν))
    {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (ht2 : 2 < |t|) (y : Fin m × ℝ)
    (hy : K0 y.1 y.2 = Kp l (a' + c' * t)) : Diagram.Tan Kp K0 1 (l, a' + c' * t) y := by
  -- the sign of the arm
  obtain ⟨e, he, het⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ e * t = |t| := by
    rcases abs_cases t with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨1, Or.inl rfl, by rw [one_mul, h1]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h1]; ring⟩
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hpi := Real.pi_gt_three
  have habs3 : |t| ≤ 3 := abs_le.2 ht
  -- the strand is shorter than the circle
  have hc6 : 6 * c' < 2 * Real.pi := by
    by_contra hcon
    rw [not_lt] at hcon
    have hq : 0 < 2 * Real.pi / c' := by positivity
    have hq6 : 2 * Real.pi / c' ≤ 6 := by
      rw [div_le_iff₀ hc']
      linarith
    have e1 := hσ (-3 + 2 * Real.pi / c') ⟨by linarith, by linarith⟩
    have e2 := hσ (-3) (by norm_num)
    have e3 : a' + c' * (-3 + 2 * Real.pi / c') = a' + c' * (-3) + 2 * Real.pi := by
      field_simp
      ring
    rw [e3, Kp.periodic l, e2] at e1
    have e4 := congrArg (fun p : E3 => p ν) e1
    simp only [hσν] at e4
    linarith
  -- a short piece of the link beyond the end of the strand
  have hcont : Continuous fun s : ℝ => Kp l (a' + 3 * e * c' + e * s) ν :=
    (coord ν).continuous.comp ((Kp.contDiff l).continuous.comp (by fun_prop))
  have h0 : Kp l (a' + 3 * e * c' + e * 0) ν = 3 * e := by
    have e1 := hσ (3 * e) (by rcases he with rfl | rfl <;> constructor <;> norm_num)
    rw [mul_zero, add_zero, show a' + 3 * e * c' = a' + c' * (3 * e) by ring, e1, hσν]
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.continuous_iff.1 hcont 0 (1 / 2) (by norm_num)
  obtain ⟨ε₀, hε₀pos, hε₀δ, hε₀1⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < δ₀ ∧ ε₀ ≤ 1 :=
    ⟨min (δ₀ / 2) 1, lt_min (by positivity) one_pos,
      lt_of_le_of_lt (min_le_left _ _) (by linarith), min_le_right _ _⟩
  have hnear : ∀ s ∈ Icc (0 : ℝ) ε₀, |Kp l (a' + 3 * e * c' + e * s) ν - 3 * e| < 1 / 2 := by
    intro s hs
    have h1 := hδ s (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2])
    rwa [Real.dist_eq, h0] at h1
  have hfar : ∀ s ∈ Icc (0 : ℝ) ε₀, 5 / 2 < e * Kp l (a' + 3 * e * c' + e * s) ν := by
    intro s hs
    have h1 := abs_lt.1 (hnear s hs)
    rcases he with rfl | rfl <;> linarith [h1.1, h1.2]
  have habs : ∀ u : ℝ, 0 < e * u → |u| = e * u := by
    intro u hu
    rcases he with rfl | rfl
    · rw [one_mul] at hu ⊢
      exact abs_of_pos hu
    · rw [abs_of_neg (by linarith)]
      ring
  -- the run along the arm
  have hkey : e * (c' * (3 - |t|)) = 3 * e * c' - c' * t := by
    rw [← het]
    linear_combination (-c' * t) * hee
  have hLpos : 0 < c' * (3 - |t|) + ε₀ := by
    have := mul_nonneg hc'.le (sub_nonneg.2 habs3)
    linarith
  have hend : a' + c' * t + e * (c' * (3 - |t|) + ε₀) = a' + 3 * e * c' + e * ε₀ := by
    rw [mul_add, hkey]
    ring
  have hout : ∀ s ∈ Icc 0 (c' * (3 - |t|) + ε₀),
      vertProj (Kp l (a' + c' * t + e * s)) ∉ innerSquare 0 1 := by
    intro s hs
    apply hν
    by_cases hs' : s ≤ c' * (3 - |t|)
    · have e1 : a' + c' * t + e * s = a' + c' * (t + e * s / c') := by
        field_simp
        ring
      have het₁ : e * (t + e * s / c') = |t| + s / c' := by
        rw [mul_add, het, ← mul_div_assoc, ← mul_assoc, hee, one_mul]
      have hs1 : s / c' ≤ 3 - |t| := by
        rw [div_le_iff₀ hc']
        linarith
      have hs0 : 0 ≤ s / c' := div_nonneg hs.1 hc'.le
      have habs₁ := habs (t + e * s / c') (by rw [het₁]; linarith)
      have ht₁mem : t + e * s / c' ∈ Icc (-3 : ℝ) 3 := abs_le.1 (by rw [habs₁, het₁]; linarith)
      rw [e1, hσ _ ht₁mem, hσν, habs₁, het₁]
      linarith
    · rw [not_le] at hs'
      have e1 : a' + c' * t + e * s = a' + 3 * e * c' + e * (s - c' * (3 - |t|)) := by
        rw [mul_sub, hkey]
        ring
      have h1 := hfar (s - c' * (3 - |t|)) ⟨by linarith, by linarith [hs.2]⟩
      rw [e1, habs _ (by linarith)]
      linarith
  -- the far end is not on the standard crossing in the ball
  have hz : Kp l (a' + c' * t + e * (c' * (3 - |t|) + ε₀)) ∉ crossingArcs ∩ standardBall := by
    rw [hend]
    intro hmem
    have hfarz := hfar ε₀ ⟨hε₀pos.le, le_rfl⟩
    have hzσ := hσmem _ hmem (by rw [habs _ (by linarith)]; linarith)
    have hzt : Kp l (a' + 3 * e * c' + e * ε₀) ν ∈ Icc (-3 : ℝ) 3 := abs_le.1 (hmem.2 ν)
    have heq : Kp l (a' + c' * Kp l (a' + 3 * e * c' + e * ε₀) ν) =
        Kp l (a' + 3 * e * c' + e * ε₀) := by
      rw [hσ _ hzt, ← hzσ]
    obtain ⟨-, m', hm'⟩ := Kp.injective heq
    have h3 : e * Kp l (a' + 3 * e * c' + e * ε₀) ν ≤ 3 := by
      rcases he with rfl | rfl <;> linarith [hzt.1, hzt.2]
    have h5 : e * (m' * (2 * Real.pi)) =
        c' * (e * Kp l (a' + 3 * e * c' + e * ε₀) ν - 3) - ε₀ := by
      rw [← hm']
      linear_combination (-(3 * c') - ε₀) * hee
    have h6 : c' * (-(1 / 2)) ≤ c' * (e * Kp l (a' + 3 * e * c' + e * ε₀) ν - 3) :=
      mul_le_mul_of_nonneg_left (by linarith) hc'.le
    have h7 : c' * (e * Kp l (a' + 3 * e * c' + e * ε₀) ν - 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc'.le (by linarith)
    have h8 : -(2 * Real.pi) < e * (m' * (2 * Real.pi)) := by
      rw [h5]
      linarith
    have h9 : e * (m' * (2 * Real.pi)) < 0 := by
      rw [h5]
      linarith
    rcases he with rfl | rfl
    · have h10 : (-1 : ℝ) < m' := by nlinarith [Real.pi_pos]
      have h11 : (m' : ℝ) < 0 := by nlinarith [Real.pi_pos]
      have h12 : (-1 : ℤ) < m' := by exact_mod_cast h10
      have h13 : m' < 0 := by exact_mod_cast h11
      omega
    · have h10 : (0 : ℝ) < m' := by nlinarith [Real.pi_pos]
      have h11 : (m' : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h12 : (0 : ℤ) < m' := by exact_mod_cast h10
      have h13 : m' < 1 := by exact_mod_cast h11
      omega
  -- the direction is transported along the run
  obtain ⟨σ', δ, hσ', hδ, htan, hKend, htan', -⟩ := exists_transport_run
    (isClosed_innerSquare 0 1) h.carrier_iff (x := (l, a' + c' * t)) (y := y) hy he hLpos hout
  obtain ⟨r, hr, hder⟩ := h.dir y.1 (y.2 + σ' * δ) l _ hKend hz
  have hone : Diagram.Tan Kp K0 1 (l, a' + c' * t + e * (c' * (3 - |t|) + ε₀))
      (y.1, y.2 + σ' * δ) := ⟨r, hr, by rw [one_mul]; exact hder⟩
  have hσe : σ' * e = 1 ∨ σ' * e = -1 := by
    rcases hσ' with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num
  have hone' := htan'.unique hone hσe (Or.inl rfl)
  rwa [hone'] at htan

/-- **In a triple in column position, `K0` has the direction of `Kp` at every common point
off the column over the inner square**: where it is not given, on the four arms of the cross
between the inner square and the boundary of the standard ball, it is transported along the
arm. -/
theorem IsColumnTriple.tan (h : IsColumnTriple Kp Km K0 i j a b c d) (x : Fin n × ℝ)
    (y : Fin m × ℝ) (hxy : K0 y.1 y.2 = Kp x.1 x.2)
    (hx : vertProj (Kp x.1 x.2) ∉ innerSquare 0 1) : Diagram.Tan Kp K0 1 x y := by
  by_cases hmem : Kp x.1 x.2 ∈ crossingArcs ∩ standardBall
  · have hlt : 2 < |Kp x.1 x.2 0| ∨ 2 < |Kp x.1 x.2 1| := by
      by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      exact hx ⟨by simpa [vertProj] using hcon.1, by simpa [vertProj] using hcon.2⟩
    rcases hmem.1 with ⟨h1, h2⟩ | ⟨h0, h2⟩
    · -- the upper strand
      have hlt0 : 2 < |Kp x.1 x.2 0| := by
        rcases hlt with h' | h'
        · exact h'
        · rw [h1, abs_zero] at h'
          linarith
      have ht : Kp x.1 x.2 0 ∈ Icc (-3 : ℝ) 3 := abs_le.1 (hmem.2 0)
      have heq : Kp i (a + c * Kp x.1 x.2 0) = Kp x.1 x.2 := by
        rw [h.over_eq _ ht]
        exact (eq_overArc_of_mem h1 h2).symm
      have key := h.tan_of_strand h.pos_fst (ν := 0)
        (fun q hq => vertProj_notMem_innerSquare (Or.inl hq)) h.over_eq
        (fun t => by simp [overArc]) (fun q hq hq2 => by
          rcases hq.1 with ⟨g1, g2⟩ | ⟨g0, g2⟩
          · exact eq_overArc_of_mem g1 g2
          · rw [g0, abs_zero] at hq2
            linarith) ht hlt0 y (hxy.trans heq.symm)
      exact key.congr (Kp.injective heq) ⟨rfl, 0, by simp⟩
    · -- the lower strand
      have hlt1 : 2 < |Kp x.1 x.2 1| := by
        rcases hlt with h' | h'
        · rw [h0, abs_zero] at h'
          linarith
        · exact h'
      have ht : Kp x.1 x.2 1 ∈ Icc (-3 : ℝ) 3 := abs_le.1 (hmem.2 1)
      have heq : Kp j (b + d * Kp x.1 x.2 1) = Kp x.1 x.2 := by
        rw [h.under_eq _ ht]
        exact (eq_underArc_of_mem h0 h2).symm
      have key := h.tan_of_strand h.pos_snd (ν := 1)
        (fun q hq => vertProj_notMem_innerSquare (Or.inr hq)) h.under_eq
        (fun t => by simp [underArc]) (fun q hq hq2 => by
          rcases hq.1 with ⟨g1, g2⟩ | ⟨g0, g2⟩
          · rw [g1, abs_zero] at hq2
            linarith
          · exact eq_underArc_of_mem g0 g2) ht hlt1 y (hxy.trans heq.symm)
      exact key.congr (Kp.injective heq) ⟨rfl, 0, by simp⟩
  · obtain ⟨r, hr, hder⟩ := h.dir y.1 y.2 x.1 x.2 hxy hmem
    exact ⟨r, hr, by rw [one_mul]; exact hder⟩

end Knot
