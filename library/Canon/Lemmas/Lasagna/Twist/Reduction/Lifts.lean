/-
Lifts of a plane diagram with the picture of a crossing change in a chart.
-/
import Canon.Lemmas.Analysis.PeriodicBump
import Canon.Lemmas.Diagram.CrossingChange
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.SmoothingFrame
import Canon.Lemmas.Lasagna.Twist.Crossing
import Canon.Lemmas.Lasagna.Twist.Reduction.Chart

/-!
# Lifts at a crossing in standard form

At every crossing a plane diagram and the diagram with this crossing changed are the projections
of two links which are equal outside the chart over the crossing and are in it the vertical line
with the two graphs of `Lasagna.Winding.graphPoint`.

## Main definitions

* `Lasagna.Winding.IsCrossingLift`: a link with this picture in the chart.

## Main results

* `Lasagna.Winding.exists_crossingLifts`: the two links.
-/

open Set Filter Topology Lasagna.LevelSheet Diagram
open scoped ContDiff Manifold Real

noncomputable section

namespace Lasagna.Winding

variable {n : ℕ}

/-- In the chart `Q` the link is the graph with the constant `c`, run by the component `i` near
`s`, and the vertical line over `1`, run by the component `j` near `t`; the constant vectors `a`
and `b` are the framing of the picture along the line and the graph. -/
structure IsCrossingLift (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (Q : Slice → EuclideanSpace ℝ (Fin 3)) (c : ℝ) (i j : Fin n) (s t ε : ℝ)
    (a b : EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The graph is run by the component `i`. -/
  graph : ∀ y, L i (s + squash ε y) = Q (graphPoint c y)
  /-- The line is run by the component `j`. -/
  axis : ∀ y, L j (t + squash ε y) = Q ((1 : ℂ), y)
  /-- Nothing else is in the chart. -/
  inside : ∀ k u, L k u ∈ range Q →
    (∃ p, |p| < ε ∧ SameParam k i u (s + p)) ∨ ∃ p, |p| < ε ∧ SameParam k j u (t + p)
  /-- The framing of the graph. -/
  graph_frame : ∀ y, fderiv ℝ Q (graphPoint c y) ((0 : ℂ), (1 : ℝ)) = b
  /-- The framing of the line. -/
  axis_frame : ∀ y, fderiv ℝ Q ((1 : ℂ), y) (Complex.I, (0 : ℝ)) = a
  /-- The framing of the graph is nowhere tangent near the chart. -/
  graph_indep : ∀ p, |p| ≤ 2 * ε → ∀ m : ℝ, m • deriv (L i) (s + p) ≠ b
  /-- The framing of the line is nowhere tangent near the chart. -/
  axis_indep : ∀ p, |p| ≤ 2 * ε → ∀ m : ℝ, m • deriv (L j) (t + p) ≠ a

/-- A vector which projects off the line of the velocity of a plane curve is not tangent to a
lift of the curve. -/
theorem smul_deriv_ne_of_linearIndependent {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    {δ : ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ∀ u, δ u = vertProj (γ u)) {u : ℝ}
    {w : EuclideanSpace ℝ (Fin 2)} (hli : LinearIndependent ℝ ![deriv δ u, w]) {h r : ℝ}
    (hr : r ≠ 0) (m : ℝ) : m • deriv γ u ≠ raisePoint (r • w, h) := by
  intro he
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := vertProj
        map_add' := fun p q => by ext i; fin_cases i <;> simp [vertProj]
        map_smul' := fun c p => by ext i; fin_cases i <;> simp [vertProj] }
  have hd : deriv δ u = P (deriv γ u) := by
    rw [show δ = fun u => P (γ u) from funext hp]
    exact (P.hasFDerivAt.comp_hasDerivAt u (hγ.differentiable (by simp) u).hasDerivAt).deriv
  have h2 := congrArg P he
  rw [map_smul, ← hd] at h2
  change m • deriv δ u = vertProj (raisePoint (r • w, h)) at h2
  rw [vertProj_raisePoint] at h2
  exact hr (neg_eq_zero.1 (LinearIndependent.pair_iff.1 hli m (-r) (by
    rw [h2, neg_smul]
    exact add_neg_cancel _)).2)

/-- **The lifts at a crossing.**  A diagram and the diagram with the crossing at `x` changed are
the projections of two links which agree outside a chart over the crossing and have in it the
pictures `c = 0` and `c = 25 / 4`. -/
theorem exists_crossingLifts (D : PlaneDiagram n) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ D.crossings) :
    ∃ (L₀ L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (Q : Slice → EuclideanSpace ℝ (Fin 3)) (i j : Fin n) (s t ε : ℝ)
      (a b : EuclideanSpace ℝ (Fin 3)),
      0 < ε ∧ ε ≤ 1 / 2 ∧ ContDiff ℝ ∞ Q ∧ Function.Injective Q ∧
      (∀ p, Function.Injective (fderiv ℝ Q p)) ∧
      (∀ p q : ℝ, |p| ≤ 2 * ε → |q| ≤ 2 * ε → ¬ SameParam i j (s + p) (t + q)) ∧
      D.IsProjectionOf L₀ ∧ (D.switch {x}).IsProjectionOf L₁ ∧
      IsCrossingLift L₀ Q 0 i j s t ε a b ∧ IsCrossingLift L₁ Q (25 / 4) i j s t ε a b ∧
      ∀ k u, (L₀ k u ∈ range Q ↔ L₁ k u ∈ range Q) ∧
        (L₀ k u ∉ range Q → L₁ k =ᶠ[𝓝 u] L₀ k) := by
  classical
  obtain ⟨i, j, s, t, hix, hjx, hne, -⟩ := D.exists_over_of_mem_crossings hx
  subst hix
  have hst : D i s = D j t := hjx.symm
  obtain ⟨ε₀, hε₀, hchart, hli, hsep⟩ := D.exists_chart_sep (x₀ := (i, s)) (x₁ := (j, t)) hst hne
  obtain ⟨ε, hε, hεB, hε3, hsep'⟩ := hsep (1 / 2) (by norm_num)
  have hb0 : D.branch (i, s) 0 = D i s := D.branch_zero (i, s)
  have hb1 : D.branch (j, t) 0 = D i s := (D.branch_zero (j, t)).trans hjx
  have hwin : ∀ p q : ℝ, |p| ≤ 3 * ε → |q| ≤ 3 * ε → ¬ SameParam i j (s + p) (t + q) := by
    intro p q hp hq hS
    have he : D.branch (i, s) p + D.branch (j, t) 0 =
        D.branch (i, s) 0 + D.branch (j, t) q := by
      rw [hb0, hb1, show D.branch (i, s) p = D.branch (j, t) q from D.apply_eq_of_sameParam hS,
        add_comm]
    obtain ⟨rfl, h0⟩ := hchart _ _ _ _ (hp.trans hε3) (by rw [abs_zero]; exact hε₀.le)
      (by rw [abs_zero]; exact hε₀.le) (hq.trans hε3) he
    rw [← h0, add_zero, add_zero] at hS
    exact hne hS
  obtain ⟨h0, h0c, h0p, h0v⟩ := D.exists_height
  obtain ⟨l, hl, hov⟩ : ∃ l : ℝ, l ≠ 0 ∧ (D.IsOver i s ↔ l < 0) := by
    by_cases ho : D.IsOver i s
    · exact ⟨-1, by norm_num, iff_of_true ho (by norm_num)⟩
    · exact ⟨1, by norm_num, iff_of_false ho (by norm_num)⟩
  set C : ℝ := h0 j t - 5 * l with hC
  let ζ : ℝ → ℝ := fun w => Real.smoothTransition ((9 / 16 - w ^ 2) / (5 / 16))
  have hζc : ContDiff ℝ ∞ ζ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
  have hζ0 : ∀ w : ℝ, 3 / 4 ≤ |w| → ζ w = 0 := fun w hw =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs w]) (by norm_num))
  have hζ1 : ∀ w : ℝ, |w| ≤ 1 / 2 → ζ w = 1 := fun w hw =>
    Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [sq_abs w, abs_nonneg w])
  have hεπ : 2 * ε < π := by linarith [Real.two_le_pi]
  obtain ⟨χ, hχc, hχp, hχv, hχz⟩ := PeriodicBump.exists_contDiff_periodic_bump hζc
    (by norm_num : (3 / 4 : ℝ) < 1) hζ0 s (by positivity : 0 < 2 * ε) hεπ
  obtain ⟨β, hβc, hβp, hβv, hβz⟩ := PeriodicBump.exists_contDiff_periodic_bump contDiff_squashedBump
    (by norm_num : (1 / 2 : ℝ) < 1) (fun w hw => squashedBump_eq_zero hw) s hε (by linarith)
  -- the heights
  let H : ℝ → Fin n → ℝ → ℝ := fun c k u =>
    h0 k u + if k = i then χ u * (C - h0 i u) + c * l * β u else 0
  have hHc : ∀ c k, ContDiff ℝ ∞ (H c k) := by
    intro c k
    refine (h0c k).add ?_
    by_cases hk : k = i
    · simp only [if_pos hk]
      exact (hχc.mul (contDiff_const.sub (h0c i))).add (contDiff_const.mul hβc)
    · simp only [if_neg hk]
      exact contDiff_const
  have hHp : ∀ c k, Function.Periodic (H c k) (2 * π) := by
    intro c k u
    simp only [H]
    rw [h0p k u, hχp u, h0p i u, hβp u]
  have hHsame : ∀ c {k k' u u'}, SameParam k k' u u' → H c k u = H c k' u' := by
    rintro c k k' u u' ⟨rfl, m, hm⟩
    rw [show u = u' + m * (2 * π) by linarith]
    exact (hHp c k).int_mul m u'
  have hHgraph : ∀ c p, |p| ≤ ε → H c i (s + p) = C + c * l * squashedBump (p / ε) := by
    intro c p hp
    simp only [H, if_pos]
    rw [hχv p (by linarith), hζ1 _ (by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ε), div_le_iff₀ (by positivity)]
      linarith), hβv p hp]
    ring
  have hHoff : ∀ c k u, (∀ p, |p| < 2 * ε → ¬ SameParam k i u (s + p)) → H c k u = h0 k u := by
    intro c k u hu
    simp only [H]
    split
    · rename_i hk
      have hd : ∀ m : ℤ, 2 * ε ≤ |u - s - m * (2 * π)| := fun m =>
        not_lt.1 fun hlt => hu _ hlt ⟨hk, m, by ring⟩
      rw [hχz u hd, hβz u fun m => le_trans (by linarith) (hd m)]
      ring
    · exact add_zero _
  have hHaxis : ∀ c p, |p| ≤ 3 * ε → H c j (t + p) = h0 j (t + p) := fun c p hp =>
    hHoff c j _ fun q hq hS => hwin q p (by linarith) hp hS.symm
  have hg : ContDiff ℝ ∞ fun p => h0 j (t + p) := (h0c j).comp (contDiff_const.add contDiff_id)
  -- the links
  have hlift : ∀ c : ℝ, ∀ D' : PlaneDiagram n, (∀ k u, D' k u = D k u) →
      (∀ k u, D k u ≠ D i s → (D'.IsOver k u ↔ D.IsOver k u)) →
      (D'.IsOver i s ↔ H c j t < H c i s) → H c i s ≠ H c j t →
      ∀ k k' u u', D' k u = D' k' u' → ¬ SameParam k k' u u' →
        (D'.IsOver k u ↔ H c k' u' < H c k u) := by
    intro c D' hD' hov' hat hne' k k' u u' he hne₂
    have heD : D k u = D k' u' := by rw [← hD', he, hD']
    by_cases hxk : D k u = D i s
    · have hj : D'.IsOver j t ↔ H c i s < H c j t := by
        have hx' : ¬ SameParam j i t s := fun h => hne h.symm
        rw [D'.isOver_xor (by rw [hD', hD']; exact hjx) hx', hat, not_lt]
        exact ⟨fun h => lt_of_le_of_ne h hne', le_of_lt⟩
      rcases D.sameParam_or_sameParam hst hxk hne with h1 | h1
      · rcases D.sameParam_or_sameParam hst (heD.symm.trans hxk) hne with h2 | h2
        · exact absurd (h1.trans h2.symm) hne₂
        · rw [D'.over_iff_of_sameParam h1, hHsame c h1, hHsame c h2]
          exact hat
      · rcases D.sameParam_or_sameParam hst (heD.symm.trans hxk) hne with h2 | h2
        · rw [D'.over_iff_of_sameParam h1, hHsame c h1, hHsame c h2]
          exact hj
        · exact absurd (h1.trans h2.symm) hne₂
    · have hfar : ∀ {k k' : Fin n} {u u' : ℝ}, D k u = D k' u' → ¬ SameParam k k' u u' →
          D k u ≠ D i s → H c k u = h0 k u := by
        intro k k' u u' he hne hxk
        refine hHoff c k u fun p hp hS => ?_
        have hk : D k u = D i (s + p) := D.apply_eq_of_sameParam hS
        have h3 : D k' u' = D.branch (i, s) p + D.branch (j, t) 0 - D i s := by
          rw [hb1, add_sub_cancel_right, ← he, hk]
          rfl
        rcases hsep' k' u' p 0 (by linarith) (by rw [abs_zero]; positivity) h3 with
          ⟨-, h4⟩ | ⟨rfl, -⟩
        · exact hne (hS.trans h4.symm)
        · exact hxk (by rw [hk, add_zero])
      have hne₃ : ¬ SameParam k' k u' u := fun h => hne₂ h.symm
      rw [hov' k u hxk, hfar heD hne₂ hxk,
        hfar heD.symm hne₃ (fun h => hxk (heD.trans h))]
      have hv := h0v k u ⟨k', u', heD, hne₂⟩
      have hv' := h0v k' u' ⟨k, u, heD.symm, hne₃⟩
      by_cases ho : D.IsOver k u
      · rw [hv.1 ho, hv'.2 ((D.isOver_xor heD hne₂).1 ho)]
        simp [ho]
      · have ho' : D.IsOver k' u' := not_not.1 fun h => ho ((D.isOver_xor heD hne₂).2 h)
        rw [hv.2 ho, hv'.1 ho']
        simp [ho]
  have hHs : ∀ c, H c i s = C + c * l := fun c => by
    have := hHgraph c 0 (by rw [abs_zero]; exact hε.le)
    rwa [add_zero, zero_div, squashedBump_zero, mul_one] at this
  have hHt : ∀ c, H c j t = h0 j t := fun c => by
    have := hHaxis c 0 (by rw [abs_zero]; positivity)
    rwa [add_zero] at this
  obtain ⟨L₀, hL₀, hz₀⟩ := D.exists_isProjectionOf_of_height (H 0) (hHc 0) (hHp 0)
    (hlift 0 D (fun _ _ => rfl) (fun _ _ _ => Iff.rfl)
      (by rw [hov, hHs, hHt, hC]; constructor <;> intro h <;> linarith)
      (by
        rw [hHs, hHt, hC]
        intro h
        exact hl (by linarith)))
  obtain ⟨L₁, hL₁, hz₁⟩ := (D.switch {D i s}).exists_isProjectionOf_of_height (H (25 / 4))
    (hHc _) (hHp _) (hlift (25 / 4) _ (fun _ _ => rfl)
      (fun k u hku => D.switch_isOver_of_notMem (by simpa using hku))
      (by
        rw [D.switch_isOver_of_mem hst hne (mem_singleton _), hov, hHs, hHt, hC]
        constructor
        · intro h
          rcases lt_or_gt_of_ne hl with h' | h'
          · exact absurd h' h
          · linarith
        · intro h h'
          linarith)
      (by
        rw [hHs, hHt, hC]
        intro h
        exact hl (by linarith)))
  set Q := crossingChart (D.branch (i, s)) (D.branch (j, t)) (D i s) (fun p => h0 j (t + p)) ε l
    with hQ
  have hu := D.contDiff_branch (i, s)
  have hv := D.contDiff_branch (j, t)
  have hεε : ε ≤ ε₀ := by linarith
  have hli' : ∀ p q : ℝ, |p| ≤ ε → |q| ≤ ε →
      LinearIndependent ℝ ![deriv (D.branch (i, s)) p, deriv (D.branch (j, t)) q] :=
    fun p q hp hq => hli p q (hp.trans hεε) (hq.trans hεε)
  have hrange : ∀ {k : Fin n} {u : ℝ} {z : EuclideanSpace ℝ (Fin 3)}, D k u = vertProj z →
      z ∈ range Q →
      (∃ p, |p| < ε ∧ SameParam k i u (s + p)) ∨ ∃ p, |p| < ε ∧ SameParam k j u (t + p) := by
    intro k u z hz hzQ
    obtain ⟨p, q, hp, hq, he⟩ := (mem_range_crossingChart hε hl).1 hzQ
    rcases hsep' k u p q (by linarith) (by linarith) (hz.trans he) with ⟨-, h⟩ | ⟨-, h⟩
    exacts [Or.inl ⟨p, hp, h⟩, Or.inr ⟨q, hq, h⟩]
  set θ : ℝ := ε * (2 / π) * (1 / (1 + (0 : ℝ) ^ 2)) with hθ
  have hθ0 : θ ≠ 0 := (deriv_squash_pos hε 0).ne'
  have hmk : ∀ (c : ℝ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      (∀ k u, D k u = vertProj (L k u)) → (∀ k u, L k u 2 = H c k u) →
      IsCrossingLift L Q c i j s t ε (raisePoint (θ • deriv (D.branch (i, s)) 0, 0))
        (raisePoint (θ • deriv (D.branch (j, t)) 0, θ * deriv (fun p => h0 j (t + p)) 0)) := by
    intro c L hp hz
    have hsm : ∀ k, ContDiff ℝ ∞ (L k) := fun k => contMDiff_iff_contDiff.1 (L.contMDiff k)
    refine ⟨fun y => ?_, fun y => ?_, fun k u h => hrange (hp k u) h, fun y => ?_, fun y => ?_,
      fun p hp2 m => ?_, fun p hp2 m => ?_⟩
    · conv_lhs => rw [← raisePoint_vertProj (L i _), ← hp, hz, hHgraph c _ (abs_squash_lt hε y).le,
        squashedBump_squash hε]
      rw [hQ, crossingChart]
      simp only [graphPoint, squash_zero, add_zero, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
        Complex.add_re, Complex.mul_re, sub_zero, zero_add]
      rw [hb1, add_sub_cancel_right]
      congr 2
      · rw [hC]
        ring
    · conv_lhs => rw [← raisePoint_vertProj (L j _), ← hp, hz,
        hHaxis c _ (by linarith [abs_squash_lt hε y])]
      rw [hQ, crossingChart]
      simp only [Complex.one_im, squash_zero, Complex.one_re, sub_self, mul_zero, add_zero]
      rw [hb0, add_sub_cancel_left]
      rfl
    · rw [hQ, fderiv_crossingChart_apply hu hv hg]
      simp [graphPoint, squash_zero, hθ]
    · rw [hQ, fderiv_crossingChart_apply hu hv hg]
      simp [squash_zero, hθ]
    · have hli₂ := hli p 0 (by linarith) (by rw [abs_zero]; exact hε₀.le)
      rw [D.deriv_branch (i, s) p] at hli₂
      exact smul_deriv_ne_of_linearIndependent (hsm i) (hp i) hli₂ hθ0 m
    · have hli₂ := LinearIndependent.pair_symm_iff.1
        (hli 0 p (by rw [abs_zero]; exact hε₀.le) (by linarith))
      rw [D.deriv_branch (j, t) p] at hli₂
      exact smul_deriv_ne_of_linearIndependent (hsm j) (hp j) hli₂ hθ0 m
  have hD₁ : ∀ k u, D k u = vertProj (L₁ k u) := hL₁.1
  have hmem : ∀ k u, L₀ k u ∈ range Q ↔ L₁ k u ∈ range Q := fun k u => by
    rw [hQ, mem_range_crossingChart hε hl, mem_range_crossingChart hε hl, ← hL₀.1, ← hD₁]
  refine ⟨L₀, L₁, Q, i, j, s, t, ε, _, _, hε, hεB, contDiff_crossingChart hu hv hg,
    crossingChart_injective (fun p q p' q' hp hq hp' hq' => hchart p q p' q' (hp.trans hεε)
      (hq.trans hεε) (hp'.trans hεε) (hq'.trans hεε)) hε hl,
    fderiv_crossingChart_injective hu hv hg hli' hε hl,
    fun p q hp hq => hwin p q (by linarith) (by linarith), hL₀, hL₁, hmk 0 L₀ hL₀.1 hz₀,
    hmk (25 / 4) L₁ hD₁ hz₁, fun k u => ⟨hmem k u, fun hout => ?_⟩⟩
  have hev : ∀ᶠ v in 𝓝 u, H (25 / 4) k v = H 0 k v := by
    by_cases hk : k = i
    · subst hk
      filter_upwards [Metric.ball_mem_nhds u (by positivity : 0 < ε / 2)] with v hv
      have hd : ∀ m : ℤ, ε / 2 ≤ |v - s - m * (2 * π)| := by
        intro m
        have h1 : ε ≤ |u - s - m * (2 * π)| := not_lt.1 fun hlt => hout (by
          obtain ⟨y, hy⟩ := exists_squash_eq hε hlt
          refine ⟨graphPoint 0 y, ?_⟩
          rw [← (hmk 0 L₀ hL₀.1 hz₀).graph y, hy]
          rw [show s + (u - s - m * (2 * π)) = u - m * (2 * π) by ring]
          exact (L₀.periodic k).sub_int_mul_eq m)
        have h2 : |v - u| < ε / 2 := by simpa [Real.dist_eq] using hv
        rw [abs_lt] at h2
        rcases le_abs'.1 h1 with h3 | h3
        · exact le_abs'.2 (Or.inl (by linarith))
        · exact le_abs'.2 (Or.inr (by linarith))
      have hzero : β v = 0 := by
        by_cases hm : ∃ m : ℤ, |v - s - m * (2 * π)| < ε
        · obtain ⟨m, hm⟩ := hm
          have h3 := hβv _ hm.le
          rw [show s + (v - s - m * (2 * π)) = v - m * (2 * π) by ring,
            hβp.sub_int_mul_eq m, squashedBump_eq_zero] at h3
          · exact h3
          · rw [abs_div, abs_of_pos hε, le_div_iff₀ hε]
            linarith [hd m]
        · exact hβz v fun m => not_lt.1 fun h => hm ⟨m, h⟩
      simp only [H, hzero]
      ring_nf
    · exact Filter.Eventually.of_forall fun v => by simp [H, hk]
  filter_upwards [hev] with v hv
  rw [← raisePoint_vertProj (L₁ k v), ← raisePoint_vertProj (L₀ k v), ← hD₁, ← hL₀.1, hz₁, hz₀, hv]

end Lasagna.Winding

end
