import Canon.Lemmas.HigherFusion.GappedBoundary.ChartBordism

/-!
# Arcs in the plane, thickened in two directions

The graph `t₁ = a x² + g(t₀)` over the plane of the coordinates `(x, t₀)`, times the direction
`t₂`, framed by its components along `x`, `t₀` and `t₂`, for `a` and `g` moving with a time. Cut
by intervals it is a bordism as soon as over the cuts of the direction `0` the values of `g` miss
the box and over the box the critical values of `g` miss the cuts of the direction `1`. Circles,
arcs, discs and saddles of the framed bordisms are of this shape.

## Main definitions

* `HigherFusion.Arc.chart`: the chart.

## Main results

* `HigherFusion.Arc.isBordism_chart`: the conditions for a bordism.
* `HigherFusion.Arc.bordism_eq_bordism`: bordisms with the same intervals and functions agree.
-/

open CategoryTheory Bundle
open scoped ContDiff Topology

noncomputable section

namespace HigherFusion.Arc

open HigherBord BdryChart

variable {k : Fin 3 → ℕ} {a : ℝ → ℝ} {g : ℝ → ℝ → ℝ}

/-- The point `(x, t₀, t₂)` in `ℝ × ℝ^3`. -/
def pos (a : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (q : ℝ × (Fin 3 → ℝ)) :
    (Fin 1 → ℝ) × (Fin 3 → ℝ) :=
  (fun _ => q.2 0, ![q.2 1, a q.1 * q.2 0 ^ 2 + g q.1 (q.2 1), q.2 2])

/-- The chart of the graph `t₁ = a x² + g(t₀)`, with the framing of the plane. -/
def chart (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ (Function.uncurry g)) : BdryChart 2 0 where
  pos := pos a g
  coord q := ![q.2.1 0, q.2.2 0, q.2.2 2]
  basis _ i := Pi.single i 1
  contDiff_pos := (contDiff_pi.2 fun _ => by fun_prop).prodMk (contDiff_pi.2 fun i => by
    fin_cases i
    · exact (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) => q.2 1)
    · exact ((ha.comp contDiff_fst).mul (by fun_prop)).add
        (hg.comp (contDiff_fst.prodMk (by fun_prop)))
    · exact (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) => q.2 2))
  contDiff_coord := contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop
  coord_pos q := by
    funext i
    fin_cases i <;> simp [pos]
  continuous_basis := continuous_const
  linearIndependent_basis _ := Pi.linearIndependent_single_one (Fin 3) ℝ

variable {ha : ContDiff ℝ ∞ a} {hg : ContDiff ℝ ∞ (Function.uncurry g)}

/-- The derivative of the chart. -/
theorem deriv_chart (τ : ℝ) (p v : Fin 3 → ℝ) :
    (chart ha hg).deriv (τ, p) v =
      (fun _ => v 0, ![v 1, 2 * a τ * p 0 * v 0 + deriv (g τ) (p 1) * v 1, v 2]) := by
  refine deriv_apply_eq _ ?_
  have e : ∀ i, HasDerivAt (fun ε : ℝ => p i + ε * v i) (v i) 0 := fun i =>
    (hasDerivAt_mul_const (v i)).const_add (p i)
  have hgτ : ContDiff ℝ ∞ (g τ) := hg.comp (contDiff_const.prodMk contDiff_id)
  have hc : HasDerivAt (fun ε : ℝ => g τ (p 1 + ε * v 1)) (deriv (g τ) (p 1) * v 1) 0 :=
    HasDerivAt.comp_of_eq 0 (hgτ.differentiable (by simp) (p 1)).hasDerivAt (e 1) (by simp)
  refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun _ => e 0) (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · exact e 1
  · refine ((((e 0).pow 2).const_mul (a τ)).add hc).congr_deriv ?_
    simp
    ring
  · exact e 2

/-- The conditions for a bordism: `a` is positive, over the cuts of the direction `0` the values
of `g` miss the box, and over the box the critical values of `g` miss the cuts of the
direction `1`. -/
theorem isBordism_chart {J J' : ∀ i, IntSimplex (k i) 0}
    (hpos : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 < a τ)
    (h₀ : ∀ j, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ t, intA J J' τ 0 j ≤ t → t ≤ intB J J' τ 0 j →
      g τ t ≤ intA J J' τ 1 0 ∨ intB J J' τ 1 (Fin.last _) ≤ g τ t)
    (h₁ : ∀ j, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ t, intA J J' τ 0 0 < t →
      t < intB J J' τ 0 (Fin.last _) → deriv (g τ) t = 0 →
        g τ t < intA J J' τ 1 j ∨ intB J J' τ 1 j < g τ t ∨
          g τ t ≤ intA J J' τ 1 0 ∨ intB J J' τ 1 (Fin.last _) ≤ g τ t) :
    (chart ha hg).IsBordism J J' where
  isBounded := by
    let S : Set (ℝ × ℝ) := (fun q : ℝ × ℝ => (q.1,
      (1 - q.2) * intA J J' q.1 0 0 + q.2 * intB J J' q.1 0 (Fin.last _))) ''
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
    have hA : ∀ i j, Continuous fun τ => intA J J' τ i j := fun i j => by
      unfold intA; fun_prop
    have hB : ∀ i j, Continuous fun τ => intB J J' τ i j := fun i j => by
      unfold intB; fun_prop
    have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image
      (continuous_fst.prodMk (((continuous_const.sub continuous_snd).mul
        ((hA 0 0).comp continuous_fst)).add (continuous_snd.mul ((hB 0 _).comp continuous_fst))))
    have hc : ContinuousOn (fun q : ℝ × ℝ =>
        |(intB J J' q.1 1 (Fin.last _) - g q.1 q.2) / a q.1|) S := by
      refine (((hB 1 _).comp continuous_fst).sub hg.continuous).continuousOn.div
        (ha.continuous.comp continuous_fst).continuousOn (fun q hq => ?_) |>.abs
      obtain ⟨q', hq', rfl⟩ := hq
      exact (hpos _ hq'.1).ne'
    obtain ⟨M, hM⟩ := (hS.image_of_continuousOn hc).bddAbove
    refine ⟨M + 1, fun τ hτ p hp => ?_⟩
    have hh : a τ * p 0 ^ 2 + g τ (p 1) < intB J J' τ 1 (Fin.last _) := (hp 1).2
    have hlt : intA J J' τ 0 0 < p 1 := (hp 0).1
    have hlt' : p 1 < intB J J' τ 0 (Fin.last _) := (hp 0).2
    have hmem : (τ, p 1) ∈ S := by
      refine ⟨(τ, (p 1 - intA J J' τ 0 0) /
        (intB J J' τ 0 (Fin.last _) - intA J J' τ 0 0)), ⟨hτ, ?_, ?_⟩, ?_⟩
      · exact div_nonneg (by linarith) (by linarith)
      · exact (div_le_one (by linarith)).2 (by linarith)
      · refine Prod.ext rfl ?_
        have : intB J J' τ 0 (Fin.last _) - intA J J' τ 0 0 ≠ 0 := by linarith
        simp only
        field_simp
        ring
    have hM' := (le_abs_self _).trans (hM ⟨_, hmem, rfl⟩)
    have hx : p 0 ^ 2 < M := by
      refine lt_of_lt_of_le ?_ hM'
      rw [lt_div_iff₀ (hpos τ hτ)]
      linarith
    refine (pi_norm_le_iff_of_nonneg (by nlinarith [sq_nonneg (p 0)])).2 fun _ => ?_
    show |p 0| ≤ M + 1
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (p 0 + 1)], by nlinarith [sq_nonneg (p 0 - 1)]⟩
  cut i j τ hτ p hp hA hB t := by
    have hd := deriv_chart (ha := ha) (hg := hg) τ p
    have hpa := hpos τ hτ
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have hx : p 0 ≠ 0 := by
        intro h
        have h1 : intA J J' τ 1 0 < a τ * p 0 ^ 2 + g τ (p 1) := (hp 1).1
        have h2 : a τ * p 0 ^ 2 + g τ (p 1) < intB J J' τ 1 (Fin.last _) := (hp 1).2
        rw [h] at h1 h2
        rcases h₀ j τ hτ (p 1) hA hB with h' | h' <;> linarith
      refine ⟨![(t 1 - deriv (g τ) (p 1) * t 0) / (2 * a τ * p 0), t 0, t 2], fun m _ => ?_⟩
      rw [hd]
      fin_cases m <;> simp
      field_simp
      ring
    · by_cases hx : p 0 = 0
      · have hg' : deriv (g τ) (p 1) ≠ 0 := by
          intro h
          have hA' : intA J J' τ 1 j ≤ a τ * p 0 ^ 2 + g τ (p 1) := hA
          have hB' : a τ * p 0 ^ 2 + g τ (p 1) ≤ intB J J' τ 1 j := hB
          have h1 : intA J J' τ 1 0 < a τ * p 0 ^ 2 + g τ (p 1) := (hp 1).1
          have h2 : a τ * p 0 ^ 2 + g τ (p 1) < intB J J' τ 1 (Fin.last _) := (hp 1).2
          rw [hx] at hA' hB' h1 h2
          rcases h₁ j τ hτ (p 1) (hp 0).1 (hp 0).2 h with h' | h' | h' | h' <;> linarith
        refine ⟨![0, t 1 / deriv (g τ) (p 1), t 2], fun m hm => ?_⟩
        rw [hd]
        fin_cases m <;> simp at hm ⊢
        field_simp
      · refine ⟨![t 1 / (2 * a τ * p 0), 0, t 2], fun m hm => ?_⟩
        rw [hd]
        fin_cases m <;> simp at hm ⊢
        field_simp
    · refine ⟨![0, 0, t 2], fun m hm => ?_⟩
      rw [hd]
      fin_cases m <;> simp at hm ⊢

/-- Bordisms of graphs agree when their intervals and, at the times of the points, their
functions do. -/
theorem bordism_eq_bordism {a' : ℝ → ℝ} {g' : ℝ → ℝ → ℝ} {ha' : ContDiff ℝ ∞ a'}
    {hg' : ContDiff ℝ ∞ (Function.uncurry g')} {l : ℕ} {J J' I I' : ∀ i, IntSimplex (k i) 0}
    (h : (chart ha hg).IsBordism J J') (h' : (chart ha' hg').IsBordism I I')
    (w w' : Fin (l + 1) → ℝ) (hI : moving J J' w = moving I I' w')
    (hag : ∀ s : ExtSimplex l, a (ExtSimplex.stepTime w s) = a' (ExtSimplex.stepTime w' s) ∧
      g (ExtSimplex.stepTime w s) = g' (ExtSimplex.stepTime w' s)) :
    bordism h w = bordism h' w' := by
  refine BdryChart.bordism_eq_bordism h h' w w' hI (Equiv.refl _) fun s p _ => ?_
  obtain ⟨ea, eg⟩ := hag s
  constructor
  · simp only [Equiv.refl_apply, chart, pos, ea, eg]
  · intro i
    simp only [Equiv.refl_apply, BdryChart.frame, deriv_chart, ea, eg]
    rfl

/-- The points of the bordism of a graph: over a point of the box on the graph, the tangent
vectors with their components along `x`, `t₀` and `t₂`. -/
theorem mem_graph_chart {l : ℕ} {J J' : ∀ i, IntSimplex (k i) 0} {w : Fin (l + 1) → ℝ}
    {z : CobordismProgram.Fold.FrGraph 2 3 l} :
    z ∈ (chart ha hg).graph w J J' ↔
      z.1.1.2.1 ∈ box J J' (ExtSimplex.stepTime w z.1.1.2.2) ∧ ∃ x : ℝ,
        z.1.1.1 = extendZero 1 (fun _ => x) ∧
        z.1.1.2.1 1 = a (ExtSimplex.stepTime w z.1.1.2.2) * x ^ 2 +
          g (ExtSimplex.stepTime w z.1.1.2.2) (z.1.1.2.1 0) ∧
        z.1.2.1 = extendZero 1 (fun _ => CobordismProgram.Fold.frameCoord z 0) ∧
        z.1.2.2 = ![CobordismProgram.Fold.frameCoord z 1,
          2 * a (ExtSimplex.stepTime w z.1.1.2.2) * x * CobordismProgram.Fold.frameCoord z 0 +
            deriv (g (ExtSimplex.stepTime w z.1.1.2.2)) (z.1.1.2.1 0) *
              CobordismProgram.Fold.frameCoord z 1,
          CobordismProgram.Fold.frameCoord z 2] := by
  generalize hτ : ExtSimplex.stepTime w z.1.1.2.2 = τ
  have hsum : ∀ p : Fin 3 → ℝ,
      ∑ i, CobordismProgram.Fold.frameCoord z i • (chart ha hg).frame (τ, p) i =
        (fun _ => CobordismProgram.Fold.frameCoord z 0,
          ![CobordismProgram.Fold.frameCoord z 1,
            2 * a τ * p 0 * CobordismProgram.Fold.frameCoord z 0 +
              deriv (g τ) (p 1) * CobordismProgram.Fold.frameCoord z 1,
            CobordismProgram.Fold.frameCoord z 2]) := fun p => by
    change ∑ i, CobordismProgram.Fold.frameCoord z i •
      (chart ha hg).deriv (τ, p) (Pi.single i 1) = _
    rw [Fin.sum_univ_three, deriv_chart, deriv_chart, deriv_chart]
    refine Prod.ext (funext fun _ => ?_) (funext fun m => ?_)
    · simp
    · fin_cases m <;> simp
      ring
  simp only [BdryChart.graph, Set.mem_ofPred_eq, hτ, hsum]
  constructor
  · rintro ⟨hb, p, hp, hv⟩
    have hx : z.1.1.1 = extendZero 1 (fun _ => p 0) := congrArg Prod.fst hp
    have ht : z.1.1.2.1 = ![p 1, a τ * p 0 ^ 2 + g τ (p 1), p 2] := congrArg Prod.snd hp
    have ht0 : z.1.1.2.1 0 = p 1 := congrFun ht 0
    refine ⟨hb, p 0, hx, ?_, (congrArg Prod.fst hv :), ?_⟩
    · rw [ht0]
      exact congrFun ht 1
    · rw [ht0]
      exact congrArg Prod.snd hv
  · rintro ⟨hb, x, hx, h1, hv1, hv2⟩
    refine ⟨hb, ![x, z.1.1.2.1 0, z.1.1.2.1 2], ?_, ?_⟩
    · refine Prod.ext hx (funext fun m => ?_)
      fin_cases m
      · rfl
      · exact h1
      · rfl
    · exact Prod.ext hv1 hv2

end HigherFusion.Arc

end
