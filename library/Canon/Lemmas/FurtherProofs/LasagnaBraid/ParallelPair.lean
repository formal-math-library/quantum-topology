/-
Two crossings of two strands that run alike over a disc.
-/
import Canon.Lemmas.FloerLinks.MoveStep.MovedLink
import Canon.Lemmas.FloerLinks.MoveStep.MoveArcs
import Canon.Lemmas.FloerLinks.MoveStep.NodalArcs

/-!
# Parallel pairs of crossings

A diagram has a parallel pair over a closed disc if two strands cross twice over it, the same one
over at both crossings, and meet the two crossings in one order while they stay over the disc.
This does not depend on the parameters or on shrinking the disc, and on the arcs of a move with
two crossings it says that the arcs meet them in one order.

## Main definitions

* `FurtherProofs.LasagnaBraid.IsParallelPair`: parallel pairs.

## Main results

* `FurtherProofs.LasagnaBraid.isParallelPair_of_addsBigon`: bigons of parallel strands.
* `FurtherProofs.LasagnaBraid.IsParallelPair.moved`, `IsParallelPair.reparam`: invariance.
* `FurtherProofs.LasagnaBraid.IsParallelPair.lt_of_mem`: the order along the arcs of a move.
-/

noncomputable section

open Set Metric
open scoped Manifold

open Diagram (SameParam PlaneDiagram)
open FloerLinks.MoveStep

namespace FurtherProofs.LasagnaBraid

variable {n : ℕ} {D : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- Two strands cross at two different points over the closed disc, the first one over at both,
and both meet the points in one order without leaving the disc between them. -/
def IsParallelPair (D : PlaneDiagram n) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop :=
  ∃ (i j : Fin n) (o u : Fin 2 → ℝ), o 0 < o 1 ∧ u 0 < u 1 ∧
    (∀ w ∈ Icc (o 0) (o 1), D i w ∈ closedBall c r) ∧
    (∀ w ∈ Icc (u 0) (u 1), D j w ∈ closedBall c r) ∧
    (∀ e, D i (o e) = D j (u e) ∧ ¬ SameParam i j (o e) (u e) ∧ D.IsOver i (o e)) ∧
    D i (o 0) ≠ D i (o 1)

/-- A bigon whose arcs meet the crossings in one order has a parallel pair. -/
theorem isParallelPair_of_addsBigon {H : PlaneDiagram n} {i j : Fin n} {a b a' b' : ℝ}
    {p q : ℝ × ℝ} (h : D.AddsBigon H c r i j a b a' b' p q) (hpq : p.2 < q.2) :
    IsParallelPair H c r := by
  obtain ⟨⟨-, -, hmH⟩, -, -, -, s₄, -, -, hlt, o₁, o₂⟩ := id h
  have hp := h.fst_mem_arcMeet
  have hq := h.snd_mem_arcMeet
  refine ⟨i, j, ![p.1, q.1], ![p.2, q.2], hlt, hpq,
    fun w hw => (hmH.1 i w).2 (.inl (PlaneDiagram.onArc_of_mem
      ⟨hp.1.1.trans hw.1, hw.2.trans hq.1.2⟩)),
    fun w hw => (hmH.1 j w).2 (.inr (PlaneDiagram.onArc_of_mem
      ⟨hp.2.1.1.trans hw.1, hw.2.trans hq.2.1.2⟩)),
    Fin.forall_fin_two.2 ⟨⟨hp.2.2, h.not_sameParam hp.1 hp.2.1, o₁⟩,
      hq.2.2, h.not_sameParam hq.1 hq.2.1, o₂⟩, fun he => ?_⟩
  have hmem : (p.1, q.1) ∈ H.arcSelfMeet i a b := ⟨hp.1, hq.1, hlt, he⟩
  rw [s₄] at hmem
  exact hmem

/-- Shrinking the disc keeps a parallel pair. -/
theorem IsParallelPair.moved (h : IsParallelPair D c r) (K : DiscShrink c r) :
    IsParallelPair (K.diagram D) c r := by
  obtain ⟨i, j, o, u, ho, hu, hio, hju, hx, hne⟩ := h
  exact ⟨i, j, o, u, ho, hu, fun w hw => K.mem_closedBall _ (hio w hw),
    fun w hw => K.mem_closedBall _ (hju w hw),
    fun e => ⟨congrArg K.map (hx e).1, (hx e).2⟩, fun he => hne (K.map.injective he)⟩

/-- A change of the parameters keeps a parallel pair. -/
theorem IsParallelPair.reparam (h : IsParallelPair D c r) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, Diagram.IsCircleReparam (φ i)) :
    IsParallelPair (reparamDiagram D φ hφ) c r := by
  obtain ⟨i, j, o, u, ho, hu, hio, hju, hx, hne⟩ := h
  have hm : ∀ l, StrictMono (φ l) := fun l => (hφ l).strictMono
  choose o' ho' using fun e => (hφ i).surjective (o e)
  choose u' hu' using fun e => (hφ j).surjective (u e)
  refine ⟨i, j, o', u', (hm i).lt_iff_lt.1 (by rwa [ho', ho']),
    (hm j).lt_iff_lt.1 (by rwa [hu', hu']),
    fun w hw => hio _ ⟨ho' 0 ▸ (hm i).monotone hw.1, ho' 1 ▸ (hm i).monotone hw.2⟩,
    fun w hw => hju _ ⟨hu' 0 ▸ (hm j).monotone hw.1, hu' 1 ▸ (hm j).monotone hw.2⟩,
    fun e => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hx e
    rw [← ho' e, ← hu' e] at h1 h2
    rw [← ho' e] at h3
    exact ⟨h1, fun hs => h2 ((Diagram.sameParam_reparam_iff hφ).2 hs), h3⟩
  · show D i (φ i (o' 0)) ≠ D i (φ i (o' 1))
    rwa [ho', ho']

/-- An interval of parameters over the disc lies in one lift of one arc. -/
theorem exists_arc_of_interval {κ : Type*} [Finite κ]
    {f : Fin 2 → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {I : κ → Fin n} {lo hi : κ → ℝ}
    (h : IsArcPair f c r I lo hi) (e : Fin 2) {i : Fin n} {s t : ℝ} (hst : s ≤ t)
    (hin : ∀ w ∈ Icc s t, f e i w ∈ closedBall c r) :
    ∃ (q : κ) (z : ℤ), I q = i ∧ s + z * (2 * Real.pi) ∈ Icc (lo q) (hi q) ∧
      t + z * (2 * Real.pi) ∈ Icc (lo q) (hi q) := by
  obtain ⟨q, rfl, z, hz⟩ := (h.closed_iff e i s).1 (mem_closedBall.1 (hin s ⟨le_rfl, hst⟩))
  refine ⟨q, z, rfl, hz, by linarith [hz.1], not_lt.1 fun hlt => ?_⟩
  obtain ⟨δ, hδ, hout, -, -⟩ := h.neg.exists_side q
  set η := min δ (t + z * (2 * Real.pi) - hi q)
  have hη : 0 < η := lt_min hδ (by linarith)
  refine hout (-(hi q + η)) ⟨by linarith [min_le_left δ (t + z * (2 * Real.pi) - hi q)],
    by linarith⟩ ((h.neg.closed_iff e (I q) _).1 ?_)
  show dist (f e (I q) (-(-(hi q + η)))) c ≤ r
  rw [neg_neg, show hi q + η = hi q + η - z * (2 * Real.pi) + z * (2 * Real.pi) by ring,
    (h.periodic e (I q)).int_mul z]
  exact mem_closedBall.1 (hin _ ⟨by linarith [hz.2],
    by linarith [min_le_right δ (t + z * (2 * Real.pi) - hi q)]⟩)

variable {P : Fin 2 → PlaneDiagram n} {a : ℕ} {I : Fin a → Fin n} {lo hi : Fin a → ℝ}

/-- **The arcs of a move meet a parallel pair in one order**: where they have no other crossing,
along the arc over and along the arc under. -/
theorem IsParallelPair.lt_of_mem (h : IsParallelPair (P 1) c r) (hA : IsMoveArcs P c r I lo hi)
    (hcard : (arcCrossings (P 1) I lo hi).ncard = 2) {y y' : (Fin a × ℝ) × Fin a × ℝ}
    (hy : y ∈ arcCrossings (P 1) I lo hi) (hy' : y' ∈ arcCrossings (P 1) I lo hi)
    (hlt : y.1.2 < y'.1.2) : y.2.1 = y'.2.1 ∧ y.2.2 < y'.2.2 := by
  obtain ⟨i, j, o, u, ho, hu, hio, hju, hx, hne⟩ := h
  obtain ⟨q, z, rfl, hq₀, hq₁⟩ := exists_arc_of_interval hA.pair 1 ho.le hio
  obtain ⟨q', z', rfl, hq₀', hq₁'⟩ := exists_arc_of_interval hA.pair 1 hu.le hju
  have hO : ∀ v : ℝ, P 1 (I q) (v + z * (2 * Real.pi)) = P 1 (I q) v := fun v =>
    ((P 1).periodic (I q)).int_mul z v
  have hU : ∀ v : ℝ, P 1 (I q') (v + z' * (2 * Real.pi)) = P 1 (I q') v := fun v =>
    ((P 1).periodic (I q')).int_mul z' v
  let Y : Fin 2 → (Fin a × ℝ) × Fin a × ℝ := fun e =>
    ((q, o e + z * (2 * Real.pi)), q', u e + z' * (2 * Real.pi))
  have hY : ∀ e, Y e ∈ arcCrossings (P 1) I lo hi := by
    intro e
    obtain ⟨h1, h2, h3⟩ := hx e
    refine ⟨?_, ?_, (hO _).trans (h1.trans (hU _).symm), ?_, ?_⟩
    · fin_cases e
      exacts [hq₀, hq₁]
    · fin_cases e
      exacts [hq₀', hq₁']
    · rintro ⟨hqq, m, hm⟩
      exact h2 ⟨hqq, m - z + z', by push_cast; linarith⟩
    · have hper : Function.Periodic ((P 1).IsOver (I q)) (2 * Real.pi) := fun v =>
        propext ((P 1).isOver_periodic' (I q) v)
      exact (hper.int_mul z _).mpr h3
  have hYne : Y 0 ≠ Y 1 := fun he => ho.ne (by
    have := congrArg (fun w : (Fin a × ℝ) × Fin a × ℝ => w.1.2) he
    simpa [Y] using this)
  have hset : arcCrossings (P 1) I lo hi = {Y 0, Y 1} :=
    (eq_of_subset_of_ncard_le (pair_subset_iff.2 ⟨hY 0, hY 1⟩)
      (by rw [hcard, ncard_pair hYne]) (hA.finite 1)).symm
  rw [hset] at hy hy'
  rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
  · exact absurd hlt (lt_irrefl _)
  · exact ⟨rfl, by simpa [Y] using hu⟩
  · exact absurd hlt (by simpa [Y] using ho.le)
  · exact absurd hlt (lt_irrefl _)

end FurtherProofs.LasagnaBraid

end
