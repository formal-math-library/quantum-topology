/-
The runs to the waiting crossing of a pair made in a disc.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Shell.Proofs.PairDrawings
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.EventSegment

/-!
# Runs to the waiting crossing

Where a move makes two crossings in a disc and two components run between them over the disc,
meeting the waiting one first, each runs to the waiting crossing from just outside the disc
through simple points.

## Main results

* `KhovanovStudies.LasagnaBraid.runsIn_of_arcs`: the run of one component.
* `KhovanovStudies.LasagnaBraid.isWaitingEnd_of_arcs`: **the waiting crossing.**
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set Metric
open Diagram (PlaneDiagram vertProj SameParam)
open FloerLinks FurtherProofs.LasagnaBraid
open scoped Manifold

namespace KhovanovStudies.LasagnaBraid

variable {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {forth : Bool}

/-- **A component runs to the waiting crossing** from just outside the disc through simple
points. -/
theorem runsIn_of_arcs (hmove : IsPairMove L L' c r) (hmake : MakesPairOver L L' c r)
    {z : Fin 2 → ℝ × ℝ} (hz : z 0 ≠ z 1) {i j : Fin n} (hij : i ≠ j) {μ ν : Fin 2 → ℝ}
    (hμ : ∀ a, planeProj (L' i (μ a)) = z a) (hν : ∀ a, planeProj (L' j (ν a)) = z a)
    (horder : bif forth then μ 1 < μ 0 else μ 0 < μ 1)
    (hdisc : ∀ w ∈ uIcc (μ 1) (μ 0), vertProj (L' i w) ∈ closedBall c r) :
    RunsIn L' c r forth i (μ 1) := by
  obtain ⟨P, I, lo, hi, hP, -, hA⟩ := hmove.symm
  obtain ⟨-, p, q', -, -, hall⟩ := hmake
  have hdbl : ∀ a, IsDouble L' (L' i (μ a)) := fun a =>
    isDouble_of_planeProj_eq L' ((hμ a).trans (hν a).symm) fun hs => hij hs.1
  have hmem : ∀ a, μ a ∈ uIcc (μ 1) (μ 0) :=
    Fin.forall_fin_two.2 ⟨right_mem_uIcc, left_mem_uIcc⟩
  -- the double points of the component over the disc are at the two marks
  have honly : ∀ v, IsDouble L' (L' i v) → vertProj (L' i v) ∈ closedBall c r →
      ∃ a, SameParam i i (μ a) v := by
    intro v hv hin
    obtain ⟨a, ha⟩ : ∃ a, planeProj (L' i v) = z a := by
      have h₀ := hall _ _ (hdbl 0) (hdisc _ (hmem 0))
      have h₁ := hall _ _ (hdbl 1) (hdisc _ (hmem 1))
      rw [hμ] at h₀ h₁
      rcases hall i v hv hin with e | e <;> rcases h₀ with e₀ | e₀ <;> rcases h₁ with e₁ | e₁ <;>
        first | exact ⟨0, e.trans e₀.symm⟩ | exact ⟨1, e.trans e₁.symm⟩ |
          exact absurd (e₀.trans e₁.symm) hz
    refine ⟨a, (FurtherProofs.LasagnaBraid.eq_or_eq_of_double hP
      ((hμ a).trans (hν a).symm) ((hν a).trans ha.symm) fun e => ?_).resolve_right
        fun hs => hij hs.1.symm⟩
    exact hij (L'.injective e).1
  have hin : ∀ w ∈ uIcc (μ 1) (μ 0), P 0 i w ∈ closedBall c r := fun w hw => by
    rw [hP.1]; exact hdisc w hw
  have hne : μ 1 ≠ μ 0 := fun e => hz (by rw [← hμ, ← hμ, e])
  obtain ⟨q, m, rfl, hq₁, hq₂⟩ := exists_arc_of_interval hA.pair 0
    (i := i) (s := min (μ 1) (μ 0)) (t := max (μ 1) (μ 0)) min_le_max hin
  have hper : ∀ w, L' (I q) (w + m * (2 * Real.pi)) = L' (I q) w :=
    fun w => (L'.periodic (I q)).int_mul m w
  have hμI : ∀ a, μ a + m * (2 * Real.pi) ∈ Icc (lo q) (hi q) := fun a =>
    ⟨hq₁.1.trans (by linarith [(hmem a).1]), le_trans (by linarith [(hmem a).2]) hq₂.2⟩
  -- a point of the arc other than the marks is simple
  have harc : ∀ v, v + m * (2 * Real.pi) ∈ Icc (lo q) (hi q) →
      IsDouble L' (L' (I q) v) → ∃ a, v = μ a := by
    intro v hv hd
    have hv' : vertProj (L' (I q) v) ∈ closedBall c r := by
      rw [← hP.1]
      exact mem_closedBall.2 ((hA.pair.closed_iff 0 (I q) v).2 ⟨q, rfl, m, hv⟩)
    obtain ⟨a, -, l, hl⟩ := honly v hd hv'
    refine ⟨a, ?_⟩
    obtain rfl : l = 0 := by
      refine Int.abs_lt_one_iff.1 ?_
      have hpos := Real.two_pi_pos
      have hsh := hA.pair.short q
      have h₁ : ((|l| : ℤ) : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
        rw [Int.cast_abs, ← abs_of_pos hpos, ← abs_mul, ← hl, abs_of_pos hpos, one_mul, abs_lt]
        exact ⟨by linarith [hv.2, (hμI a).1], by linarith [hv.1, (hμI a).2]⟩
      exact_mod_cast lt_of_mul_lt_mul_right h₁ hpos.le
    simp at hl
    linarith
  cases forth with
  | true =>
    obtain ⟨δ, hδ, hout, -, -⟩ := hA.pair.exists_side q
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (MoveStep.isOpen_isSimpleAt P (I q)) (lo q)
      (hA.pair.lo_simple q)
    have hη : 0 < min δ (ε / 2) := lt_min hδ (half_pos hε)
    have hlt : μ 1 < μ 0 := horder
    refine ⟨lo q - min δ (ε / 2) - m * (2 * Real.pi), ?_, fun h => ?_, fun v hv hne' hd => ?_⟩
    · show _ < μ 1
      linarith [(hμI 1).1]
    · refine hout (lo q - min δ (ε / 2))
        ⟨by linarith [min_le_left δ (ε / 2)], by linarith⟩ ((hA.pair.closed_iff 0 _ _).1 ?_)
      rw [← hper, sub_add_cancel, ← hP.1] at h
      exact mem_closedBall.1 h
    · rw [uIcc_of_le (by linarith [(hμI 1).1])] at hv
      by_cases hb : v + m * (2 * Real.pi) < lo q
      · refine Sweep.not_isDouble_of_isSimpleAt hP (hball ?_) (by rwa [hper])
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hv.1, min_le_right δ (ε / 2)]
      · obtain ⟨a, rfl⟩ := harc v ⟨not_lt.1 hb, by linarith [hv.2, (hμI 1).2]⟩ hd
        fin_cases a
        · exact absurd hv.2 (not_le.2 hlt)
        · exact hne' rfl
  | false =>
    obtain ⟨δ, hδ, hout, -, -⟩ := hA.pair.neg.exists_side q
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (MoveStep.isOpen_isSimpleAt P (I q)) (hi q)
      (hA.pair.hi_simple q)
    have hη : 0 < min δ (ε / 2) := lt_min hδ (half_pos hε)
    have hlt : μ 0 < μ 1 := horder
    refine ⟨hi q + min δ (ε / 2) - m * (2 * Real.pi), ?_, fun h => ?_, fun v hv hne' hd => ?_⟩
    · show μ 1 < _
      linarith [(hμI 1).2]
    · refine hout (-(hi q + min δ (ε / 2)))
        ⟨by linarith [min_le_left δ (ε / 2)], by linarith⟩ ((hA.pair.neg.closed_iff 0 _ _).1 ?_)
      rw [← hper, sub_add_cancel, ← hP.1] at h
      show dist (P 0 (I q) (-(-(hi q + min δ (ε / 2))))) c ≤ r
      rw [neg_neg]
      exact mem_closedBall.1 h
    · rw [uIcc_of_ge (by linarith [(hμI 1).2])] at hv
      by_cases hb : hi q < v + m * (2 * Real.pi)
      · refine Sweep.not_isDouble_of_isSimpleAt hP (hball ?_) (by rwa [hper])
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hv.2, min_le_right δ (ε / 2)]
      · obtain ⟨a, rfl⟩ := harc v ⟨by linarith [hv.1, (hμI 1).1], not_lt.1 hb⟩ hd
        fin_cases a
        · exact absurd hv.1 (not_le.2 hlt)
        · exact hne' rfl

/-- **The waiting crossing of a pair made in a disc.** -/
theorem isWaitingEnd_of_arcs (hmove : IsPairMove L L' c r) (hmake : MakesPairOver L L' c r)
    {z : Fin 2 → ℝ × ℝ} (hz : z 0 ≠ z 1) {hi lo : Fin n} (hne : hi ≠ lo) {μ ν : Fin 2 → ℝ}
    (hμ : ∀ a, planeProj (L' hi (μ a)) = z a) (hν : ∀ a, planeProj (L' lo (ν a)) = z a)
    (hlt : L' lo (ν 1) 2 < L' hi (μ 1) 2)
    (hμo : bif forth then μ 1 < μ 0 else μ 0 < μ 1) (hνo : bif forth then ν 1 < ν 0 else ν 0 < ν 1)
    (hμd : ∀ w ∈ uIcc (μ 1) (μ 0), vertProj (L' hi w) ∈ closedBall c r)
    (hνd : ∀ w ∈ uIcc (ν 1) (ν 0), vertProj (L' lo w) ∈ closedBall c r) :
    IsWaitingEnd L' c r forth (z 1) hi lo :=
  ⟨μ 1, ν 1, hμ 1, hν 1, hlt, runsIn_of_arcs hmove hmake hz hne hμ hν hμo hμd,
    runsIn_of_arcs hmove hmake hz hne.symm hν hμ hνo hνd⟩

/-- The second link of a parallel pair has a double point over the disc. -/
theorem exists_double_of_makesParallelPair (h : MakesParallelPair L L' c r) :
    ∃ i θ, IsDouble L' (L' i θ) ∧ vertProj (L' i θ) ∈ closedBall c r := by
  obtain ⟨P, I, lo, hi, -, hP, -, i, j, o, u, ho, -, hio, -, hx, -⟩ := h
  obtain ⟨he, hne, -⟩ := hx 0
  rw [hP.1, hP.1] at he
  exact ⟨i, o 0, isDouble_of_planeProj_eq L' ((vertProj_eq_iff _ _).1 he) hne,
    hP.1 i (o 0) ▸ hio _ (left_mem_Icc.2 ho.le)⟩

end KhovanovStudies.LasagnaBraid

end
