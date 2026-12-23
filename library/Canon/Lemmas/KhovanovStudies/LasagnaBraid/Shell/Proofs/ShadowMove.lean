/-
Moves of two arcs read on the twins of the links.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.EventSegment

/-!
# A move of twins

If two links differ by a move of two arcs in a disc, over which the first has no double point,
and two links with the same shadows rest outside the disc and reverse the double points of the
second over it, then these two differ by a move of the same arcs.

## Main results

* `KhovanovStudies.LasagnaBraid.isPairMove_of_shadow`: **the move of the twins.**
-/

noncomputable section

open FoamCat Knot Set Metric
open Diagram (PlaneDiagram vertProj SameParam)
open FoamCat.DrawingCode (IsDouble)
open FloerLinks FurtherProofs.LasagnaBraid
open scoped Manifold

namespace KhovanovStudies.LasagnaBraid

variable {n : ℕ} {L L' K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- A point over another one at a different parameter is a double point. -/
theorem isDouble_of_planeProj_eq (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n}
    {s t : ℝ} (h : planeProj (L i s) = planeProj (L j t)) (hne : ¬ SameParam i j s t) :
    IsDouble L (L i s) :=
  ⟨mem_iUnion.2 ⟨i, s, rfl⟩, L j t, mem_iUnion.2 ⟨j, t, rfl⟩,
    fun e => hne (L.injective e.symm), h.symm⟩

/-- Off the open arcs a move of two arcs has no double points on the circle of the disc. -/
theorem notMem_closedBall_of_notInArcs {P : Fin 2 → PlaneDiagram n} {I : Fin 2 → Fin n}
    {lo hi : Fin 2 → ℝ} (hA : MoveStep.IsMoveArcs P c r I lo hi) {e : Fin 2} {i j : Fin n}
    {s t : ℝ} (hs : ¬ MoveStep.InArcs I lo hi i s) (h : P e i s = P e j t)
    (hne : ¬ SameParam i j s t) : P e i s ∉ closedBall c r := by
  intro hin
  obtain ⟨q, hq⟩ := (hA.pair.closed_iff e i s).1 (mem_closedBall.1 hin)
  obtain ⟨v, hv, hiv⟩ := hq.exists_sameParam
  have hPv : P e i s = P e (I q) v := (P e).apply_eq_of_sameParam hiv
  rcases eq_or_lt_of_le hv.1 with rfl | hlo
  · exact hne (hiv.trans (hA.pair.lo_simple q e j t (h.symm.trans hPv)).symm)
  rcases eq_or_lt_of_le hv.2 with rfl | hhi
  · exact hne (hiv.trans (hA.pair.hi_simple q e j t (h.symm.trans hPv)).symm)
  obtain ⟨q', hq'⟩ := (hA.pair.open_iff e (I q) v).1
    ((hA.pair.open_iff e (I q) v).2 ⟨q, Diagram.PlaneDiagram.inArc_of_mem ⟨hlo, hhi⟩⟩)
  refine hs ((hA.pair.open_iff e i s).1 ?_)
  show dist (P e i s) c < r
  rw [hPv]
  exact (hA.pair.open_iff e (I q) v).2 ⟨q', hq'⟩

/-- **The move of the twins.** -/
theorem isPairMove_of_shadow (h : IsPairMove L L' c r)
    (hsh : ∀ i θ, planeProj (K i θ) = planeProj (L i θ))
    (hsh' : ∀ i θ, planeProj (K' i θ) = planeProj (L' i θ))
    (hrest : ∀ i θ, (vertProj (K' i θ) ∉ closedBall c r ∨ vertProj (K i θ) ∉ closedBall c r) →
      K' i θ = K i θ)
    (hnone : ∀ i θ, IsDouble L (L i θ) → vertProj (L i θ) ∉ closedBall c r)
    (hrev : ∀ i s j t, planeProj (L' i s) = planeProj (L' j t) → ¬ SameParam i j s t →
      vertProj (L' i s) ∈ closedBall c r → L' i s 2 < L' j t 2 → K' j t 2 < K' i s 2) :
    IsPairMove K K' c r := by
  obtain ⟨P, I, lo, hi, hP₀, hP₁, hA⟩ := h
  obtain ⟨D, hD⟩ := exists_isProjectionOf_of_shadow hP₀ hsh
  obtain ⟨D', hD'⟩ := exists_isProjectionOf_of_shadow hP₁ hsh'
  have hcD : ∀ i θ, D i θ = P 0 i θ := fun i θ => by
    rw [hD.1, hP₀.1, (vertProj_eq_iff _ _).2 (hsh i θ)]
  have hcD' : ∀ i θ, D' i θ = P 1 i θ := fun i θ => by
    rw [hD'.1, hP₁.1, (vertProj_eq_iff _ _).2 (hsh' i θ)]
  set E : Fin 2 → PlaneDiagram n := ![D, D']
  have hcurve : (fun e => ⇑(E e)) = fun e => ⇑(P e) := by
    funext e i θ
    fin_cases e
    exacts [hcD i θ, hcD' i θ]
  have hplane : ∀ {i j s t}, P 1 i s = P 1 j t → planeProj (L' i s) = planeProj (L' j t) :=
    fun e => (vertProj_eq_iff _ _).1 (by rwa [hP₁.1, hP₁.1] at e)
  -- in the disc the twins choose the other branch
  have hover : ∀ i s j t, P 1 i s = P 1 j t → ¬ SameParam i j s t →
      P 1 i s ∈ closedBall c r → (D'.IsOver i s ↔ ¬ (P 1).IsOver i s) := by
    intro i s j t e hne hin
    rw [hD'.2 i j s t (by rw [hcD', hcD', e]) hne, hP₁.2 i j s t e hne, not_lt]
    have hp := hplane e
    have hin' : vertProj (L' i s) ∈ closedBall c r := hP₁.1 i s ▸ hin
    constructor
    · intro hlt
      by_contra hle
      exact lt_asymm hlt (hrev j t i s hp.symm (fun h => hne h.symm)
        ((vertProj_eq_iff _ _).2 hp ▸ hin') (not_le.1 hle))
    · intro hle
      exact hrev i s j t hp hne hin'
        (lt_of_le_of_ne hle (height_ne L' hp hne))
  have hempty : MoveStep.arcCrossings (P 0) I lo hi = ∅ := eq_empty_of_forall_notMem fun y hy => by
    obtain ⟨hy₁, -, he, hne, -⟩ := hy
    refine hnone _ _ (isDouble_of_planeProj_eq L
      ((vertProj_eq_iff _ _).1 (by rw [← hP₀.1, ← hP₀.1]; exact he)) hne) ?_
    rw [← hP₀.1]
    exact mem_closedBall.2 ((hA.pair.closed_iff 0 _ _).2
      ⟨_, Diagram.PlaneDiagram.onArc_of_mem hy₁⟩)
  have hempty' : MoveStep.arcCrossings D I lo hi = ∅ := eq_empty_of_forall_notMem fun y hy => by
    obtain ⟨hy₁, -, he, hne, -⟩ := hy
    refine hnone _ _ (isDouble_of_planeProj_eq L
      ((vertProj_eq_iff _ _).1 (by rw [← hP₀.1, ← hP₀.1, ← hcD, ← hcD]; exact he)) hne) ?_
    rw [← hP₀.1]
    exact mem_closedBall.2 ((hA.pair.closed_iff 0 _ _).2
      ⟨_, Diagram.PlaneDiagram.onArc_of_mem hy₁⟩)
  have hswap : ∀ y : (Fin 2 × ℝ) × Fin 2 × ℝ,
      y ∈ MoveStep.arcCrossings D' I lo hi ↔ y.swap ∈ MoveStep.arcCrossings (P 1) I lo hi := by
    rintro ⟨⟨a, s⟩, b, t⟩
    constructor
    · rintro ⟨h₁, h₂, he, hne, ho⟩
      rw [hcD', hcD'] at he
      have hin : P 1 (I a) s ∈ closedBall c r :=
        mem_closedBall.2 ((hA.pair.closed_iff 1 _ _).2
          ⟨_, Diagram.PlaneDiagram.onArc_of_mem h₁⟩)
      exact ⟨h₂, h₁, he.symm, fun h => hne h.symm,
        not_not.1 fun hn => (hover _ _ _ _ he hne hin).1 ho (((P 1).isOver_xor he hne).2 hn)⟩
    · rintro ⟨h₂, h₁, he, hne, ho⟩
      have hne' : ¬ SameParam (I a) (I b) s t := fun h => hne h.symm
      have hin : P 1 (I a) s ∈ closedBall c r :=
        mem_closedBall.2 ((hA.pair.closed_iff 1 _ _).2
          ⟨_, Diagram.PlaneDiagram.onArc_of_mem h₁⟩)
      refine ⟨h₁, h₂, by rw [hcD', hcD']; exact he.symm, hne', ?_⟩
      exact (hover (I a) s (I b) t he.symm hne' hin).2 (((P 1).isOver_xor he hne).1 ho)
  have himage : MoveStep.arcCrossings D' I lo hi =
      Prod.swap '' MoveStep.arcCrossings (P 1) I lo hi := by
    rw [image_swap_eq_preimage_swap]
    exact Set.ext hswap
  refine ⟨E, I, lo, hi, hD, hD', ⟨hcurve ▸ hA.pair, ?_, ?_, ?_, ?_, ?_,
    fun h => absurd h (by norm_num)⟩⟩
  · intro i s hs
    show D'.IsOver i s ↔ D.IsOver i s
    have hPs : P 0 i s = P 1 i s := hA.pair.agree i s hs
    constructor
    · intro ho
      obtain ⟨j, t, e, hne⟩ := D'.isOver_crossing ho
      rw [hcD', hcD'] at e
      have hout := notMem_closedBall_of_notInArcs hA hs e hne
      have hi' : K' i s = K i s := hrest i s (.inl (by rwa [← hD'.1, hcD']))
      have hj' : K' j t = K j t := hrest j t (.inl (by rwa [← hD'.1, hcD', ← e]))
      have e' : D i s = D j t := by rw [hD.1, hD.1, ← hi', ← hj', ← hD'.1, ← hD'.1, hcD', hcD', e]
      rw [hD.2 i j s t e' hne, ← hi', ← hj']
      exact (hD'.2 i j s t (by rw [hcD', hcD', e]) hne).1 ho
    · intro ho
      obtain ⟨j, t, e, hne⟩ := D.isOver_crossing ho
      rw [hcD, hcD] at e
      have hout := notMem_closedBall_of_notInArcs hA hs e hne
      have hi' : K' i s = K i s := hrest i s (.inr (by rwa [← hD.1, hcD]))
      have hj' : K' j t = K j t := hrest j t (.inr (by rwa [← hD.1, hcD, ← e]))
      have e' : D' i s = D' j t := by rw [hD'.1, hD'.1, hi', hj', ← hD.1, ← hD.1, hcD, hcD, e]
      rw [hD'.2 i j s t e' hne, hi', hj']
      exact (hD.2 i j s t (by rw [hcD, hcD, e]) hne).1 ho
  · intro e
    fin_cases e
    · exact (hempty'.symm ▸ finite_empty : (MoveStep.arcCrossings D I lo hi).Finite)
    · exact (himage.symm ▸ (hA.finite 1).image _ : (MoveStep.arcCrossings D' I lo hi).Finite)
  · show IsMoveKind 2 (MoveStep.arcCrossings D I lo hi).ncard
      (MoveStep.arcCrossings D' I lo hi).ncard
    rw [hempty', ← hempty, himage, ncard_image_of_injective _ Prod.swap_injective]
    exact hA.kind
  · intro h2 e y hy
    fin_cases e
    · exact ((Set.ext_iff.1 hempty' y).1 hy).elim
    · exact (hA.apart h2 1 _ ((hswap y).1 hy)).symm
  · intro h2 e y hy y' hy'
    fin_cases e
    · exact ((Set.ext_iff.1 hempty' y).1 hy).elim
    · -- both crossings have one lower arc in the first pair, and the arcs are two
      have hb := hA.second h2 1 _ ((hswap y).1 hy) _ ((hswap y').1 hy')
      have ha := hA.apart le_rfl 1 _ ((hswap y).1 hy)
      have ha' := hA.apart le_rfl 1 _ ((hswap y').1 hy')
      simp only [Prod.fst_swap, Prod.snd_swap] at hb ha ha'
      omega

end KhovanovStudies.LasagnaBraid

end
