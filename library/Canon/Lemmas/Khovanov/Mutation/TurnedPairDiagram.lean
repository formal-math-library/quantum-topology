/-
The projections of a pair of turned links.
-/
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Khovanov.Mutation.TurnedPairSides

/-!
# The diagrams of a turned pair

When the first link of a turned pair is in general position, so is the second.  Crossings of the
two projections correspond; over and under are exchanged inside by a turn about an axis in the
plane.

## Main results

* `Knot.TurnedPair.exists_isProjectionOf`: the second link has a regular projection.
* `Knot.TurnedPair.mem_crossings_iff`, `Knot.TurnedPair.isOver_iff`: crossings and overcrossings
  at corresponding points.
-/

open Set Diagram
open scoped Manifold

noncomputable section

namespace Knot

namespace TurnedPair

variable {n n' : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
  (hM : TurnedPair L L') {D : PlaneDiagram n} {D' : PlaneDiagram n'}

include hM

/-- The two branches through a double point of the first link do not meet on the wall. -/
theorem norm_ne_one_of_mem_crossings (hD : D.IsProjectionOf L) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ D.crossings) : ‖y‖ ≠ 1 := by
  intro hn
  obtain ⟨i, j, s, t, hs, ht, hne⟩ := hy
  rw [hD.1] at hs ht
  refine hne (L.injective (eq_of_radial hM.width_lt hM.mem_wall (mem_iUnion.2 ⟨i, mem_range_self s⟩)
    (mem_iUnion.2 ⟨j, mem_range_self t⟩) (hs.trans ht.symm) ?_))
  rw [hs, hn, sub_self, abs_zero]
  exact hM.width_pos.le

/-- Two points of the second link over one point of the plane come from two points of the first
link over one point of the plane. -/
theorem exists_double_point (hD : D.IsProjectionOf L) {i j : Fin n'} {s t : ℝ}
    (h : vertProj (L' i s) = vertProj (L' j t)) (hne : ¬ SameParam i j s t) :
    ∃ i₀ j₀ s₀ t₀, L i₀ s₀ = hM.move (L' i s) ∧ L j₀ t₀ = hM.move (L' j t) ∧
      D i₀ s₀ = D j₀ t₀ ∧ ¬ SameParam i₀ j₀ s₀ t₀ := by
  obtain ⟨i₀, s₀, h₀⟩ := hM.exists_apply_eq i s
  obtain ⟨j₀, t₀, h₁⟩ := hM.exists_apply_eq j t
  refine ⟨i₀, j₀, s₀, t₀, h₀, h₁, ?_, fun hsp => hne ?_⟩
  · rw [hD.1, hD.1, h₀, h₁]
    exact hM.vertProj_move_eq h
  · have h2 := congrArg hM.move
      ((h₀.symm.trans (PlaneDiagram.link_apply_eq_of_sameParam L hsp)).trans h₁)
    rw [move_move, move_move] at h2
    exact L'.injective h2

/-- **The second link is in general position.** -/
theorem exists_isProjectionOf (hD : D.IsProjectionOf L) :
    ∃ D' : PlaneDiagram n', D'.IsProjectionOf L' := by
  refine ⟨_, PlaneDiagram.isProjectionOf_ofLink L' ?_ ?_ ?_⟩
  · intro i' s'
    obtain ⟨i, s, h⟩ := hM.exists_apply_eq i' s'
    by_cases hn : ‖vertProj (L i s)‖ = 1
    · rw [h, hM.norm_vertProj_move] at hn
      obtain ⟨k, hk⟩ := exists_eq_wallPoint_of_norm_eq_one hM.width_pos.le hM.mem_wall' hn
      obtain ⟨c, hc, hd, -⟩ := exists_radial_crossing hM.width_pos hM.mem_wall' hk
      rw [hd, vertProj_smul]
      refine smul_ne_zero hc (norm_ne_zero_iff.1 ?_)
      rw [norm_vertProj_wallPoint]
      exact one_ne_zero
    · obtain ⟨c, hc, hd⟩ := hM.exists_deriv_eq h hn rfl
      rw [hd, vertProj_smul, smul_ne_zero_iff, ← norm_ne_zero_iff (a := vertProj _),
        hM.norm_vertProj_sideTurn, norm_ne_zero_iff, hD.vertProj_deriv]
      exact ⟨by split_ifs <;> simp [hc.ne'], D.deriv_ne_zero i s⟩
  · intro i j s t h hne
    obtain ⟨i₀, j₀, s₀, t₀, h₀, h₁, hp, hne₀⟩ := hM.exists_double_point hD h hne
    have hn := hM.norm_ne_one_of_mem_crossings hD (D.mem_crossings hp hne₀)
    rw [hD.1] at hn
    have heq : vertProj (L j₀ t₀) = vertProj (L i₀ s₀) := by rw [← hD.1, ← hD.1, hp]
    obtain ⟨c, hc, hd⟩ := hM.exists_deriv_eq h₀ hn rfl
    obtain ⟨c', hc', hd'⟩ := hM.exists_deriv_eq h₁ (heq ▸ hn) rfl
    rw [heq] at hd'
    refine linearIndependent_of_planeDet_ne_zero ?_
    have hlin : ∀ (x y : ℝ) (u v : EuclideanSpace ℝ (Fin 2)),
        planeDet (x • u) (y • v) = x * y * planeDet u v := fun x y u v => by
      simp [planeDet]
      ring
    rw [hd, hd', vertProj_smul, vertProj_smul, hlin, hM.planeDet_sideTurn, hD.vertProj_deriv,
      hD.vertProj_deriv]
    exact mul_ne_zero (mul_ne_zero (by split_ifs <;> simp [hc.ne'])
      (by split_ifs <;> simp [hc'.ne'])) (mul_ne_zero (by split_ifs <;> simp)
      (D.planeDet_deriv_ne_zero hp hne₀))
  · intro i j k s t u h h'
    obtain ⟨i₀, s₀, h₀⟩ := hM.exists_apply_eq i s
    obtain ⟨j₀, t₀, h₁⟩ := hM.exists_apply_eq j t
    obtain ⟨k₀, u₀, h₂⟩ := hM.exists_apply_eq k u
    have key : ∀ {a b : Fin n'} {x y : ℝ} {a₀ b₀ : Fin n} {x₀ y₀ : ℝ},
        L a₀ x₀ = hM.move (L' a x) → L b₀ y₀ = hM.move (L' b y) →
          SameParam a₀ b₀ x₀ y₀ → SameParam a b x y := by
      intro a b x y a₀ b₀ x₀ y₀ ha hb hsp
      have h2 := congrArg hM.move
        ((ha.symm.trans (PlaneDiagram.link_apply_eq_of_sameParam L hsp)).trans hb)
      rw [move_move, move_move] at h2
      exact L'.injective h2
    have e1 : D i₀ s₀ = D j₀ t₀ := by
      rw [hD.1, hD.1, h₀, h₁]
      exact hM.vertProj_move_eq h
    have e2 : D j₀ t₀ = D k₀ u₀ := by
      rw [hD.1, hD.1, h₁, h₂]
      exact hM.vertProj_move_eq h'
    exact (D.no_triple e1 e2).imp (key h₀ h₁) (Or.imp (key h₁ h₂) (key h₀ h₂))

/-- A crossing of the second projection comes from a crossing of the first. -/
theorem mem_crossings_of_mem_crossings (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L')
    {i : Fin n} {s : ℝ} {i' : Fin n'} {s' : ℝ} (h : L i s = hM.move (L' i' s'))
    (h' : D' i' s' ∈ D'.crossings) : D i s ∈ D.crossings := by
  obtain ⟨a, b, x, y, hx, hy, hne⟩ := h'
  rw [hD'.1, hD'.1] at hx hy
  obtain ⟨a₀, b₀, x₀, y₀, h₀, -, hp, hne₀⟩ := hM.exists_double_point hD (hx.trans hy.symm) hne
  have : D i s = D a₀ x₀ := by
    rw [hD.1, hD.1, h, h₀]
    exact hM.vertProj_move_eq hx.symm
  rw [this]
  exact D.mem_crossings hp hne₀

/-- **Crossings at corresponding points.** -/
theorem mem_crossings_iff (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L') {i : Fin n}
    {s : ℝ} {i' : Fin n'} {s' : ℝ} (h : L i s = hM.move (L' i' s')) :
    D' i' s' ∈ D'.crossings ↔ D i s ∈ D.crossings := by
  refine ⟨hM.mem_crossings_of_mem_crossings hD hD' h,
    hM.symm.mem_crossings_of_mem_crossings hD' hD ?_⟩
  rw [symm_move, h, move_move]

/-- **Overcrossings at corresponding crossings**: exchanged inside by a turn that reverses the
plane, kept otherwise. -/
theorem isOver_iff (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L') {i : Fin n}
    {s : ℝ} {i' : Fin n'} {s' : ℝ} (h : L i s = hM.move (L' i' s'))
    (hc : D' i' s' ∈ D'.crossings) :
    D'.IsOver i' s' ↔
      if decide (‖vertProj (L i s)‖ < 1) && hM.reverses then ¬ D.IsOver i s else D.IsOver i s := by
  obtain ⟨a, b, x, y, hx, hy, hne⟩ := hc
  obtain ⟨j', t', hp', hne'⟩ : ∃ j' t', D' i' s' = D' j' t' ∧ ¬ SameParam i' j' s' t' := by
    by_cases hsa : SameParam i' a s' x
    · exact ⟨b, y, hy.symm, fun hsb => hne (hsa.symm.trans hsb)⟩
    · exact ⟨a, x, hx.symm, hsa⟩
  rw [hD'.1, hD'.1] at hp'
  obtain ⟨i₀, j₀, s₀, t₀, h₀, h₁, hp, hne₀⟩ := hM.exists_double_point hD hp' hne'
  have hsp : SameParam i i₀ s s₀ := L.injective (h.trans h₀.symm)
  rw [D.over_iff_of_sameParam hsp, PlaneDiagram.link_apply_eq_of_sameParam L hsp,
    hD'.2 i' j' s' t' (by rw [hD'.1, hD'.1, hp']) hne', hD.2 i₀ j₀ s₀ t₀ hp hne₀]
  have heq : vertProj (L j₀ t₀) = vertProj (L i₀ s₀) := by rw [← hD.1, ← hD.1, hp]
  have e₀ : L' i' s' = hM.move (L i₀ s₀) := by rw [h₀, move_move]
  have e₁ : L' j' t' = hM.move (L j₀ t₀) := by rw [h₁, move_move]
  rw [e₀, e₁, move, move, heq, hM.sideTurn_apply_two, hM.sideTurn_apply_two]
  have hzne : L i₀ s₀ 2 ≠ L j₀ t₀ 2 := fun hz =>
    hne₀ (L.injective (eq_of_vertProj_eq_of_apply_two_eq heq.symm hz))
  by_cases hr : (decide (‖vertProj (L i₀ s₀)‖ < 1) && hM.reverses) = true
  · simp only [hr, if_true, neg_lt_neg_iff, not_lt]
    exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle hzne⟩
  · simp only [hr, Bool.false_eq_true, if_false]

end TurnedPair

end Knot
