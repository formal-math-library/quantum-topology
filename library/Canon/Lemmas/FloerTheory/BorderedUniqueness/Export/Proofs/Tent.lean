/-
A disc with an arc in its rim as the region under a parabola.
-/
import Canon.Lemmas.BordismPresentation.Model.Fill.Square
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tents

The region between the unit interval and the parabola over it is a closed disc whose bottom is an
arc of the rim, so any disc with an arc in its rim is this region, bottom to arc.

## Main definitions

* `FloerTheory.BorderedUniqueness.tent`: the region.

## Main results

* `FloerTheory.BorderedUniqueness.exists_tentChart`: the disc as the region.
-/

open Set Metric Function
open scoped unitInterval

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The region between the unit interval and the parabola `u (1 - u)`. -/
def tent : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ q.1 * (1 - q.1)}

/-- The points of the tent lie over the unit interval. -/
theorem fst_mem_of_mem_tent {q : ℝ × ℝ} (hq : q ∈ tent) : q.1 ∈ Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [hq.1, hq.2, mul_self_nonneg q.1],
    by nlinarith [hq.1, hq.2, mul_self_nonneg (1 - q.1)]⟩

theorem isCompact_tent : IsCompact tent := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd (by fun_prop))) fun q hq => ?_
  obtain ⟨h0, h1⟩ := fst_mem_of_mem_tent hq
  exact ⟨⟨h0, h1⟩, hq.1, hq.2.trans (by nlinarith)⟩

theorem convex_tent : Convex ℝ tent := by
  intro p hp q hq a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  simp only [tent, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  refine ⟨by nlinarith [hp.1, hq.1], ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hp.2 ha, mul_le_mul_of_nonneg_left hq.2 hb,
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.1 - q.1))]

/-- Off the bottom and the parabola the tent is open. -/
theorem mem_frontier_tent_iff {q : ℝ × ℝ} (hq : q ∈ tent) :
    q ∈ frontier tent ↔ q.2 = 0 ∨ q.2 = q.1 * (1 - q.1) := by
  rw [isCompact_tent.isClosed.frontier_eq, mem_sdiff, and_iff_right hq]
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    refine h (interior_maximal (s := tent) (t := {r : ℝ × ℝ | 0 < r.2 ∧ r.2 < r.1 * (1 - r.1)})
      (fun r hr => ⟨hr.1.le, hr.2.le⟩)
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd (by fun_prop)))
      ⟨lt_of_le_of_ne' hq.1 hne.1, lt_of_le_of_ne hq.2 hne.2⟩)
  · intro h hi
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hi)
    have hm : ∀ r : ℝ, |r| < ε → (q.1, q.2 + r) ∈ tent := fun r hr => hball (by
      rw [mem_ball, dist_prod_same_left, Real.dist_eq, add_sub_cancel_left]
      exact hr)
    rcases h with h | h
    · have := (hm (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)).1
      simp only at this
      linarith
    · have := (hm (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)).2
      simp only at this
      linarith

/-- **A disc with an arc in its rim is a tent with that arc as bottom.** -/
theorem exists_tentChart {α : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : ContinuousOn α (Icc 0 1))
    (hi : InjOn α (Icc 0 1)) (hs : MapsTo α (Icc 0 1) (sphere 0 1)) :
    ∃ ω : tent ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∀ p : tent, (p : ℝ × ℝ).2 = 0 → (ω p : EuclideanSpace ℝ (Fin 2)) = α (p : ℝ × ℝ).1) ∧
      ∀ p : tent, ((p : ℝ × ℝ).2 = 0 ∨ (p : ℝ × ℝ).2 = (p : ℝ × ℝ).1 * (1 - (p : ℝ × ℝ).1)) ↔
        ‖(ω p : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  let L := Complex.orthonormalBasisOneI.repr
  let κ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    L.toHomeomorph.subtype fun z => by simp
  have hκ : ∀ z, ‖(κ z : EuclideanSpace ℝ (Fin 2))‖ = ‖(z : ℂ)‖ := fun z => L.norm_map z
  have hne : (interior tent).Nonempty :=
    ⟨((1 / 2 : ℝ), (1 / 8 : ℝ)), interior_maximal (s := tent)
      (t := {r : ℝ × ℝ | 0 < r.2 ∧ r.2 < r.1 * (1 - r.1)}) (fun r hr => ⟨hr.1.le, hr.2.le⟩)
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd (by fun_prop)))
      ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq
    (show Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ by simp) convex_tent isCompact_tent hne
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall _ _)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  have he' : ∀ p : tent, ((p : ℝ × ℝ).2 = 0 ∨
      (p : ℝ × ℝ).2 = (p : ℝ × ℝ).1 * (1 - (p : ℝ × ℝ).1)) ↔ ‖(e p : ℂ)‖ = 1 := fun p => by
    rw [← mem_frontier_tent_iff p.2, he p, frontier_closedBall _ one_ne_zero,
      mem_sphere_zero_iff_norm]
  let a : C(I, tent) := ⟨fun t => ⟨((t : ℝ), 0),
    ⟨le_rfl, mul_nonneg t.2.1 (by linarith [t.2.2])⟩⟩, by fun_prop⟩
  obtain ⟨h₁, ha₁, hn₁⟩ := BordismPresentation.Model.Fill.exists_homeomorph_of_arc e a
    (fun s t hst => Subtype.ext (congrArg (fun q : tent => (q : ℝ × ℝ).1) hst :))
    fun t => (he' (a t)).1 (.inl rfl)
  let b : C(I, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun t => ⟨α t, sphere_subset_closedBall (hs t.2)⟩, hc.domRestrict.subtype_mk _⟩
  obtain ⟨h₂, ha₂, hn₂⟩ := BordismPresentation.Model.Fill.exists_homeomorph_of_arc κ.symm b
    (fun s t hst => Subtype.ext (hi s.2 t.2 (congrArg Subtype.val hst :))) fun t => by
      rw [← hκ, κ.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.1 (hs t.2)
  refine ⟨h₁.trans h₂.symm, fun p hp => ?_, fun p => ?_⟩
  · have hpa : p = a ⟨(p : ℝ × ℝ).1, fst_mem_of_mem_tent p.2⟩ := Subtype.ext (Prod.ext rfl hp)
    conv_lhs => rw [hpa]
    rw [Homeomorph.trans_apply, ha₁, ← ha₂, h₂.symm_apply_apply]
    rfl
  · rw [he', ← hn₁, Homeomorph.trans_apply]
    have := hn₂ (h₂.symm (h₁ p))
    rw [h₂.apply_symm_apply] at this
    rw [this, ← hκ (κ.symm (h₂.symm (h₁ p))), κ.apply_symm_apply]

end FloerTheory.BorderedUniqueness

end
