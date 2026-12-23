/-
Cobordisms whose levels are the links of a smooth family.
-/
import Canon.ClarkMorrisonWalker.Presentation
import Canon.Lemmas.Knot.Reparametrization
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Reparam
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Families of links and tracks

A cobordism of links whose level at every time is the link of a smooth family is the track of an
isotopy: the family may run through its links with other numbers, parameters and directions, which
are chosen anew at the time zero, and it is read on a clock that rests near the ends.

## Main results

* `Knot.LinkCobordism.isTrack_of_levels`.
-/

noncomputable section

open FurtherTheorems.TangleCobordism Set
open scoped Manifold ContDiff

namespace Knot

/-- A clock is still on the first and the last third of two margins, runs from `0` to `1`, and
moves a moment only within its margin. -/
theorem exists_margin_clock {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ t ≤ δ / 3, τ t = 0) ∧ (∀ t, 1 - δ / 3 ≤ t → τ t = 1) ∧
      (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧
      ∀ t, τ t = t ∨ t < δ ∧ τ t < δ ∨ 1 - δ < t ∧ 1 - δ < τ t := by
  -- the left switch; the clock is the identity seen through it from both sides
  let s : ℝ → ℝ := fun t => Real.smoothTransition ((t - δ / 3) / (δ / 3))
  have hs : ContDiff ℝ ∞ s :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have s0 : ∀ t ≤ δ / 3, s t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have s1 : ∀ t, 2 * δ / 3 ≤ t → s t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have sI : ∀ t, 0 ≤ s t ∧ s t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  -- on the lower half only the left switch acts, on the upper half only the right one
  have low : ∀ t ≤ 1 / 2, t * s t + (1 - t) * (1 - s (1 - t)) = t * s t := fun t ht => by
    rw [s1 (1 - t) (by linarith)]; ring
  have high : ∀ t, 1 / 2 ≤ t →
      t * s t + (1 - t) * (1 - s (1 - t)) = 1 - (1 - t) * s (1 - t) := fun t ht => by
    rw [s1 t (by linarith)]; ring
  have bound : ∀ t ≤ 1 / 2, t * s t ∈ Icc (0 : ℝ) (1 / 2) ∧
      (t * s t = t ∨ t < δ ∧ t * s t < δ) := fun t ht => by
    rcases le_or_gt t (δ / 3) with h | h
    · rw [s0 t h, mul_zero]
      exact ⟨⟨le_rfl, by norm_num⟩, .inr ⟨by linarith, hδ⟩⟩
    · refine ⟨⟨mul_nonneg (by linarith) (sI t).1, by nlinarith [sI t]⟩, ?_⟩
      rcases le_or_gt (2 * δ / 3) t with h' | h'
      · exact .inl (by rw [s1 t h', mul_one])
      · exact .inr ⟨by linarith, by nlinarith [sI t]⟩
  refine ⟨fun t => t * s t + (1 - t) * (1 - s (1 - t)),
    (contDiff_id.mul hs).add ((contDiff_const.sub contDiff_id).mul
      (contDiff_const.sub (hs.comp (contDiff_const.sub contDiff_id)))), fun t ht => ?_,
    fun t ht => ?_, fun t => ?_, fun t => ?_⟩ <;> beta_reduce
  · rw [low t (by linarith), s0 t ht, mul_zero]
  · rw [high t (by linarith), s0 (1 - t) (by linarith), mul_zero, sub_zero]
  · rcases le_total t (1 / 2) with h | h
    · rw [low t h]
      exact ⟨(bound t h).1.1, (bound t h).1.2.trans (by norm_num)⟩
    · rw [high t h]
      obtain ⟨⟨h₀, h₁⟩, -⟩ := bound (1 - t) (by linarith)
      constructor <;> linarith
  · rcases le_total t (1 / 2) with h | h
    · rw [low t h]
      exact (bound t h).2.imp_right Or.inl
    · rw [high t h]
      rcases (bound (1 - t) (by linarith)).2 with e | ⟨h₀, h₁⟩
      · exact .inl (by linarith)
      · exact .inr (.inr ⟨by linarith, by linarith⟩)

variable {n m p : ℕ} {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- Links with the same points run alike once the directions of one are chosen. -/
theorem exists_runsLike_reorient
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : K.carrier = L.carrier) : ∃ r e φ, RunsLike K (L.reorient r) e φ := by
  obtain rfl : n = m := by
    rw [← K.card_connectedComponents_carrier, h, L.card_connectedComponents_carrier]
  obtain ⟨σ, hσ⟩ := L.exists_perm_range_subset_of_carrier_eq K h.symm
  have key : ∀ i, ∃ u c : ℝ, K i 0 = L (σ i) u ∧ c ≠ 0 ∧
      deriv (K i) 0 = c • deriv (L (σ i)) u := fun i =>
    Link.exists_ne_zero_smul_deriv_of_range_subset (L.contDiff (σ i)) (L.periodic _)
      (L.deriv_ne_zero _) (fun _ _ h => (L.injective h).2) (K.contDiff i) (hσ i)
      (K.deriv_ne_zero i 0)
  choose u c hu hc hcd using key
  refine ⟨fun j => decide (c (σ.symm j) < 0), exists_runsLike
    (h.trans (Link.carrier_reorient _ _).symm) fun i => ?_⟩
  by_cases hi : c i < 0
  · refine ⟨0, σ i, -u i, ?_, -c i, neg_pos.2 hi, ?_⟩
    · simp [Link.flip, hi, hu]
    · have : ((L.reorient fun j => decide (c (σ.symm j) < 0)) (σ i) : ℝ → _) =
          fun t => L (σ i) (-t) := funext fun t => by simp [Link.flip, hi]
      rw [this, deriv_comp_neg, neg_neg, neg_smul_neg, hcd]
  · refine ⟨0, σ i, u i, ?_, c i, lt_of_le_of_ne (not_lt.1 hi) (hc i).symm, ?_⟩
    · simp [Link.flip, hi, hu]
    · have : ((L.reorient fun j => decide (c (σ.symm j) < 0)) (σ i) : ℝ → _) = L (σ i) :=
        funext fun t => by simp [Link.flip, hi]
      rw [this, hcd]

/-- **A cobordism whose levels are the links of a smooth family is a track.** -/
theorem LinkCobordism.isTrack_of_levels {E : LinkCobordism K K'}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) p}
    (hs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ q.1 i q.2)
    (hlev : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ E.carrier ↔ x ∈ (Φ t).carrier) : E.IsTrack := by
  obtain ⟨ε₀, hε₀, hbot⟩ := E.bottom'
  obtain ⟨ε₁, hε₁, htop⟩ := E.top'
  obtain ⟨r, e, φ, h⟩ := exists_runsLike_reorient (K := K) (L := Φ 0) (Set.ext fun x =>
    ((hbot 0 hε₀).1 x).symm.trans (hlev 0 ⟨le_rfl, zero_le_one⟩ x))
  have hφ := h.isCircleReparam
  let Ψ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n := fun t =>
    linkAlong ((Φ t).reorient r) e hφ
  have hΨ : ∀ t, (Ψ t).carrier = (Φ t).carrier := fun t =>
    (runsLike_linkAlong hφ).carrier_eq.trans (Link.carrier_reorient _ _)
  have hΨ0 : Ψ 0 = K := Link.ext fun i s => (h.apply_eq i s).symm
  have hΨs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Ψ q.1 i q.2 := fun i => by
    have hf : ContDiff ℝ ∞ (Link.flip (r (e i))) := by
      cases r (e i)
      exacts [contDiff_id, contDiff_neg]
    exact (hs (e i)).comp (contDiff_fst.prodMk (hf.comp ((hφ i).1.comp contDiff_snd)))
  have hε : 0 < min (min ε₀ ε₁) (1 / 2) := by positivity
  obtain ⟨τ, hτ, hτ0, hτ1, hτI, hτc⟩ :=
    exists_margin_clock hε (min_le_right _ _)
  have hle := And.intro (min_le_left (min ε₀ ε₁) (1 / 2))
    (And.intro (min_le_left ε₀ ε₁) (min_le_right ε₀ ε₁))
  have hcar : ∀ t x, (x, t) ∈ E.carrier ↔ x ∈ (Ψ (τ t)).carrier := fun t x => by
    rw [hΨ, ← hlev _ (hτI t) x]
    rcases hτc t with e | ⟨u, u'⟩ | ⟨u, u'⟩
    · rw [e]
    · rw [(hbot t (by linarith)).1, (hbot (τ t) (by linarith)).1]
    · rw [(htop t (by linarith)).1, (htop (τ t) (by linarith)).1]
  refine ⟨Ψ 1, ⟨fun t => Ψ (τ t), fun i => Link.contMDiff_prod_iff_contDiff.2
    ((hΨs i).comp ((hτ.comp contDiff_fst).prodMk contDiff_snd)),
    ⟨_, div_pos hε three_pos, fun t ht => by rw [hτ0 t ht.le, hΨ0]⟩,
    ⟨_, div_pos hε three_pos, fun t ht => by rw [hτ1 t ht.le, hτ1 1 (by linarith)]⟩, ?_⟩,
    ⟨Equiv.refl _, fun _ _ => rfl⟩, hcar⟩
  rw [hτ1 1 (by linarith)]
  exact .refl _


end Knot

end
