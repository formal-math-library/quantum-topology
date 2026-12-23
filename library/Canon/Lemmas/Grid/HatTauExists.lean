/-
The grid invariant τ of a diagram of a knot exists.
-/
import Canon.Grid.HatTau
import Canon.Grid.Link
import Canon.Lemmas.Grid.ComplexFiltered
import Canon.Lemmas.Grid.Concordance.Endpoints
import Canon.Lemmas.Grid.Concordance.TopClass
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.HatTau

/-!
# Existence of the invariant `τ` of a grid diagram

Every class of `Ĉ(G)` has coefficient one at the top state, so the levels with a class are bounded
below by the Alexander function of that state; some level has a class.  This needs neither
Cromwell's theorem nor the existence of presentations, so it is kept apart from
`Canon.Lemmas.Grid.TauFunction`, where `τ` becomes a function on knots.

## Main results

* `Grid.Diagram.exists_isHatTau`: a diagram of a knot has an invariant `τ`.
* `Grid.Diagram.Presents.comp_eq`, `Grid.Diagram.Presents.exists_add_two`: a presentation of a
  knot has one component and at least two columns.
-/

open scoped Manifold
open Finset MvPolynomial

namespace Grid

namespace Diagram

variable {n m : ℕ}

/-- The least level is read by the classes of `Ĉ(G)`. -/
theorem isHatTau_iff_hasHatCycle [NeZero n] (G : Diagram n) (t : ℤ) :
    G.IsHatTau t ↔ G.HasHatCycle 0 t ∧ ¬ G.HasHatCycle 0 (t - 1) := by
  refine ⟨fun ⟨_, h⟩ => (G.isLeast_inducedFiltration_mapQ_iff (fun _ => Iff.rfl) _ t).1 h,
    fun h => ⟨Nat.pos_of_neZero n,
      (G.isLeast_inducedFiltration_mapQ_iff (fun _ => Iff.rfl) _ t).2 h⟩⟩

/-- No level below the Alexander function of the top state has a class. -/
theorem totalAlexander_topState_le_of_hasHatCycle (G : Diagram (m + 2))
    (hG : ∀ i j, G.comp i = G.comp j) {i : Fin (m + 2)} {k : ℤ} (h : G.HasHatCycle i k) :
    G.totalAlexander G.topState ≤ k := by
  obtain ⟨c, hc, ⟨f, hf⟩, hne⟩ := h
  have h1 := G.topCoeff_eq_one_of_hatClass i hf hne
  have h2 := G.mem_totalLevel_iff.1 ((G.mem_alexanderFiltration_iff_mem_totalLevel hG).1 hc)
    G.topState 0 (mem_support_iff.2 (by
      rw [← constantCoeff_eq, ← topCoeff_apply, h1]
      exact one_ne_zero))
  simpa using h2

/-- **A diagram of a knot has an invariant `τ`.** -/
theorem exists_isHatTau (G : Diagram (m + 2)) (hG : ∀ i j, G.comp i = G.comp j) :
    ∃ t : ℤ, G.IsHatTau t := by
  obtain ⟨z, -, hz, hz1⟩ := G.exists_cycle_topCoeff_eq_one
  obtain ⟨s, hs⟩ := G.exists_alexanderFiltration_eq_top (ZMod 2)
  obtain ⟨B, hB⟩ := (Set.finite_range s).bddAbove
  have hex : G.HasHatCycle 0 ⌈B⌉ := by
    refine ⟨z, ?_, ⟨0, hz.trans (smul_zero _).symm⟩, fun e g h => ?_⟩
    · rw [hs _ fun c => (hB ⟨c, rfl⟩).trans (Int.le_ceil B)]
      trivial
    · have := congrArg G.topCoeff h
      rw [map_sub, hz1, topCoeff_differential, topCoeff_X_smul, sub_zero] at this
      exact one_ne_zero this
  obtain ⟨t, ht, hmin⟩ := Int.exists_least_of_bdd (P := fun k => G.HasHatCycle 0 k)
    ⟨G.totalAlexander G.topState, fun k hk => G.totalAlexander_topState_le_of_hasHatCycle hG hk⟩
    ⟨_, hex⟩
  exact ⟨t, (G.isHatTau_iff_hasHatCycle t).2
    ⟨ht, fun h => by have := hmin _ h; omega⟩⟩

/-- A presentation of a knot has all columns on one component. -/
theorem Presents.comp_eq {G : Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : G.Presents K) (i j : Fin n) : G.comp i = G.comp j :=
  Fintype.card_le_one_iff.1 h.card_eq.le _ _

/-- A presentation of a knot has at least two columns. -/
theorem Presents.exists_add_two {G : Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : G.Presents K) : ∃ m, n = m + 2 := by
  obtain ⟨c⟩ : Nonempty G.Component :=
    Fintype.card_pos_iff.1 (h.card_eq.symm ▸ Nat.one_pos)
  obtain ⟨i, -⟩ := G.comp_surjective c
  match n, G, i with
  | 1, G, i => exact absurd (Subsingleton.elim (G.O i) (G.X i)) (G.O_ne_X i)
  | m + 2, _, _ => exact ⟨m, rfl⟩

end Diagram

end Grid
