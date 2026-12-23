/-
The invariant of a movie of surfaces at a level, for a partition into named clusters.
-/
import Canon.Lemmas.Grid.Torsion.LevelMovieState

/-!
# The state of a movie at a level with named clusters

A level has the state of a movie for clusters named by numbers if it has it for the same
partition with the clusters named by `none` and the elements of some `Fin q`, every name in use.
Each step on levels gives a step on levels with named clusters.

## Main definitions

* `Grid.Diagram.PartitionMovieState`: the state with named clusters.

## Main results

* `Grid.Diagram.PartitionMovieState.birth`, `Grid.Diagram.PartitionMovieState.death`,
  `Grid.Diagram.PartitionMovieState.mergeClusters`,
  `Grid.Diagram.PartitionMovieState.mergeWithin`, `Grid.Diagram.PartitionMovieState.split`: the
  steps.
* `Grid.Diagram.PartitionMovieState.exists_levelMovieState`: one label has one cluster.

This file contains lemmas and auxiliary definitions for them only.
-/

open Function

namespace Grid

namespace Diagram

variable {M₀ : Type*} [AddCommGroup M₀] [Module (ZMod 2) M₀] {v₀ fK : Module.End (ZMod 2) M₀}
  {n n' l d k d' k' : ℕ}

/-- The state of a movie at a level for the partition of the labels by `cl`. -/
def PartitionMovieState (v₀ fK : Module.End (ZMod 2) M₀) (G : Diagram n)
    (lab : Fin n → Fin (l + 1)) (m : Fin (l + 1) → Fin n) (cl : Fin (l + 1) → ℕ) (d k : ℕ) :
    Prop :=
  ∃ (q : ℕ) (c : Fin (l + 1) → Option (Fin q)), Surjective c ∧
    (∀ s t, c s = c t ↔ cl s = cl t) ∧ LevelMovieState v₀ fK G lab m c d k

variable {G : Diagram n} {G' : Diagram n'}

/-- A state of one cluster names a partition into one cluster. -/
theorem LevelMovieState.partitionMovieState {lab : Fin n → Fin 1} {m : Fin 1 → Fin n}
    {c : Fin 1 → Option (Fin 0)} (hs : LevelMovieState v₀ fK G lab m c d k) (cl : Fin 1 → ℕ) :
    PartitionMovieState v₀ fK G lab m cl d k :=
  ⟨0, c, fun x => ⟨0, Subsingleton.elim _ x⟩,
    fun s t => by rw [Subsingleton.elim (α := Fin 1) s t]; simp, hs⟩

/-- One label has one cluster. -/
theorem PartitionMovieState.exists_levelMovieState {lab : Fin n → Fin 1} {m : Fin 1 → Fin n}
    {cl : Fin 1 → ℕ} (hs : PartitionMovieState v₀ fK G lab m cl d k) :
    ∃ c : Fin 1 → Option (Fin 0), LevelMovieState v₀ fK G lab m c d k := by
  obtain ⟨q, c, hc, -, hs⟩ := hs
  obtain rfl : q = 0 := by
    have h := Fintype.card_le_of_surjective c hc
    simpa using h
  exact ⟨c, hs⟩

/-- **A birth** of a cluster with a new name. -/
theorem PartitionMovieState.birth {lab : Fin n → Fin (l + 1)} {m : Fin (l + 1) → Fin n}
    {lab' : Fin n' → Fin (l + 2)} {m' : Fin (l + 2) → Fin n'} {cl : Fin (l + 1) → ℕ}
    (hs : PartitionMovieState v₀ fK G lab m cl d k) (j₀ : Fin (l + 2)) {c₀ : ℕ}
    (hc₀ : ∀ i, cl i ≠ c₀)
    (step : ∀ {q} (c : Fin (l + 1) → Option (Fin q)), Surjective c →
      LevelMovieState v₀ fK G lab m c d k → LevelMovieState v₀ fK G' lab' m'
        (Fin.insertNth j₀ (some (Fin.last q)) fun t => (c t).map Fin.castSucc) d' k') :
    PartitionMovieState v₀ fK G' lab' m' (Fin.insertNth (α := fun _ => ℕ) j₀ c₀ cl) d' k' := by
  obtain ⟨q, c, hc, hcl, hs⟩ := hs
  have hne : ∀ t, (c t).map Fin.castSucc ≠ some (Fin.last q) := fun t h => by
    obtain ⟨i, -, hi⟩ := Option.map_eq_some_iff.1 h
    exact Fin.castSucc_ne_last i hi
  refine ⟨q + 1, _, fun y => ?_, fun s t => ?_, step c hc hs⟩
  · by_cases hy : y = some (Fin.last q)
    · exact ⟨j₀, by simp [hy]⟩
    · obtain ⟨x, rfl⟩ : ∃ x : Option (Fin q), x.map Fin.castSucc = y := by
        rcases y with _ | i
        · exact ⟨none, rfl⟩
        · obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
          · exact ⟨some i, rfl⟩
          · exact absurd rfl hy
      obtain ⟨t, rfl⟩ := hc x
      exact ⟨j₀.succAbove t, by simp⟩
  · rcases Fin.eq_self_or_eq_succAbove j₀ s with hs | ⟨s, hs⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove j₀ t with ht | ⟨t, ht⟩ <;>
      simp [hs, ht, (Option.map_injective (Fin.castSucc_injective q)).eq_iff, hcl, hne,
        fun t => (hne t).symm, hc₀, fun t => (hc₀ t).symm]

/-- **A death** in a cluster with another label. -/
theorem PartitionMovieState.death {lab : Fin n → Fin (l + 1)} {m : Fin (l + 1) → Fin n}
    {lab' : Fin n' → Fin (l + 2)} {m' : Fin (l + 2) → Fin n'} {cl : Fin (l + 2) → ℕ}
    (hs : PartitionMovieState v₀ fK G' lab' m' cl d k) (j₀ : Fin (l + 2)) {i : Fin (l + 1)}
    (hi : cl (j₀.succAbove i) = cl j₀)
    (step : ∀ {q} (c : Fin (l + 2) → Option (Fin q)), c (j₀.succAbove i) = c j₀ →
      LevelMovieState v₀ fK G' lab' m' c d k →
        LevelMovieState v₀ fK G lab m (c ∘ j₀.succAbove) d' k') :
    PartitionMovieState v₀ fK G lab m (cl ∘ j₀.succAbove) d' k' := by
  obtain ⟨q, c, hc, hcl, hs⟩ := hs
  have hi' : c (j₀.succAbove i) = c j₀ := (hcl _ _).2 hi
  refine ⟨q, _, fun y => ?_, fun s t => hcl _ _, step c hi' hs⟩
  obtain ⟨s, rfl⟩ := hc y
  rcases Fin.eq_self_or_eq_succAbove j₀ s with rfl | ⟨s, rfl⟩
  · exact ⟨i, hi'⟩
  · exact ⟨s, rfl⟩

/-- **A merge of two clusters**, oriented so that the cluster that goes is not `none`. -/
theorem PartitionMovieState.mergeClusters {lab : Fin n → Fin (l + 2)} {m : Fin (l + 2) → Fin n}
    {lab' : Fin n' → Fin (l + 1)} {m' : Fin (l + 1) → Fin n'} {cl : Fin (l + 2) → ℕ}
    {cl' : Fin (l + 1) → ℕ} (hs : PartitionMovieState v₀ fK G lab m cl d k)
    {π : Fin (l + 2) → Fin (l + 1)} (hπ : Surjective π) {p r : Fin (l + 2)} (hpr : p ≠ r)
    (hπpr : π p = π r) (hne : cl p ≠ cl r)
    (hcl' : ∀ t, cl' (π t) = if cl t = cl r then cl p else cl t)
    (step : ∀ {q} (c : Fin (l + 2) → Option (Fin (q + 1))) (p' r' : Fin (l + 2)) (x : Fin (q + 1))
      (c' : Fin (l + 1) → Option (Fin q)), p' ≠ r' → π p' = π r' → c r' = some x →
      c p' ≠ some x → (∀ t, c' (π t) = joinCluster x (c p') (c t)) →
      LevelMovieState v₀ fK G lab m c d k → LevelMovieState v₀ fK G' lab' m' c' d' k') :
    PartitionMovieState v₀ fK G' lab' m' cl' d' k' := by
  obtain ⟨q, c, hc, hcl, hs⟩ := hs
  have key : ∀ s t, cl' (π s) = cl' (π t) ↔
      c s = c t ∨ (c s = c r ∧ c t = c p) ∨ (c s = c p ∧ c t = c r) := by
    intro s t
    simp only [hcl, hcl']
    grind
  obtain ⟨p', r', hp', hπ', hr', hne', hkey⟩ : ∃ p' r', p' ≠ r' ∧ π p' = π r' ∧ c r' ≠ none ∧
      c p' ≠ c r' ∧ ∀ s t, cl' (π s) = cl' (π t) ↔
        c s = c t ∨ (c s = c r' ∧ c t = c p') ∨ (c s = c p' ∧ c t = c r') := by
    have h : c p ≠ c r := fun h => hne ((hcl _ _).1 h)
    by_cases hr : c r = none
    · exact ⟨r, p, hpr.symm, hπpr.symm, hr ▸ h, h.symm, fun s t => (key s t).trans
        (or_congr Iff.rfl or_comm)⟩
    · exact ⟨p, r, hpr, hπpr, hr, h, key⟩
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hr'
  cases q with
  | zero => exact x.elim0
  | succ q =>
    rw [hx] at hne' hkey
    have hiff : ∀ s t, cl' (π s) = cl' (π t) ↔
        joinCluster x (c p') (c s) = joinCluster x (c p') (c t) := fun s t =>
      (hkey s t).trans (joinCluster_eq_iff hne' _ _).symm
    have hπc : ∀ t, joinCluster x (c p') (c (surjInv hπ (π t))) = joinCluster x (c p') (c t) :=
      fun t => (hiff _ _).1 (by rw [surjInv_eq hπ])
    refine ⟨q, fun u => joinCluster x (c p') (c (surjInv hπ u)), fun y => ?_, fun u w => ?_,
      step c p' r' x _ hp' hπ' hx hne' hπc hs⟩
    · obtain ⟨z, rfl⟩ : ∃ z, joinCluster x (c p') z = y := by
        rcases y with _ | i
        · exact ⟨none, joinCluster_none⟩
        · exact ⟨some (x.succAbove i), joinCluster_succAbove i⟩
      obtain ⟨t, rfl⟩ := hc z
      exact ⟨π t, hπc t⟩
    · obtain ⟨s, rfl⟩ := hπ u
      obtain ⟨t, rfl⟩ := hπ w
      simp only [hπc]
      exact (hiff s t).symm

/-- **A merge within a cluster.** -/
theorem PartitionMovieState.mergeWithin {lab : Fin n → Fin (l + 2)} {m : Fin (l + 2) → Fin n}
    {lab' : Fin n' → Fin (l + 1)} {m' : Fin (l + 1) → Fin n'} {cl' : Fin (l + 1) → ℕ}
    {π : Fin (l + 2) → Fin (l + 1)} (hπ : Surjective π)
    (hs : PartitionMovieState v₀ fK G lab m (cl' ∘ π) d k)
    (step : ∀ {q} (c' : Fin (l + 1) → Option (Fin q)),
      LevelMovieState v₀ fK G lab m (c' ∘ π) d k → LevelMovieState v₀ fK G' lab' m' c' d' k') :
    PartitionMovieState v₀ fK G' lab' m' cl' d' k' := by
  obtain ⟨q, c, hc, hcl, hs⟩ := hs
  have hπc : ∀ t, c (surjInv hπ (π t)) = c t := fun t =>
    (hcl _ _).2 (congrArg cl' (surjInv_eq hπ _))
  refine ⟨q, c ∘ surjInv hπ, fun y => ?_, fun u w => ?_,
    step _ (by rwa [show (c ∘ surjInv hπ) ∘ π = c from funext hπc])⟩
  · obtain ⟨t, rfl⟩ := hc y
    exact ⟨π t, hπc t⟩
  · simp only [comp_apply, hcl, surjInv_eq hπ]

/-- **A split.** -/
theorem PartitionMovieState.split {lab : Fin n → Fin (l + 2)} {m : Fin (l + 2) → Fin n}
    {lab' : Fin n' → Fin (l + 1)} {m' : Fin (l + 1) → Fin n'} {cl : Fin (l + 1) → ℕ}
    {π : Fin (l + 2) → Fin (l + 1)} (hπ : Surjective π)
    (hs : PartitionMovieState v₀ fK G' lab' m' cl d k)
    (step : ∀ {q} (c : Fin (l + 1) → Option (Fin q)),
      LevelMovieState v₀ fK G' lab' m' c d k → LevelMovieState v₀ fK G lab m (c ∘ π) d' k') :
    PartitionMovieState v₀ fK G lab m (cl ∘ π) d' k' := by
  obtain ⟨q, c, hc, hcl, hs⟩ := hs
  exact ⟨q, _, hc.comp hπ, fun s t => hcl _ _, step c hs⟩

end Diagram

end Grid
