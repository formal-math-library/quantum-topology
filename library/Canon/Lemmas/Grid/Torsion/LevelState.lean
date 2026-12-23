/-
The ribbon state of a level of a marked diagram.
-/
import Canon.Lemmas.Grid.Torsion.Join
import Canon.Lemmas.Grid.Torsion.LevelEquiv
import Canon.Lemmas.Grid.ValidLabelling
import Canon.Lemmas.KnotFloer.RibbonState

/-!
# The ribbon state of a level

A validly labelled diagram with a marked column of every label is in the ribbon state if its
collapsed homology is, with the common variable and the operators of the rectangles with one `X`
at each label.  An equivalence of levels keeps the state, and a switch of the `O`s of two
components is a join.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `Grid.Diagram.LevelState`: the state of a level.

## Main results

* `Grid.Diagram.LevelEquiv.levelState`: equivalent levels have the same states.
* `Grid.Diagram.LevelEquiv.levelState_base`: the start of a movie.
* `Grid.Diagram.IsOSwitch.exists_levelState_join`: a switch of `O`s is a join.
-/

open Finset MonomialGenerators

namespace Grid

namespace Diagram

variable {M₀ : Type*} [AddCommGroup M₀] [Module (ZMod 2) M₀] {v₀ : Module.End (ZMod 2) M₀}
  {n n' l b s : ℕ} {G : Diagram n} {G' : Diagram n'}

/-- The collapsed homology with the common variable and the operators of the labels is in the
ribbon state with root `r` after `b` births and `s` joins. -/
def LevelState (v₀ : Module.End (ZMod 2) M₀) (G : Diagram n) (lab : Fin n → Fin (l + 1))
    (m : Fin (l + 1) → Fin n) (r : Fin (l + 1)) (b s : ℕ) : Prop :=
  ∀ f : Fin (l + 1) → Module.End (ZMod 2) (G.collapsedHomology m),
    (∀ t, IsInduced G m G m (G.oneXOp (univ.filter fun c => lab c = t)) (f t)) →
      KnotFloer.IsRibbonState v₀ (G.collapsedVar m) f r b s

/-- A validly labelled diagram has an operator for every label. -/
theorem exists_labelOps (G : Diagram n) {lab : Fin n → Fin (l + 1)}
    (e : G.Component ≃ Fin (l + 1)) (he : ∀ c, e (G.comp c) = lab c) (m : Fin (l + 1) → Fin n) :
    ∃ f : Fin (l + 1) → Module.End (ZMod 2) (G.collapsedHomology m),
      ∀ t, IsInduced G m G m (G.oneXOp (univ.filter fun c => lab c = t)) (f t) :=
  Classical.axiomOfChoice fun t => G.exists_oneXOp_isInduced m fun c => by
    simp only [mem_filter, mem_univ, true_and, ← he, G.comp_next]

/-- **Equivalent levels have the same states.** -/
theorem LevelEquiv.levelState {lab : Fin n → Fin (l + 1)} {m : Fin (l + 1) → Fin n}
    {lab' : Fin n' → Fin (l + 1)} {m' : Fin (l + 1) → Fin n'}
    (h : G.LevelEquiv lab m G' lab' m') (e : G.Component ≃ Fin (l + 1))
    (he : ∀ c, e (G.comp c) = lab c) {r : Fin (l + 1)} (hG : LevelState v₀ G lab m r b s) :
    LevelState v₀ G' lab' m' r b s := by
  obtain ⟨u, hv, hu, -⟩ := h
  obtain ⟨f, hf⟩ := G.exists_labelOps e he m
  exact fun f' hf' => (hG f hf).congr u hv fun t _ => hu t (f t) (f' t) (hf t) (hf' t)

/-- **The start of a movie**: a level equivalent to that of the first knot is in the state
without births and joins. -/
theorem LevelEquiv.levelState_base {lab : Fin n → Fin 1} {m : Fin 1 → Fin n}
    {lab' : Fin n' → Fin 1} {m' : Fin 1 → Fin n'} (h : G.LevelEquiv lab m G' lab' m') :
    LevelState (G.collapsedVar m) G' lab' m' 0 0 0 := by
  obtain ⟨u, hv, -⟩ := h
  exact fun f' _ => KnotFloer.IsRibbonState.base u hv f'

/-- The count with one `X` in the columns of some labels adds up over the labels. -/
theorem oneXOp_filter_comp (G : Diagram n) {k : ℕ} (lab : Fin n → Fin (l + 1))
    (π : Fin (l + 1) → Fin k) (t : Fin k) :
    G.oneXOp (univ.filter fun c => π (lab c) = t) =
      ∑ a with π a = t, G.oneXOp (univ.filter fun c => lab c = a) := by
  unfold oneXOp
  rw [← Finset.sum_fiberwise_of_maps_to (g := lab) (t := univ.filter fun a => π a = t)]
  · refine Finset.sum_congr rfl fun a ha => Finset.sum_congr ?_ fun _ _ => rfl
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun c _ => ⟨And.right, fun hc => ⟨?_, hc⟩⟩
    rw [hc]
    exact (Finset.mem_filter.1 ha).2
  · exact fun c hc => by simpa using hc

/-- **A switch of the `O`s of two components is a join.**  For columns marked by the labels in a
suitable way, the state of the first diagram gives that of the second, whatever the root. -/
theorem IsOSwitch.exists_levelState_join {N : ℕ} {S S' : Diagram N} {j j' : Fin N}
    (h : IsOSwitch S S' j j') {μ : Fin N → Fin (l + 1 + 1)}
    (ε : S.Component ≃ Fin (l + 1 + 1)) (hε : ∀ c, ε (S.comp c) = μ c)
    {π : Fin (l + 1 + 1) → Fin (l + 1)} (hπ : Function.Surjective π)
    (ε' : S'.Component ≃ Fin (l + 1)) (hε' : ∀ c, ε' (S'.comp c) = π (μ c))
    (hne : μ j ≠ μ j') (heq : π (μ j) = π (μ j')) (r : Fin (l + 1 + 1)) :
    ∃ (mS : Fin (l + 1 + 1) → Fin N) (mS' : Fin (l + 1) → Fin N),
      (∀ t, μ (mS t) = t) ∧ (∀ t, π (μ (mS' t)) = t) ∧
        (LevelState v₀ S μ mS r b s → LevelState v₀ S' (π ∘ μ) mS' (π r) b (s + 1)) := by
  classical
  obtain ⟨a, c, hac, hcr⟩ : ∃ a c, ((a = j ∧ c = j') ∨ (a = j' ∧ c = j)) ∧ μ c ≠ r := by
    by_cases hr : μ j' = r
    · exact ⟨j', j, Or.inr ⟨rfl, rfl⟩, fun e => hne (e.trans hr.symm)⟩
    · exact ⟨j, j', Or.inl ⟨rfl, rfl⟩, hr⟩
  have hne' : μ a ≠ μ c := by
    rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hne, hne.symm]
  have heq' : π (μ a) = π (μ c) := by
    rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [heq, heq.symm]
  have hO : S'.O = S.O * Equiv.swap a c := by
    rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h.2.2.1, h.2.2.1.trans (by rw [Equiv.swap_comm])]
  -- the markings
  obtain ⟨m₀, hm₀⟩ := S.exists_marking ε hε
  set mS := Function.update (Function.update m₀ (μ a) a) (μ c) c with hmS
  have hmSlab : ∀ t, μ (mS t) = t := fun t => by
    rcases eq_or_ne t (μ c) with rfl | hc
    · simp [mS]
    rcases eq_or_ne t (μ a) with rfl | ha
    · simp [mS, Function.update_of_ne hc]
    · simp [mS, Function.update_of_ne hc, Function.update_of_ne ha, hm₀]
  have hbij : Function.Bijective (π ∘ (μ c).succAbove) := by
    have hs : Function.Surjective (π ∘ (μ c).succAbove) := fun y => by
      obtain ⟨x, rfl⟩ := hπ y
      obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq hne'
      rcases Fin.eq_self_or_eq_succAbove (μ c) x with rfl | ⟨t, rfl⟩
      · exact ⟨p, by rw [Function.comp_apply, hp, heq']⟩
      · exact ⟨t, rfl⟩
    exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩
  set σ := Equiv.ofBijective _ hbij
  set mS' : Fin (l + 1) → Fin N := fun t => mS ((μ c).succAbove (σ.symm t))
  have hmS'lab : ∀ t, π (μ (mS' t)) = t := fun t => by
    simp only [mS', hmSlab]
    exact σ.apply_symm_apply t
  refine ⟨mS, mS', hmSlab, hmS'lab, fun hS g hg => ?_⟩
  have hcS : mS (μ c) = c := by simp [mS]
  have haS : mS (μ a) = a := by simp [mS, Function.update_of_ne hne']
  have ha' : a ∈ Set.range mS' := by
    obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq hne'
    exact ⟨σ p, by simp only [mS', Equiv.symm_apply_apply, hp, haS]⟩
  have hc' : c ∉ Set.range mS' := fun ⟨t, ht⟩ => by
    have h1 := congrArg μ ht
    simp only [mS', hmSlab] at h1
    exact Fin.succAbove_ne _ _ h1
  have hrange : Set.range mS = insert c (Set.range mS') := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨t, rfl⟩
      rcases Fin.eq_self_or_eq_succAbove (μ c) t with rfl | ⟨t, rfl⟩
      · exact Or.inl hcS
      · exact Or.inr ⟨σ t, by simp only [mS', Equiv.symm_apply_apply]⟩
    · rintro (rfl | ⟨t, rfl⟩)
      exacts [⟨_, hcS⟩, ⟨_, rfl⟩]
  -- the maps of the join
  have hmem : ∀ i, i = j ∨ i = j' → i ∈ Set.range mS := fun i hi => by
    rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hi with rfl | rfl
    exacts [⟨_, haS⟩, ⟨_, hcS⟩, ⟨_, hcS⟩, ⟨_, haS⟩]
  obtain ⟨φ, ψ, hφU, hψU, hψφ, hφψ, hI⟩ := h.exists_switchMaps
  obtain ⟨hφd, hψd, -, -⟩ := hI mS (hmem j (Or.inl rfl)) (hmem j' (Or.inr rfl))
  have hUa : ∀ z, mulVar (ZMod 2) (Equiv.Perm (Fin N)) j z -
      mulVar (ZMod 2) (Equiv.Perm (Fin N)) a z ∈ collapseRel mS := fun z => by
    obtain ⟨x, hx⟩ := hmem j (Or.inl rfl)
    rw [ZModModule.sub_eq_add, ← hx, ← haS]
    exact mulVar_add_mulVar_mem_collapseRel mS x (μ a) z
  obtain ⟨F, E, hFv, hEv, -, -, -, hP, hD⟩ := Diagram.exists_joinMaps (S := S) (G' := S') h.2.1 hO
    (P := univ.filter fun i => μ i = μ c)
    (fun i => by simp only [mem_filter, mem_univ, true_and, ← hε, S.comp_next])
    (by simpa using hne') (by simp) hrange ha' hc' ψ φ (fun t => hψU _) (fun t => hφU _) hψd hφd
    (fun z => by rw [← LinearMap.comp_apply, hψφ]; exact hUa z)
    (fun z => by rw [← LinearMap.comp_apply, hφψ]; exact hUa z)
  obtain ⟨f, hf⟩ := S.exists_labelOps ε hε mS
  obtain ⟨hFfE, hEFf⟩ := hP (f (μ c)) (hf _)
  have hfib : ∀ t, IsInduced S mS S mS (S.oneXOp (univ.filter fun i => π (μ i) = t))
      (∑ d with π d = t, f d) := fun t => by
    rw [oneXOp_filter_comp]
    exact isInduced_sum _ fun d _ => hf d
  have hclosed : ∀ t i, (i ∈ univ.filter fun i => π (μ i) = t) ↔
      S'.next i ∈ univ.filter fun i => π (μ i) = t := fun t i => by
    simp only [mem_filter, mem_univ, true_and, ← hε', S'.comp_next]
  refine (hS f hf).join hπ hne' heq' hcr F E (fun y => LinearMap.congr_fun hFv y)
    (fun x => LinearMap.congr_fun hEv x)
    (fun y => LinearMap.congr_fun (comp_collapsedVar_of_isInduced_oneXOp (hf (μ c))) y)
    (fun x y _ _ => commute_of_isInduced_oneXOp (hf x) (hf y))
    (fun y => LinearMap.congr_fun (comp_self_eq_zero_of_isInduced_oneXOp (hf (μ c))) y)
    (fun x => LinearMap.congr_fun hFfE x) (fun y => LinearMap.congr_fun hEFf y)
    (fun t _ y => ?_) fun t _ x => ?_
  · have h1 := LinearMap.congr_fun (hD _ (hclosed t) _ _ (hfib t) (hg t)).1 y
    simp only [LinearMap.comp_apply, LinearMap.sum_apply] at h1
    exact h1.symm
  · have h1 := LinearMap.congr_fun (hD _ (hclosed t) _ _ (hfib t) (hg t)).2 x
    simp only [LinearMap.comp_apply, LinearMap.sum_apply] at h1
    exact h1.symm

end Diagram

end Grid
