/-
Rims that no disc joins to a given one.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Rename
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Relations

/-!
# Rims apart from a given one

Some rims are *apart* from another one if no disc touches both.  This does not depend on the
representative of the surface.

## Main definitions

* `FurtherNotions.CircleCap.IsApart`: boundary circles apart from a given one.
* `FurtherNotions.CircleCap.HasApartRims`: surfaces with rims apart from a given one.
* `FurtherNotions.CircleCap.HasFreeRims`: surfaces with rims apart from the outgoing circles.

## Main results

* `FurtherNotions.CircleCap.isInvariant_hasApartRims`: they depend only on the ribbon graph.
-/

universe u

namespace FurtherNotions.CircleCap

open Equiv Perm MulAction
open scoped Pointwise

section Ribbon

variable {σ τ σ' τ' f : Perm ℕ} {A : Set ℕ} {p q s v x y : ℕ}

/-- No disc touches both the boundary circle of `v` and that of a slot in `A`. -/
def IsApart (σ τ : Perm ℕ) (A : Set ℕ) (v : ℕ) : Prop :=
  ∀ x ∈ rim σ τ v, ∀ y, σ.SameCycle x y → ∀ s ∈ A, y ∉ rim σ τ s

/-- The boundary circles after contracting an edge. -/
theorem mem_rim_contract_iff (hp : τ p = q) (hq : τ q = p) (hs : s ≠ p ∧ s ≠ q)
    (hx : x ≠ p ∧ x ≠ q) :
    x ∈ rim (takeOut p (takeOut q (σ * swap p q))) (swap p q * τ) s ↔ x ∈ rim σ τ s := by
  have hp' : (swap p q * τ) p = p := by simp [hp]
  have hq' : (swap p q * τ) q = q := by simp [hq]
  rw [rim, ← takeOut_mul hp', ← takeOut_mul hq', show σ * swap p q * (swap p q * τ) = σ * τ by
    simp [mul_assoc]]
  exact (sameCycle_takeOut hs.1 hx.1).trans (sameCycle_takeOut hs.2 hx.2)

/-- Discs stay together when two discs are merged. -/
theorem sameCycle_merge (hs : (σ * swap p q).SameCycle p q) (h : σ.SameCycle x y) :
    (σ * swap p q).SameCycle x y := by
  refine rel_of_sameCycle ⟨.refl _, .symm, .trans⟩ (fun z => ?_) h
  by_cases hz : z = p
  · rw [hz]
    exact hs.trans ⟨1, by simp⟩
  by_cases hz' : z = q
  · rw [hz']
    exact hs.symm.trans ⟨1, by simp⟩
  · exact ⟨1, by simp [swap_apply_of_ne_of_ne hz hz']⟩

/-- The discs after a merge. -/
theorem sameCycle_or_of_merge (h : (σ * swap p q).SameCycle x y) : σ.SameCycle x y ∨
    (σ.SameCycle p x ∨ σ.SameCycle q x) ∧ (σ.SameCycle p y ∨ σ.SameCycle q y) := by
  refine rel_of_sameCycle (R := fun x y => σ.SameCycle x y ∨
    (σ.SameCycle p x ∨ σ.SameCycle q x) ∧ (σ.SameCycle p y ∨ σ.SameCycle q y))
    ⟨fun _ => .inl (.refl _ _), ?_, ?_⟩ (fun z => ?_) h
  · rintro x y (h | ⟨h, h'⟩)
    exacts [.inl h.symm, .inr ⟨h', h⟩]
  · rintro x y z (h | ⟨h, h'⟩) (h₁ | ⟨h₁, h₂⟩)
    · exact .inl (h.trans h₁)
    · exact .inr ⟨h₁.imp (·.trans h.symm) (·.trans h.symm), h₂⟩
    · exact .inr ⟨h, h'.imp (·.trans h₁) (·.trans h₁)⟩
    · exact .inr ⟨h, h₂⟩
  · by_cases hz : z = p
    · subst hz
      exact .inr ⟨.inl (.refl _ _), .inr ⟨1, by simp⟩⟩
    by_cases hz' : z = q
    · subst hz'
      exact .inr ⟨.inr (.refl _ _), .inl ⟨1, by simp⟩⟩
    · exact .inl ⟨1, by simp [swap_apply_of_ne_of_ne hz hz']⟩

/-- A disc that touches a boundary circle does so after a merge as well. -/
theorem exists_merge (hp : τ p = q) (hq : τ q = p) (hv : v ≠ p ∧ v ≠ q) (h : x ∈ rim σ τ v) :
    ∃ y ∈ rim σ τ v, (σ * swap p q).SameCycle x y ∧ y ≠ p ∧ y ≠ q := by
  by_contra! hn
  let S : Set ℕ := {y | y ∈ rim σ τ v ∧ (σ * swap p q).SameCycle x y}
  have hS : S ⊆ {p, q} := fun y hy => or_iff_not_imp_left.2 (hn y hy.1 hy.2)
  have hS' : σ * τ ∈ stabilizer (Perm ℕ) S :=
    (mem_stabilizer_set_iff_smul_set_subset ((Set.toFinite _).subset hS)).2 (by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨next_mem_rim_iff.2 hy.1, hy.2.trans ⟨1, ?_⟩⟩
      rcases hS hy with rfl | rfl
      · simp [Perm.smul_def, hp]
      · simp [Perm.smul_def, hq])
  have := hS ((mem_iff_of_sameCycle hS' h).2 ⟨h, .refl _ _⟩)
  exact this.elim hv.1 hv.2

/-- **Cutting a disc** keeps boundary circles apart. -/
theorem IsApart.cut (hp : τ p = q) (hq : τ q = p) (hs : (σ * swap p q).SameCycle p q)
    (hv : v ≠ p ∧ v ≠ q) (hA : ∀ s ∈ A, s ≠ p ∧ s ≠ q)
    (h : IsApart (takeOut p (takeOut q (σ * swap p q))) (swap p q * τ) A v) : IsApart σ τ A v := by
  intro x hx y hxy s hs' hy
  obtain ⟨x', hx', hxx', hx''⟩ := exists_merge hp hq hv hx
  obtain ⟨y', hy', hyy', hy''⟩ := exists_merge hp hq (hA s hs') hy
  refine h x' ((mem_rim_contract_iff hp hq hv hx'').2 hx') y' ?_ s hs'
    ((mem_rim_contract_iff hp hq (hA s hs') hy'').2 hy')
  rw [sameCycle_takeOut hx''.1 hy''.1, sameCycle_takeOut hx''.2 hy''.2]
  exact hxx'.symm.trans ((sameCycle_merge hs hxy).trans hyy')

/-- **Merging two discs** keeps boundary circles apart if the edge lies on one of them, or if one
disc has at most two slots. -/
theorem IsApart.merge (hp : τ p = q) (hq : τ q = p)
    (hv : v ≠ p ∧ v ≠ q) (hA : ∀ s ∈ A, s ≠ p ∧ s ≠ q)
    (hpv : p ∈ rim σ τ v ∨ (∃ s ∈ A, p ∈ rim σ τ s) ∨ σ (σ q) = q) (h : IsApart σ τ A v) :
    IsApart (takeOut p (takeOut q (σ * swap p q))) (swap p q * τ) A v := by
  have hoff {s x : ℕ} (hs : s ≠ p ∧ s ≠ q)
      (hx : x ∈ rim (takeOut p (takeOut q (σ * swap p q))) (swap p q * τ) s) : x ≠ p ∧ x ≠ q := by
    constructor <;> rintro rfl
    · exact hs.1 (SameCycle.eq_of_right hx (by simp [Function.IsFixedPt, hp, takeOut_self]))
    · exact hs.2 (SameCycle.eq_of_right hx (by
        simp [Function.IsFixedPt, hq, takeOut_eq_self takeOut_self]))
  have hσq {s : ℕ} : σ q ∈ rim σ τ s ↔ p ∈ rim σ τ s := hp ▸ next_mem_rim_iff
  intro x hx y hxy s hs hy
  have hx' := hoff hv hx
  have hy' := hoff (hA s hs) hy
  rw [mem_rim_contract_iff hp hq hv hx'] at hx
  rw [mem_rim_contract_iff hp hq (hA s hs) hy'] at hy
  rw [sameCycle_takeOut hx'.1 hy'.1, sameCycle_takeOut hx'.2 hy'.2] at hxy
  rcases sameCycle_or_of_merge hxy with hxy | ⟨hx₁, hy₁⟩
  · exact h x hx y hxy s hs hy
  rcases hpv with hpv | ⟨s', hs', hps⟩ | hpv
  · rcases hy₁ with hy₁ | hy₁
    · exact h p hpv y hy₁ s hs hy
    · exact h _ (hσq.2 hpv) y (sameCycle_apply_left.2 hy₁) s hs hy
  · rcases hx₁ with hx₁ | hx₁
    · exact h x hx p hx₁.symm s' hs' hps
    · exact h x hx _ (sameCycle_apply_right.2 hx₁.symm) s' hs' (hσq.2 hps)
  · have hq₁ {y : ℕ} (h : σ.SameCycle q y) (hy : y ≠ q) : y = σ q := by
      have hS : σ ∈ stabilizer (Perm ℕ) ({q, σ q} : Set ℕ) :=
        (mem_stabilizer_set_iff_smul_set_subset (Set.toFinite _)).2 (by
          rintro _ ⟨z, rfl | rfl, rfl⟩
          exacts [.inr rfl, .inl hpv])
      exact ((mem_iff_of_sameCycle hS h).1 (.inl rfl)).resolve_left hy
    rcases hx₁ with hx₁ | hx₁ <;> rcases hy₁ with hy₁ | hy₁
    · exact h x hx y (hx₁.symm.trans hy₁) s hs hy
    · exact h x hx p hx₁.symm s hs (hσq.1 (hq₁ hy₁ hy'.2 ▸ hy))
    · exact h p (hσq.1 (hq₁ hx₁ hx'.2 ▸ hx)) y hy₁ s hs hy
    · exact h x hx y (hx₁.symm.trans hy₁) s hs hy

/-- Renaming keeps boundary circles apart. -/
theorem IsApart.rename (hσ : ∀ a, σ' (f a) = f (σ a)) (hτ : ∀ a, τ' (f a) = f (τ a))
    (h : IsApart σ τ A v) : IsApart σ' τ' (f '' A) (f v) := by
  refine f.surjective.forall.2 fun x hx => f.surjective.forall.2 fun y hxy => ?_
  rintro _ ⟨s, hs, rfl⟩
  rw [mem_rim_rename_iff hσ hτ] at hx ⊢
  exact h x hx y ((sameCycle_rename_iff hσ).1 hxy) s hs

end Ribbon

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList

variable {L : Type u} {α β : OpenClosedBoundary L} {l l' : CellList α β} {J : Set (Fin β.numOpen)}
  {o : Fin β.numOpen} {p q v : ℕ}

/-- The outgoing open boundary `o` and those in `J` are rims, and no disc touches the circle of `o`
and another one of these. -/
structure HasApartRims (l : CellList α β) (o : Fin β.numOpen) (J : Set (Fin β.numOpen)) :
    Prop where
  hasRims : HasRims l (insert o J)
  isApart : ∀ v, openOut o v ∈ l → IsApart l.next l.opposite (outSlots l J) v

/-- The outgoing open boundaries in `J` are rims, and no annulus touches their circles. -/
structure HasFreeRims (l : CellList α β) (J : Set (Fin β.numOpen)) : Prop where
  hasRims : HasRims l J
  notMem : ∀ c w, annulus c w ∈ l → ∀ a ∈ w.map Prod.fst, ∀ s ∈ outSlots l J,
    a ∉ rim l.next l.opposite s

/-- Rims apart from the circles do not depend on the order of the items. -/
theorem HasFreeRims.of_perm (h : HasFreeRims l J) (hl : l.IsNodal) (hp : l.Perm l') :
    HasFreeRims l' J where
  hasRims := (hasRims_perm_iff hl hp).2 h.hasRims
  notMem c w hw a ha s := fun ⟨o, ho, hs⟩ => by
    rw [next_eq_of_perm hl hp, opposite_eq_of_perm hl hp]
    exact h.notMem c w (hp.mem_iff.2 hw) a ha s ⟨o, ho, hp.mem_iff.2 hs⟩

/-- Outgoing boundaries are no ends of edges. -/
theorem ne_of_openOut_mem (hl : l.IsNodal) (he : edge p q ∈ l) (ho : openOut o v ∈ l) :
    v ≠ p ∧ v ≠ q := by
  obtain ⟨h₁, h₂⟩ := hl.opposite_edge he
  have h := hl.opposite_eq_self ho rfl
  exact ⟨fun e => ne_of_edge_mem hl he (by rw [← h₁, ← e, h]),
    fun e => ne_of_edge_mem hl he (by rw [← h₂, ← e, h])⟩

/-- **Cutting a disc** keeps the rims apart. -/
theorem HasApartRims.cut (hl : l.IsNodal) (h : IsContraction l l' p q)
    (h' : HasApartRims l' o J) : HasApartRims l o J where
  hasRims := (hasRims_contract_iff hl h).1 h'.hasRims
  isApart v hv := by
    obtain ⟨h₁, h₂⟩ := hl.opposite_edge h.edge_mem
    have := h'.isApart v ((h.openOut_mem_iff o v).2 hv)
    rw [h.next_eq, h.opposite_eq, show outSlots l' J = outSlots l J by
      simp only [outSlots, h.openOut_mem_iff]] at this
    exact this.cut h₁ h₂ h.sameCycle (ne_of_openOut_mem hl h.edge_mem hv)
      fun s ⟨_, _, hs⟩ => ne_of_openOut_mem hl h.edge_mem hs

/-- **Merging two discs** keeps the rims apart if the edge lies on one of them, or if one disc has
at most two slots. -/
theorem HasApartRims.merge (hl : l.IsNodal) (h : IsContraction l l' p q)
    (hp : (∃ s ∈ outSlots l (insert o J), p ∈ rim l.next l.opposite s) ∨ l.next (l.next q) = q)
    (h' : HasApartRims l o J) : HasApartRims l' o J where
  hasRims := (hasRims_contract_iff hl h).2 h'.hasRims
  isApart v hv := by
    rw [h.openOut_mem_iff] at hv
    obtain ⟨h₁, h₂⟩ := hl.opposite_edge h.edge_mem
    rw [h.next_eq, h.opposite_eq, show outSlots l' J = outSlots l J by
      simp only [outSlots, h.openOut_mem_iff]]
    refine (h'.isApart v hv).merge h₁ h₂ (ne_of_openOut_mem hl h.edge_mem hv)
      (fun s ⟨_, _, hs⟩ => ne_of_openOut_mem hl h.edge_mem hs) ?_
    rcases hp with ⟨s, ⟨o', rfl | ho', hs⟩, hps⟩ | hp
    · exact .inl (hl.openOut_inj hs hv ▸ hps)
    · exact .inr (.inl ⟨s, ⟨o', ho', hs⟩, hps⟩)
    · exact .inr (.inr hp)

/-- **Rims apart from a given one depend only on the ribbon graph.** -/
theorem isInvariant_hasApartRims : IsInvariant fun l : CellList α β => HasApartRims l o J where
  congr {l l'} hn ho hm _ h := by
    refine ⟨(hasRims_congr hn ho hm).2 h.hasRims, fun v hv => ?_⟩
    rw [hn, ho, show outSlots l' J = outSlots l J by simp only [outSlots, hm]]
    exact h.isApart v ((hm o v).1 hv)
  map_slots {l} hl f h := by
    refine ⟨h.hasRims.map_slots hl f, fun v hv => ?_⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.1 hv
    cases y <;> simp [mapSlots] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [outSlots_map]
    exact (h.isApart _ hy).rename (next_map l f) (opposite_map l f)
  contract_iff hl h hq := ⟨fun h' => h'.cut hl h, fun h' => h'.merge hl h (.inr hq)⟩

end FurtherNotions.CircleCap
