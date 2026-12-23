/-
Incoming open boundaries that are alone on their boundary circles.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Apart
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Boundary

/-!
# Entries of cells

An *entry* is an incoming open boundary that is alone on its boundary circle.  Gluing an annulus to
an incoming circle makes it an entry.  The entries do not depend on the representative of a cell,
and its faces have the same ones; so the chains of the surfaces with given entries are a direct
summand of the complex of all chains.

## Main definitions

* `FurtherNotions.CircleCap.HasEntries`: the incoming open boundaries in a set are entries.
* `FurtherNotions.CircleCap.entriesProj`: the projection to the chains of such surfaces.

## Main results

* `FurtherNotions.CircleCap.isInvariant_hasEntries`: the entries depend only on the ribbon graph.
* `FurtherNotions.CircleCap.boundaryChain_entriesProj`: the projection is a chain map.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList Equiv Perm

/-- **Contracting an edge** keeps a slot alone on its boundary circle. -/
theorem forall_rim_contract_iff {σ τ : Perm ℕ} {p q s : ℕ} (hp : τ p = q) (hq : τ q = p)
    (hpq : p ≠ q) (hs : s ≠ p ∧ s ≠ q) :
    (∀ x ∈ rim (takeOut p (takeOut q (σ * swap p q))) (swap p q * τ) s,
        (swap p q * τ) x = x → x = s) ↔ ∀ x ∈ rim σ τ s, τ x = x → x = s := by
  have hτ {x : ℕ} (hx : x ≠ p ∧ x ≠ q) : (swap p q * τ) x = τ x :=
    swap_apply_of_ne_of_ne (fun e => hx.2 (τ.injective (e.trans hq.symm)))
      fun e => hx.1 (τ.injective (e.trans hp.symm))
  refine forall_congr' fun x => ?_
  by_cases hx : x ≠ p ∧ x ≠ q
  · rw [mem_rim_contract_iff hp hq hs hx, hτ hx]
  · refine ⟨fun _ _ h => absurd ?_ hx, fun _ h _ => ?_⟩
    · exact ⟨fun e => hpq (by rw [← hp, ← e, h]), fun e => hpq (by rw [← hq, ← e, h])⟩
    · refine (SameCycle.eq_of_right h ?_).symm
      obtain rfl | rfl : x = p ∨ x = q := by tauto
      · simp [Function.IsFixedPt, hp, takeOut_self]
      · simp [Function.IsFixedPt, hq, takeOut_eq_self takeOut_self]

variable {L : Type u} {α β : OpenClosedBoundary L} {l l' : CellList α β} {I : Set (Fin α.numOpen)}
  {p q : ℕ}

/-- The incoming open boundaries in `I` are alone on their boundary circles. -/
def HasEntries (l : CellList α β) (I : Set (Fin α.numOpen)) : Prop :=
  ∀ o ∈ I, ∀ s, openIn o s ∈ l → ∀ x ∈ rim l.next l.opposite s, l.opposite x = x → x = s

/-- **Contracting an edge** between two discs does not change the entries. -/
theorem hasEntries_contract_iff (hl : l.IsNodal) (h : IsContraction l l' p q) :
    HasEntries l' I ↔ HasEntries l I := by
  obtain ⟨h₁, h₂⟩ := hl.opposite_edge h.edge_mem
  have hpq := ne_of_edge_mem hl h.edge_mem
  refine forall₃_congr fun o _ s => (imp_congr_left (h.openIn_mem_iff o s)).trans
    (imp_congr_right fun hs => ?_)
  have hs := hl.opposite_eq_self hs rfl
  rw [h.next_eq, h.opposite_eq, forall_rim_contract_iff h₁ h₂ hpq
    ⟨fun e => hpq (by rw [← h₁, ← e, hs]), fun e => hpq (by rw [← h₂, ← e, hs])⟩]

/-- **The entries depend only on the ribbon graph.** -/
theorem isInvariant_hasEntries (I : Set (Fin α.numOpen)) :
    IsInvariant fun l : CellList α β => HasEntries l I where
  congr hn ho _ hm h o ho' s hs := hn ▸ ho ▸ h o ho' s ((hm o s).1 hs)
  map_slots {l} _ f h o ho s hs := by
    obtain ⟨y, hy, e⟩ := List.mem_map.1 hs
    cases y <;> simp [mapSlots] at e
    obtain ⟨rfl, rfl⟩ := e
    refine f.surjective.forall.2 fun x hx hx' => congrArg f ?_
    rw [mem_rim_rename_iff (next_map l f) (opposite_map l f)] at hx
    exact h _ ho _ hy x hx (f.injective ((opposite_map l f x).symm.trans hx'))
  contract_iff hl h _ := hasEntries_contract_iff hl h

variable {K : Type w} [Field K] [CharZero K] {d : ℤ}

/-- The projection to the chains of the surfaces with given entries. -/
def entriesProj (I : Set (Fin α.numOpen)) : SurfaceChains K d α β →ₗ[K] SurfaceChains K d α β :=
  (isInvariant_hasEntries I).proj K d

/-- **The projection is a chain map.** -/
theorem boundaryChain_entriesProj (I : Set (Fin α.numOpen)) (x : SurfaceChains K d α β) :
    boundaryChain K d α β (entriesProj I x) = entriesProj I (boundaryChain K d α β x) :=
  (isInvariant_hasEntries I).boundaryChain_proj hasEntries_contract_iff x

end FurtherNotions.CircleCap

end
