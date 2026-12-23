/-
Surfaces with rims, and those with rims apart from a given one.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Strips
import Canon.Lemmas.ChainFactorization.ClosedSector.Filtration
import Canon.Lemmas.FurtherNotions.CircleCap.Gaps.Matching

/-!
# Rims apart from a given one, up to quasi-isomorphism

The surfaces with some rims have the same homology as those in which no disc touches both a given
one of them and another one.

## Main results

* `FurtherNotions.CircleCap.isHomologyIso_apartRimChains`: the inclusion is a quasi-isomorphism.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem
open ChainFactorization.CellList (boundaryChain)

variable {K : Type w} [Field K] [CharZero K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}
  {J : Set (Fin β.numOpen)} {o : Fin β.numOpen} {T : CellList α β → Prop} {l : CellList α β}

/-- All surfaces with given rims. -/
theorem isRimKind_hasRims : IsRimKind J fun l : CellList α β => HasRims l J where
  isInvariant := isInvariant_hasRims
  hasRims h := h
  cut hl h := (hasRims_contract_iff hl h).1
  merge hl h _ := (hasRims_contract_iff hl h).2

/-- The surfaces with rims apart from the given one. -/
theorem isRimKind_hasApartRims :
    IsRimKind (insert o J) fun l : CellList α β => HasApartRims l o J where
  isInvariant := isInvariant_hasApartRims
  hasRims h := h.hasRims
  cut hl h h' := h'.cut hl h
  merge hl h hp h' := h'.merge hl h (.inl hp)

omit [CharZero K] in
/-- The chains of a kind of surfaces in terms of the pairing at the rims. -/
theorem IsRimKind.range_proj (hT : IsRimKind J T) : LinearMap.range (hT.isInvariant.proj K d) =
    chainsOf K d fun l (s : J → ℕ) => IsMarked T l s := by
  rw [hT.isInvariant.range_proj, chainsOf]
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, hs, hTl, rfl⟩
    have h (i : J) : ∃ s, openOut i.1 s ∈ l := by
      obtain ⟨_, _, s, rfl, -⟩ := hl.exists_split_openOut i.1
      exact ⟨s, by simp⟩
    choose s h using h
    exact ⟨l, s, ⟨hl, hs, h, hTl⟩, rfl⟩
  · rintro ⟨l, s, h, rfl⟩
    exact ⟨l, h.isNodal, h.isStable, h.kind, rfl⟩

/-- **In thin surfaces the rims are apart.** -/
theorem IsMarked.hasApartRims {s : ↥(insert o J) → ℕ} (ho : o ∉ J)
    (h : IsMarked (fun l : CellList α β => HasRims l (insert o J)) l s)
    (ht : IsThin l.next l.opposite (rimCorners l.next l.opposite s)) : HasApartRims l o J where
  hasRims := h.kind
  isApart v hv x hx y hxy t ht' hy := by
    obtain ⟨o', ho', ht'⟩ := ht'
    have hl := h.isNodal
    obtain rfl := hl.openOut_inj (h.openOut_mem ⟨o, .inl rfl⟩) hv
    obtain rfl := hl.openOut_inj (h.openOut_mem ⟨o', .inr ho'⟩) ht'
    have e := h.kind.eq_of_opposite _ ⟨o, .inl rfl, hv⟩ _ (ht.sameCycle hx hy hxy)
      (hl.opposite_eq_self ht' rfl)
    have := hl.eq_of_mem_ends hv ht' (a := s ⟨o, .inl rfl⟩) (by simp [ends]) (by simp [ends, e])
    cases this
    exact ho ho'

/-- **The surfaces with rims apart from a given one** have the homology of all surfaces with these
rims. -/
theorem isHomologyIso_apartRimChains (ho : o ∉ J) (hβ : β.numClosed = 0) (ε : ℤˣ)
    (h₁ : ∀ x ∈ apartRimChains K d α o J,
      (((ε : ℤ) : K) • boundaryChain K d α β) x ∈ apartRimChains K d α o J)
    (h₂ : ∀ x ∈ LinearMap.range (rimsProj K d α (insert o J)),
      (((ε : ℤ) : K) • boundaryChain K d α β) x ∈ LinearMap.range (rimsProj K d α (insert o J)))
    (h : apartRimChains K d α o J ≤ LinearMap.range (rimsProj K d α (insert o J))) :
    IsHomologyIso (LinearMap.restrict _ h₁) (LinearMap.restrict _ h₂) (Submodule.inclusion h) := by
  let N := thinChains K d (α := α) (insert o J) fun l => HasApartRims l o J
  have e₁ : apartRimChains K d α o J = _ :=
    range_proj_hasApartRims.symm.trans isRimKind_hasApartRims.range_proj
  have hN : ∀ x ∈ N, (((ε : ℤ) : K) • boundaryChain K d α β) x ∈ N := fun x hx =>
    N.smul_mem _ (boundary_mem_thinChains isRimKind_hasApartRims hβ hx)
  have e : N = thinChains K d (insert o J) fun l => HasRims l (insert o J) :=
    le_antisymm (chainsOf_le_iff.2 fun l s hl => chainClass_mem_chainsOf
      ⟨⟨hl.1.isNodal, hl.1.isStable, hl.1.openOut_mem, hl.1.kind.hasRims⟩, hl.2⟩)
      (chainsOf_le_iff.2 fun l s hl => chainClass_mem_chainsOf
        ⟨⟨hl.1.isNodal, hl.1.isStable, hl.1.openOut_mem, hl.1.hasApartRims ho hl.2⟩, hl.2⟩)
  have hle : N ≤ apartRimChains K d α o J := e₁ ▸ chainsOf_and_le _
  exact .of_comp_right (LinearMap.ext fun _ => rfl)
    (isHomologyIso_thinChains isRimKind_hasApartRims hβ ε e₁ rfl hN h₁ hle)
    (isHomologyIso_thinChains isRimKind_hasRims hβ ε isRimKind_hasRims.range_proj e hN h₂
      (hle.trans h))

end FurtherNotions.CircleCap

end
