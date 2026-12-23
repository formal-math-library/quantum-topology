/-
Surfaces that fill no gap between intervals.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Colours
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Ends
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Gluing

/-!
# Surfaces that fill no gap

A surface fills no gap if each outgoing interval is followed by an incoming one on the free
boundary.  Gluing it to the incoming boundaries of another surface does not change which intervals
of the latter are alone on their boundary circles.

## Main definitions

* `FurtherNotions.CircleCap.FillsNoGap`: surfaces that fill no gap.
* `FurtherNotions.CircleCap.HasStrip`: surfaces with a strip between two intervals.

## Main results

* `FurtherNotions.CircleCap.HasRims.of_openGlue`, `FurtherNotions.CircleCap.hasEntries_openGlue_iff`
* `FurtherNotions.CircleCap.endsProjection_glueChain`: the chains of such surfaces.
-/

universe w u

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList Equiv Perm MulAction
open scoped Pointwise

variable {L : Type u} {α β γ : OpenClosedBoundary L} {l : CellList α β} {r : CellList β γ}
  {I : Set (Fin α.numOpen)} {I' : Set (Fin β.numOpen)} {J : Set (Fin γ.numOpen)}

/-- Each outgoing interval is followed by an incoming one. -/
def FillsNoGap (l : CellList α β) : Prop :=
  ∀ o t, openOut o t ∈ l → ∃ i, openIn i (l.next t) ∈ l

/-- The interval `i` goes to the interval `o` in a strip. -/
def HasStrip (l : CellList α β) (i : Fin α.numOpen) (o : Fin β.numOpen) : Prop :=
  ∃ s, openIn i s ∈ l ∧ openOut o (l.next s) ∈ l ∧ l.next (l.next s) = s

section Opposite

variable (hβ : β.numClosed = 0) (hl : l.IsNodal) (hr : r.IsNodal)

include hβ hl hr

/-- An edge of the second surface. -/
theorem opposite_openGlue_odd {x : ℕ} (hx : r.opposite x ≠ x) :
    (CellList.openGlue l r).opposite (2 * x + 1) = 2 * r.opposite x + 1 := by
  have hs := hl.openGlue hβ hr
  rcases opposite_cases hr x with h | h | h
  · exact absurd h hx
  · exact (hs.opposite_edge (mem_openGlue.2 (.inl ⟨_, h, rfl⟩))).1
  · exact (hs.opposite_edge (mem_openGlue.2 (.inl ⟨_, h, rfl⟩))).2

/-- An outgoing interval of the second surface. -/
theorem opposite_openGlue_openOut {o : Fin γ.numOpen} {x : ℕ} (hx : openOut o x ∈ r) :
    (CellList.openGlue l r).opposite (2 * x + 1) = 2 * x + 1 :=
  (hl.openGlue hβ hr).opposite_eq_self (mem_openGlue.2 (.inl ⟨_, hx, rfl⟩)) rfl

/-- An incoming interval of the first surface. -/
theorem opposite_openGlue_openIn {i : Fin α.numOpen} {s : ℕ} (hs : openIn i s ∈ l) :
    (CellList.openGlue l r).opposite (2 * s) = 2 * s :=
  (hl.openGlue hβ hr).opposite_eq_self (mem_openGlue.2 (.inr ⟨_, hs, rfl⟩)) rfl

/-- The intervals that are glued. -/
theorem opposite_openGlue_glued {o : Fin β.numOpen} {x t : ℕ} (hx : openIn o x ∈ r)
    (ht : openOut o t ∈ l) : (CellList.openGlue l r).opposite (2 * x + 1) = 2 * t ∧
      (CellList.openGlue l r).opposite (2 * t) = 2 * x + 1 :=
  (hl.openGlue hβ hr).opposite_edge (mem_openGlue.2 (.inr ⟨_, ht, by
    rw [glueLeftItem, hr.inSlot_eq hx, Option.map_some]⟩))

/-- A slot of the second surface with no edge is that of an interval, or no slot. -/
theorem cases_of_opposite {x : ℕ} (hx : r.opposite x = x) : (∃ o, openIn o x ∈ r) ∨
    (CellList.openGlue l r).opposite (2 * x + 1) = 2 * x + 1 := by
  by_cases hxs : x ∈ r.slots
  · obtain ⟨o | o, ho⟩ := hr.exists_hasEnd_of_opposite hβ hxs hx
    · exact .inl ⟨o, ho⟩
    · exact .inr (opposite_openGlue_openOut hβ hl hr ho)
  · refine .inr (opposite_apply_of_notMem (hl.openGlue hβ hr) fun h => hxs ?_)
    rw [slots_openGlue hβ, List.mem_append, List.mem_map, List.mem_map] at h
    obtain ⟨y, hy, h⟩ | ⟨y, -, h⟩ := h
    · exact (show y = x by omega) ▸ hy
    · omega

end Opposite

/-- **Gluing a surface that fills no gap** to the incoming boundaries makes no new rims. -/
theorem HasRims.of_openGlue (hβ : β.numClosed = 0) (hl : l.IsNodal) (hr : r.IsNodal)
    (hg : FillsNoGap l) (h : HasRims (CellList.openGlue l r) J) : HasRims r J := by
  set g := CellList.openGlue l r
  have hn (x : ℕ) : g.next (2 * x + 1) = 2 * r.next x + 1 := next_openGlue_odd hβ x
  rw [HasRims, outSlots_openGlue] at h
  -- no incoming interval is on the circles
  have hin {s : ℕ} (hs : s ∈ outSlots r J) {x : ℕ}
      (hx : 2 * x + 1 ∈ rim g.next g.opposite (2 * s + 1)) :
      g.opposite (2 * x + 1) = 2 * r.opposite x + 1 := by
    by_cases hx' : r.opposite x = x
    · obtain ⟨o, ho⟩ | h' := cases_of_opposite hβ hl hr hx'
      · obtain ⟨t, ht⟩ := hl.exists_hasEnd (.inr o)
        obtain ⟨i, hi⟩ := hg o t ht
        have h₁ := opposite_openGlue_openIn hβ hl hr hi
        rw [← next_mem_rim_iff, (opposite_openGlue_glued hβ hl hr ho ht).1,
          next_openGlue_even hβ] at hx
        have := h.eq_of_opposite _ ⟨s, hs, rfl⟩ _ hx h₁
        simp only at this
        omega
      · rw [hx']
        exact h'
    · exact opposite_openGlue_odd hβ hl hr hx'
  have hrim {s : ℕ} (hs : s ∈ outSlots r J) :
      rim r.next r.opposite s ⊆ {x | 2 * x + 1 ∈ rim g.next g.opposite (2 * s + 1)} :=
    rim_subset_of_walk hr (fun x _ hx => by
      rw [Set.mem_ofPred_eq, ← hn, ← hin hs hx, next_mem_rim_iff]
      exact hx) self_mem_rim self_mem_rim
  refine .mk' (fun s hs x hx hx' => ?_) fun S hS h₁ h₂ => ?_
  · have h₁ := hrim hs hx
    have h₂ := hin hs h₁
    rw [hx'] at h₂
    have := h.eq_of_opposite _ ⟨s, hs, rfl⟩ _ h₁ h₂
    simp only at this
    omega
  · by_contra! hall
    have hS' {x : ℕ} (hx : x ∈ S) : g.opposite (2 * x + 1) = 2 * r.opposite x + 1 := by
      obtain ⟨s, hs, h⟩ := hall x hx
      exact hin hs (hrim hs h)
    have key {f f' : Perm ℕ} (hf : f ∈ stabilizer (Perm ℕ) S)
        (h : ∀ x ∈ S, f' (2 * x + 1) = 2 * f x + 1) :
        f' ∈ stabilizer (Perm ℕ) ((2 * · + 1) '' S) := mem_stabilizer_set.2 fun y => by
      constructor
      · rintro ⟨x, hx, hxy⟩
        obtain ⟨x, rfl⟩ := f.surjective x
        have hx' := (mem_stabilizer_set.1 hf x).1 hx
        exact ⟨x, hx', f'.injective ((h x hx').trans hxy)⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨f x, (mem_stabilizer_set.1 hf x).2 hx, (h x hx).symm⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, h'⟩ := h.exists_notMem (hS.image _) (key h₁ fun x _ => hn x)
      (key h₂ fun x => hS')
    obtain ⟨s, hs, hxs⟩ := hall x hx
    exact h' _ ⟨s, hs, rfl⟩ (hrim hs hxs)

/-- **Entries at strips.**  Gluing a surface that fills no gap to the incoming boundaries, with
strips at the intervals in `I'`, keeps these entries. -/
theorem hasEntries_openGlue_iff (hβ : β.numClosed = 0) (hl : l.IsNodal) (hr : r.IsNodal)
    (hg : FillsNoGap l) (hI : ∀ i ∈ I, ∃ o ∈ I', HasStrip l i o)
    (hI' : ∀ o ∈ I', ∃ i ∈ I, HasStrip l i o) :
    HasEntries (CellList.openGlue l r) I ↔ HasEntries r I' := by
  have hs' := hl.openGlue hβ hr
  set g := CellList.openGlue l r
  have hn (x : ℕ) : g.next (2 * x + 1) = 2 * r.next x + 1 := next_openGlue_odd hβ x
  have hn' (x : ℕ) : g.next (2 * x) = 2 * l.next x := next_openGlue_even hβ x
  constructor
  · intro h o ho x hx
    obtain ⟨i, hi, s, hs, ht, hst⟩ := hI' o ho
    have h₁ := opposite_openGlue_openIn hβ hl hr hs
    obtain ⟨h₂, h₃⟩ := opposite_openGlue_glued hβ hl hr hx ht
    have key := h i hi (2 * s) (mem_openGlue.2 (.inr ⟨_, hs, rfl⟩))
    have hm : 2 * x + 1 ∈ rim g.next g.opposite (2 * s) := by
      rw [← next_mem_rim_iff, h₂, hn', hst]
      exact self_mem_rim
    -- the other intervals are not on the circle
    have hin {y : ℕ} (hy : 2 * y + 1 ∈ rim g.next g.opposite (2 * s))
        (hy' : r.opposite y = y) : y = x := by
      obtain ⟨o', ho'⟩ | h' := cases_of_opposite hβ hl hr hy'
      · obtain ⟨t, ht'⟩ := hl.exists_hasEnd (.inr o')
        obtain ⟨i', hi'⟩ := hg o' t ht'
        rw [← next_mem_rim_iff, (opposite_openGlue_glued hβ hl hr ho' ht').1, hn'] at hy
        have h₄ : l.next t = s := by
          have := key _ hy (opposite_openGlue_openIn hβ hl hr hi')
          omega
        obtain rfl : t = l.next s := l.next.injective (h₄.trans hst.symm)
        obtain rfl : o = o' := Sum.inr_injective (HasEnd.eq (e := .inr o) (e' := .inr o') ht ht' hl)
        exact hr.hasEnd_unique (e := .inl o) ho' hx
      · have := key _ hy h'
        omega
    have hrim : rim r.next r.opposite x ⊆ {y | 2 * y + 1 ∈ rim g.next g.opposite (2 * s)} := by
      refine rim_subset_of_walk hr (fun y _ hy => ?_) self_mem_rim hm
      by_cases hy' : r.opposite y = y
      · have hyx := hin hy hy'
        rw [hyx] at hy' ⊢
        rw [Set.mem_ofPred_eq, hy', ← hn, ← h₃, next_mem_rim_iff, ← hn']
        exact next_self_mem_rim h₁
      · rw [Set.mem_ofPred_eq, ← hn, ← opposite_openGlue_odd hβ hl hr hy', next_mem_rim_iff]
        exact hy
    exact fun y hy hy' => hin (hrim hy) hy'
  · intro h i hi s hs
    obtain ⟨o, ho, s, hs₀, ht, hst⟩ := hI i hi
    obtain rfl : _ = 2 * s :=
      hs'.hasEnd_unique (e := .inl i) hs (mem_openGlue.2 (.inr ⟨_, hs₀, rfl⟩))
    obtain ⟨x, hx⟩ := hr.exists_hasEnd (.inl o)
    have h₁ := opposite_openGlue_openIn hβ hl hr hs₀
    obtain ⟨h₂, h₃⟩ := opposite_openGlue_glued hβ hl hr hx ht
    have hx' := hr.opposite_eq_self hx rfl
    have key : rim g.next g.opposite (2 * s) ⊆
        {2 * s, 2 * l.next s} ∪ (2 * · + 1) '' rim r.next r.opposite x := by
      refine rim_subset_of_walk hs' (fun y _ hy => ?_) self_mem_rim (.inl (.inl rfl))
      obtain (rfl | rfl) | ⟨y, hy, rfl⟩ := hy
      · rw [h₁, hn']
        exact .inl (.inr rfl)
      · rw [h₃, hn]
        exact .inr ⟨_, next_self_mem_rim hx', rfl⟩
      · by_cases hy' : r.opposite y = y
        · obtain rfl := h o ho x hx y hy hy'
          simp only
          rw [h₂, hn', hst]
          exact .inl (.inl rfl)
        · simp only
          rw [opposite_openGlue_odd hβ hl hr hy', hn]
          exact .inr ⟨_, next_mem_rim_iff.2 hy, rfl⟩
    intro y hy hy'
    obtain (rfl | rfl) | ⟨y, hz, rfl⟩ := key hy
    · rfl
    · rw [h₃] at hy'
      omega
    · exfalso
      simp only at hy'
      by_cases hy'' : r.opposite y = y
      · obtain rfl := h o ho x hx y hz hy''
        rw [h₂] at hy'
        omega
      · rw [opposite_openGlue_odd hβ hl hr hy''] at hy'
        omega

/-- **Gluing a surface that fills no gap** commutes with the projection to the surfaces with given
rims and entries, if there are strips at the entries. -/
theorem endsProjection_glueChain {K : Type w} [Field K] [CharZero K] {d : ℤ}
    (hβ : β.numClosed = 0) (hl : l.IsNodal) (hg : FillsNoGap l)
    (hI : ∀ i ∈ I, ∃ o ∈ I', HasStrip l i o) (hI' : ∀ o ∈ I', ∃ i ∈ I, HasStrip l i o)
    (x : SurfaceChains K d β γ) :
    (endsProjection K d I J).proj (glueChain K d α β γ (chainClass K d l) x) =
      glueChain K d α β γ (chainClass K d l) ((endsProjection K d I' J).proj x) := by
  have hT := (isInvariant_hasRims (α := α) (J := J)).and (isInvariant_hasEntries I)
  have hT' := (isInvariant_hasRims (α := β) (J := J)).and (isInvariant_hasEntries I')
  refine LinearMap.congr_fun (f := hT.proj K d ∘ₗ glueChain K d α β γ (chainClass K d l))
    (g := glueChain K d α β γ (chainClass K d l) ∘ₗ hT'.proj K d)
    (surfaceChains_ext fun r hr => ?_) x
  have hs := hl.openGlue hβ hr
  have e := hasEntries_openGlue_iff hβ hl hr hg hI hI'
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases h : HasRims r J ∧ HasEntries r I'
  · rw [hT'.proj_chainClass hr h, glueChain_chainClass hl hr, glueSum_eq_chainClass K d hβ]
    exact hT.proj_chainClass hs ⟨h.1.openGlue hβ hl hr, e.2 h.2⟩
  · rw [hT'.proj_chainClass_of_not hr h, map_zero, glueChain_chainClass hl hr,
      glueSum_eq_chainClass K d hβ]
    exact hT.proj_chainClass_of_not hs fun h' => h ⟨.of_openGlue hβ hl hr hg h'.1, e.1 h'.2⟩

end FurtherNotions.CircleCap
