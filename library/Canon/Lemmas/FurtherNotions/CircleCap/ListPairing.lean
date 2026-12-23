/-
Pairings of surfaces that differ by one edge.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.NormalForm

/-!
# Pairings of surfaces

A pairing of surfaces adds or removes one edge between two discs.

## Main definitions

* `FurtherNotions.CircleCap.IsPairing`: pairings of surfaces with a marking.
* `FurtherNotions.CircleCap.chainsOf`: the chains of surfaces of a kind.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open Equiv Perm ChainFactorization ChainFactorization.CellItem List

variable (K : Type w) [CommRing K] {L : Type u} (d : ℤ) {α β : OpenClosedBoundary L} {S : Type*}

/-- The chains of the surfaces `l` with a marking `s` that have a property. -/
def chainsOf (M : CellList α β → S → Prop) : Submodule K (SurfaceChains K d α β) :=
  .span K {x | ∃ (l : CellList α β) (s : S), M l s ∧ x = chainClass K d l}

variable {K d} in
/-- The chain of a surface with the property. -/
theorem chainClass_mem_chainsOf {M : CellList α β → S → Prop} {l : CellList α β} {s : S}
    (h : M l s) : chainClass K d l ∈ chainsOf K d M :=
  Submodule.subset_span ⟨l, s, h, rfl⟩

variable {K d} in
/-- Submodules with these chains. -/
theorem chainsOf_le_iff {M : CellList α β → S → Prop} {N : Submodule K (SurfaceChains K d α β)} :
    chainsOf K d M ≤ N ↔ ∀ l s, M l s → chainClass K d l ∈ N := by
  refine Submodule.span_le.trans ⟨fun h l s hl => h ⟨l, s, hl, rfl⟩, fun h => ?_⟩
  rintro _ ⟨l, s, hl, rfl⟩
  exact h l s hl

variable {K d} in
/-- Surfaces with a further property. -/
theorem chainsOf_and_le {M : CellList α β → S → Prop} (P : CellList α β → S → Prop) :
    (chainsOf K d fun l s => M l s ∧ P l s) ≤ chainsOf K d M :=
  chainsOf_le_iff.2 fun _ _ h => chainClass_mem_chainsOf h.1

/-- A pairing of the stable surfaces `l` with a marking `s`, for example a slot, that have the
property `M`.  Here `E l s r` means that the edge of the pairing is there, with the end `r`, and
`V l s b c` that it is missing, and goes from the corner before `b` to the corner before `c`.
Adding another edge and then removing the edge of the pairing lowers the rank. -/
structure IsPairing [SMul (Perm ℕ) S] {W : Type*} [LT W] (M : CellList α β → S → Prop)
    (E : CellList α β → S → ℕ → Prop) (V : CellList α β → S → ℕ → ℕ → Prop)
    (rank : CellList α β → S → W) : Prop where
  isNodal {l : CellList α β} {s : S} (hl : M l s) : l.IsNodal
  isStable {l : CellList α β} {s : S} (hl : M l s) : l.IsStable
  marking_unique {l : CellList α β} {s s' : S} (hl : M l s) (hl' : M l s') : s = s'
  of_isSame {l l' : CellList α β} {s : S} (h : IsSame K d l l') (hl : M l s) : M l' s
  rename {l : CellList α β} {s : S} (f : Perm ℕ) (hl : M l s) : M (l.map (mapSlots f)) (f • s)
  edge_of_isSame {l l' : CellList α β} {s : S} {r : ℕ} (h : IsSame K d l l') (hl : M l s)
    (hr : E l s r) : E l' s r
  edge_rename {l : CellList α β} {s : S} {r : ℕ} (f : Perm ℕ) (hl : M l s) (hr : E l s r) :
    E (l.map (mapSlots f)) (f • s) (f r)
  edge_unique {l : CellList α β} {s : S} {r r' : ℕ} (hl : M l s) (hr : E l s r)
    (hr' : E l s r') : r = r'
  not_sameCycle {l : CellList α β} {s : S} {r : ℕ} (hl : M l s) (hr : E l s r) :
    ¬ l.next.SameCycle r (l.opposite r)
  missing_of_isSame {l l' : CellList α β} {s : S} {b c : ℕ} (h : IsSame K d l l') (hl : M l s)
    (hv : V l s b c) : V l' s b c
  sameCycle {l : CellList α β} {s : S} {b c : ℕ} (hl : M l s) (hv : V l s b c) :
    l.next.SameCycle b c
  corners_ne {l : CellList α β} {s : S} {b c : ℕ} (hl : M l s) (hv : V l s b c) :
    b ≠ c ∧ l.next b ≠ c ∧ l.next c ≠ b
  mem_cut {s : S} {p q : ℕ} {lp lq : Option L} {A B : List (ℕ × Option L)} {R : CellList α β}
    (hA : 2 ≤ A.length) (hB : 2 ≤ B.length) (h : (joined p q lp lq A B R).IsNodal)
    (hl : M (disc (A ++ B) :: R) s) : M (joined p q lp lq A B R) s
  mem_merge {s : S} {p q : ℕ} {lp lq : Option L} {A B : List (ℕ × Option L)} {R : CellList α β}
    (hA : 2 ≤ A.length) (hB : 2 ≤ B.length) (h : M (joined p q lp lq A B R) s)
    (hp : E (joined p q lp lq A B R) s p) : M (disc (A ++ B) :: R) s
  missing_iff {l t : CellList α β} {s : S} {p q b c : ℕ} (hl : M l s) (ht : M t s)
    (h : IsChord l.next l.opposite t.next t.opposite p q b c) : V l s b c ↔ E t s p
  rank_lt {l l' t : CellList α β} {s : S} {p q b c b' c' r b₁ c₁ : ℕ} (hl : M l s)
    (hv : V l s b c) (ht : M t s) (h : IsChord l.next l.opposite t.next t.opposite p q b' c')
    (hbc : ¬ (b' = b ∧ c' = c)) (hcb : ¬ (c' = b ∧ b' = c)) (hr : E t s r) (hl' : M l' s)
    (hv' : V l' s b₁ c₁)
    (h' : IsChord l'.next l'.opposite t.next t.opposite r (t.opposite r) b₁ c₁) :
    rank l' s < rank l s

end FurtherNotions.CircleCap

end
