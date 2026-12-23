/-
Pieces at one base point, and the exchange of terms of a sum.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.NaturalPoints

/-!
# Pieces at a base point, and exchange

The pieces of a connected space are the pieces of its fundamental group at one base point up to
conjugation.  Let some terms of two finite sums be free, and let the other terms correspond, so that
partners are equal.  Then each sum less the sum of its free terms is the same.

## Main definitions

* `UniversalPairing.IsPartnership`: one half of a correspondence.
* `UniversalPairing.GroupPieces.spacePiece`: the pieces at a base point.

## Main results

* `UniversalPairing.finsum_sub_finsum_eq`: the exchange of terms.
* `UniversalPairing.GroupPieces.spacePiece_eq_iff`,
  `UniversalPairing.GroupPieces.spacePiece_surjective`: the pieces of a connected space.
-/

open Function FundamentalGroup

noncomputable section

namespace UniversalPairing

section Exchange

variable {Z Z' I I' : Type*}

/-- **One half of a correspondence** `R` between the elements of two sets outside of `F` and
`F'`. -/
structure IsPartnership (F : Set Z) (F' : Set Z') (R : Z → Z' → Prop) : Prop where
  /-- Partners are unique. -/
  eq {z : Z} {z' t' : Z'} (hz : R z z') (ht : R z t') : z' = t'
  mem {z : Z} {z' : Z'} (hz : R z z') (h : z ∈ F) : z' ∈ F'
  exists_partner {z : Z} (hz : z ∉ F) : ∃ z', R z z'

/-- The sum over the values of an injective map and the sum over all others. -/
theorem finsum_sub_finsum_comp [Finite Z] {e : I → Z} (he : Injective e) (w : Z → ℝ) :
    ∑ᶠ z, w z - ∑ᶠ i, w (e i) = ∑ᶠ z : ↥(Set.range e)ᶜ, w z := by
  rw [← finsum_mem_univ, ← Set.union_compl_self (Set.range e),
    finsum_mem_union disjoint_compl_right (Set.toFinite _) (Set.toFinite _), finsum_mem_range he,
    add_sub_cancel_left, finsum_set_coe_eq_finsum_mem]

/-- **The exchange of terms.**  If the terms of two sums that are not free correspond, then each sum
less the sum of its free terms is the same. -/
theorem finsum_sub_finsum_eq [Finite Z] [Finite Z'] {e : I → Z} (he : Injective e) {e' : I' → Z'}
    (he' : Injective e') {R : Z → Z' → Prop} (h : IsPartnership (Set.range e) (Set.range e') R)
    (h' : IsPartnership (Set.range e') (Set.range e) (flip R)) {w : Z → ℝ} {w' : Z' → ℝ}
    (hw : ∀ {z z'}, R z z' → w z = w' z') :
    ∑ᶠ z, w z - ∑ᶠ i, w (e i) = ∑ᶠ z, w' z - ∑ᶠ i, w' (e' i) := by
  have hex : ∀ z : ↥(Set.range e)ᶜ, ∃ z' : ↥(Set.range e')ᶜ, R z z' := fun ⟨z, hz⟩ => by
    obtain ⟨z', hz'⟩ := h.exists_partner hz
    exact ⟨⟨z', fun h2 => hz (h'.mem hz' h2)⟩, hz'⟩
  choose k hk using hex
  rw [finsum_sub_finsum_comp he, finsum_sub_finsum_comp he']
  refine finsum_eq_of_bijective k ⟨fun z t hzt => ?_, fun ⟨z', hz'⟩ => ?_⟩ fun z => hw (hk z)
  · refine Subtype.ext (h'.eq (hk z) ?_)
    rw [hzt]
    exact hk t
  · obtain ⟨z, hz⟩ := h'.exists_partner hz'
    exact ⟨⟨z, fun h2 => hz' (h.mem hz h2)⟩, Subtype.ext (h.eq (hk _) hz)⟩

end Exchange

namespace GroupPieces

variable {C : Type} {W : GroupPoints C} {O Q : Type} (L : GroupPieces W O Q) {X : Type}
  [TopologicalSpace X]

/-- A piece of the fundamental group as a piece of the space. -/
def spacePiece {x : X} (a : L.Pt (FundamentalGroup X x)) : L.SpacePiece X :=
  Quotient.mk _ ⟨x, a⟩

/-- Pieces at one base point are equal as pieces of the space when they are conjugate. -/
theorem spacePiece_eq_iff {x : X} {a b : L.Pt (FundamentalGroup X x)} :
    L.spacePiece a = L.spacePiece b ↔
      ∃ g : FundamentalGroup X x, L.map (MulAut.conj g) a = b := by
  refine ⟨fun h => ?_, fun ⟨g, h⟩ => ?_⟩
  · obtain ⟨p, hp⟩ := Quotient.exact h
    exact ⟨_, (congrArg (fun e => L.map e a) (mulEquivOfPath_self p)).symm.trans hp⟩
  · obtain ⟨p, rfl⟩ := Quotient.exists_rep g
    exact Quotient.sound ⟨p, (congrArg (fun e => L.map e a) (mulEquivOfPath_self p)).trans h⟩

/-- Every piece of a connected space is one at the base point. -/
theorem spacePiece_surjective [PathConnectedSpace X] (x : X) :
    Surjective (L.spacePiece : L.Pt (FundamentalGroup X x) → L.SpacePiece X) := fun b => by
  induction b using Quotient.inductionOn with
  | _ b =>
    obtain ⟨y, b⟩ := b
    let p := PathConnectedSpace.somePath x y
    obtain ⟨a, rfl⟩ := (L.equiv (fundamentalGroupMulEquivOfPath p)).surjective b
    exact ⟨a, Quotient.sound ⟨p, rfl⟩⟩

end GroupPieces

end UniversalPairing
