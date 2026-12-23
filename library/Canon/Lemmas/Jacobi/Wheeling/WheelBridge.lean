import Canon.Lemmas.Jacobi.Wheeling.KernelIdentity
import Canon.Lemmas.Jacobi.Wheeling.WheelPoly

/-!
# From the mergings at the root colour to the map of wheels

The map of wheels `whPoly` of two plain colours is compatible with the inclusion of the
diagrams into the diagrams with a root colour. Hence the two properties of a map of wheels that
concern the combs, the graft of a comb into a wheel and the mergings of the root of a comb into
its own legs, are statements on the sum of all mergings of the roots in the space of diagrams
with a root colour; given these two statements, `whPoly` is a map of wheels in the sense of
`Jacobi.TangleSpace.IsWheelMap`.

## Main statements

* `Jacobi.TangleSpace.addRoot_whPoly`: the inclusion carries the wheels to the wheels.
* `Jacobi.TangleSpace.isWheelMap_whPoly`: `whPoly` is a map of wheels, given the graft and the
  root mergings of the combs in the space of diagrams with a root colour.
-/

noncomputable section

namespace Jacobi

open TangleDiagram

variable {S : Type} [DecidableEq S]

/-- A coloured wheel, seen as a diagram with a root colour, is the wheel with the same
colours. -/
theorem TangleDiagram.iso_addRoot_colouredWheel (κ' : Option S → SiteKind) {n : ℕ}
    (c : Fin n → S) : Iso κ' (colouredWheel c).addRoot (colouredWheel fun i => some (c i)) := by
  refine Iso.of_same (V := Fin n) (L := Fin n) rfl (fun o => ?_) ..
  cases o with
  | none =>
    change (List.finRange n).filter (fun i => (some (c i) : Option S) = none) = []
    rw [List.filter_eq_nil_iff]
    intro i _
    simp
  | some s =>
    change (List.finRange n).filter (fun i => (some (c i) : Option S) = some s)
      = (List.finRange n).filter (fun i => c i = s)
    refine List.filter_congr fun i _ => ?_
    simp

namespace TangleSpace

open KV

section AddRoot

variable (k : Type*) [CommRing k] (κ : S → SiteKind)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)] (col : Fin 2 → S)

/-- The inclusion of the diagrams into the diagrams with a root colour carries the signed wheel
of a list of letters to the signed wheel of the list. -/
theorem addRoot_wheelList (l : List (Fin 2)) :
    addRoot k κ (wheelList k κ col l) = wheelList k (rootKinds κ) (fun j => some (col j)) l := by
  unfold wheelList
  split_ifs
  · exact map_zero _
  · rw [map_smul, addRoot_of]
    exact congrArg _ (of_iso (iso_addRoot_colouredWheel (rootKinds κ) _)).symm

/-- The inclusion of the diagrams into the diagrams with a root colour carries the map of wheels
to the map of wheels. -/
theorem addRoot_whPoly (a : FreeAlgebra k (Fin 2)) :
    addRoot k κ (whPoly k κ col a) = whPoly k (rootKinds κ) (fun j => some (col j)) a := by
  have key : addRoot k κ ∘ₗ whPoly k κ col = whPoly k (rootKinds κ) fun j => some (col j) := by
    apply (FreeAlgebra.basisFreeMonoid k (Fin 2)).ext
    intro u
    rw [LinearMap.comp_apply, whPoly_basisFreeMonoid, whPoly_basisFreeMonoid]
    exact addRoot_wheelList k κ col _
  exact LinearMap.congr_fun key a

end AddRoot

variable {k : Type*} [Field k] [CharZero k] {κ : S → SiteKind}
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- **The map of wheels.** For two distinct plain colours, `whPoly` is a map of wheels, as soon
as, in the space of diagrams with a root colour, the cross terms of the mergings of the root of
a comb into a wheel are the wheel of the tangential derivative, and the mergings of the root of
a comb into its own legs are the wheel of `x_i ∂_i` of the polynomial of the comb, both up to
sign. -/
theorem isWheelMap_whPoly {col : Fin 2 → S} (hcol : ∀ i, κ (col i) = SiteKind.asterisk)
    (h01 : col 0 ≠ col 1)
    (hgraft : ∀ (i : Fin 2) (v : List (Fin 2)), v ≠ [] → ∀ a : FreeAlgebra k (Fin 2),
      fuseSum (rootKinds κ) (some (col i)) none ((rootKinds_some κ (col i)).trans (hcol i))
          (rootKinds_none κ)
          (comb κ col v * whPoly k (rootKinds κ) (fun j => some (col j)) a)
        - fuseSum (rootKinds κ) (some (col i)) none ((rootKinds_some κ (col i)).trans (hcol i))
          (rootKinds_none κ) (comb κ col v) * whPoly k (rootKinds κ) (fun j => some (col j)) a
      = - whPoly k (rootKinds κ) (fun j => some (col j))
          (polyTupleDer (Pi.single i (commWord (FreeAlgebra.ι k) v)) a))
    (hroot : ∀ (i : Fin 2) (v : List (Fin 2)), v ≠ [] →
      fuseSum (rootKinds κ) (some (col i)) none ((rootKinds_some κ (col i)).trans (hcol i))
          (rootKinds_none κ) (comb κ col v)
      = - whPoly k (rootKinds κ) (fun j => some (col j))
          (FreeAlgebra.ι k i * polyPartialDeriv k i (commWord (FreeAlgebra.ι k) v))) :
    IsWheelMap k κ col hcol (whPoly k κ col) where
  mem_degreePart d p hp := whPoly_mem_degreePart k κ col d hp
  mem_freeLegged := whPoly_mem_freeLegged k κ hcol
  map_one := whPoly_one k κ col
  map_mul_comm := whPoly_mul_comm k κ hcol
  graft_comb i v hv a := by
    have h := congrArg (dropRoot k κ) (hgraft i v hv a)
    rw [map_sub, ← addRoot_whPoly, ← addRoot_whPoly, dropRoot_mul_addRoot, map_neg,
      dropRoot_addRoot] at h
    exact h
  rootFuse_comb i v hv := by
    have h := congrArg (dropRoot k κ) (hroot i v hv)
    rw [← addRoot_whPoly, map_neg, dropRoot_addRoot] at h
    exact h
  pow_ι j m hm := whPoly_ι_pow k κ hcol j hm
  pow_add m hm := whPoly_add_pow k κ hcol h01 hm

end TangleSpace

end Jacobi
