import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Weight
import Canon.Published3.Algebra.StandardInFibre
import Mathlib.Algebra.Order.Monoid.Submonoid

/-!
# Standard exponent vectors of classes

The structure `Canon.StandardFaces.Classes` orders exponent vectors by a count and then
lexicographically, which is a monomial order.  It calls a vector of a monoid of exponents standard
if it is the smallest one of the monoid with its class.  These are the vectors of the monoid that
are standard in the sense of `Published3.IsStandardInFibre`, for the map that gives the class of a
vector and whether it lies in the monoid.

## Main definitions

* `StandardExponents.order P`: the order as a monomial order.

## Main results

* `StandardExponents.mem_standard_iff`
* `StandardExponents.mem_standard_iff_of_monoid_eq_top`: the case of all exponent vectors.
-/

noncomputable section

open Canon.StandardFaces MonomialOrder

namespace Published3.Links.StandardExponents

variable {ι C : Type*} [Fintype ι] (P : Classes ι C)

/-- The count and the coordinates of an exponent vector, as an additive map. -/
def keyHom : (ι →₀ ℕ) →+ Lex (Fin (Fintype.card ι + 1) → ℕ) where
  toFun x := P.key x
  map_zero' := congrArg toLex <| funext fun i => by
    induction i using Fin.cases <;> simp [Classes.digits]
  map_add' x y := P.key_add x y

/-- The exponent vectors as the vectors of their counts and coordinates. -/
def keyEquiv : (ι →₀ ℕ) ≃+ AddMonoidHom.mrange (keyHom P) :=
  AddEquiv.ofBijective (keyHom P).mrangeRestrict
    ⟨fun _ _ h => DFunLike.coe_injective
      (P.digits_injective (toLex.injective (congrArg Subtype.val h))),
      (keyHom P).mrangeRestrict_surjective⟩

/-- The order of `P` as a monomial order. -/
def order : MonomialOrder ι where
  syn := AddMonoidHom.mrange (keyHom P)
  toSyn := keyEquiv P
  toSyn_monotone _ _ h := P.key_strictMono.monotone h

/-- The monomial order compares the counts and then the coordinates. -/
theorem le_order_iff (x y : ι →₀ ℕ) : x ≼[order P] y ↔ P.key x ≤ P.key y :=
  Iff.rfl

/-- A vector is standard for `P` exactly when it lies in the monoid and is standard for the map that
gives the class of a vector and whether it lies in the monoid. -/
theorem mem_standard_iff (s : ι →₀ ℕ) :
    ⇑s ∈ P.standard ↔ ⇑s ∈ P.monoid ∧
      IsStandardInFibre (order P) (fun x => (⇑x ∈ P.monoid, P.cls x)) s := by
  refine and_congr_right fun hs => ⟨fun h v hv => ?_, fun h q hq hqs => ?_⟩
  · exact h v ((congrArg Prod.fst hv).mpr hs) (congrArg Prod.snd hv)
  · exact h (Finsupp.equivFunOnFinite.symm q) (Prod.ext (propext (iff_of_true hq hs)) hqs)

/-- If every vector lies in the monoid, the standard vectors for `P` are those for its classes. -/
theorem mem_standard_iff_of_monoid_eq_top (h : P.monoid = ⊤) (s : ι →₀ ℕ) :
    ⇑s ∈ P.standard ↔ IsStandardInFibre (order P) (fun x => P.cls x) s := by
  simp [mem_standard_iff, IsStandardInFibre, h]

end Published3.Links.StandardExponents
