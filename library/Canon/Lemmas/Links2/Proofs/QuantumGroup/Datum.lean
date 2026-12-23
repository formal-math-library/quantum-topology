/-
Cartan data of the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.Datum

/-!
# Cartan data of the two parts of the library

A Cartan datum of either part of the library is a generalised Cartan matrix with positive symmetrisers, so
the two types are the same.

## Main definitions

* `Published2.Links.QuantumGroup.cartanDatum`: the equivalence of the two types.
-/

namespace Published2.Links.QuantumGroup

variable {I : Type*}

/-- The Cartan data of the two parts of the library correspond: the Cartan matrix and the symmetrisers are
the same.  The inverse is `QuantumGroup.CartanDatum.toOther`. -/
@[simps symm_apply]
def cartanDatum : Canon.CartanDatum I ≃ _root_.QuantumGroup.CartanDatum I where
  toFun D :=
    { cartan := Matrix.of D.a
      d := D.d
      cartan_diag := D.a_self
      cartan_nonpos := fun _ _ h => D.a_nonpos h
      d_pos := D.d_pos
      symm := D.symmetrizable }
  invFun C := C.toOther
  left_inv _ := rfl
  right_inv _ := rfl

/-- The datum that corresponds to `D` gives `D` back. -/
@[simp]
theorem toOther_cartanDatum (D : Canon.CartanDatum I) : (cartanDatum D).toOther = D := rfl

/-- The Cartan matrices are the same. -/
@[simp]
theorem cartan_cartanDatum (D : Canon.CartanDatum I) (i j : I) :
    (cartanDatum D).cartan i j = D.a i j := rfl

/-- The symmetrisers are the same. -/
@[simp]
theorem d_cartanDatum (D : Canon.CartanDatum I) (i : I) : (cartanDatum D).d i = D.d i := rfl

end Published2.Links.QuantumGroup
