import Canon.Lemmas.Links.Proofs.QuantumGroup.CartanDatum
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Other.Proofs.Lemmas.QuantumGroup.PositiveRoots

/-!
# The Cartan datum of type `B₂` in two versions

The library has two structures of Cartan data, in bijection by
`Published.Links.CartanDatum.cartanDatumEquiv`, and a datum of type `B₂` in each. One has the short
simple root first, the other the long one. They are the same datum with the two simple roots
exchanged.

## Main results

* `Published.Links.CartanDatum.cartanDatumEquiv_typeB2`: the two data of type `B₂` agree when the
  two simple roots are exchanged.
* `Published.Links.CartanDatum.cartanDatumEquiv_relabel_typeB2_iff`: no other renaming of the simple
  roots makes them equal.
-/

namespace Published.Links.CartanDatum

/-- The Cartan datum in which the simple roots are renamed by a bijection of the index sets. -/
@[simps]
def relabel {I J : Type*} (e : I ≃ J) (C : QuantumGroup.CartanDatum I) :
    QuantumGroup.CartanDatum J where
  cartan := C.cartan.submatrix e.symm e.symm
  d j := C.d (e.symm j)
  cartan_diag _ := C.cartan_diag _
  cartan_nonpos _ _ h := C.cartan_nonpos _ _ (e.symm.injective.ne h)
  d_pos _ := C.d_pos _
  symm _ _ := C.symm _ _

/-- Two Cartan data with the same matrix and the same symmetrisers are equal. -/
theorem canonCartanDatum_ext {I : Type*} {D D' : Canon.CartanDatum I}
    (ha : ∀ i j, D.a i j = D'.a i j) (hd : ∀ i, D.d i = D'.d i) : D = D' := by
  cases D
  cases D'
  obtain rfl := funext₂ ha
  obtain rfl := funext hd
  rfl

/-- The Cartan datum `QuantumGroup.CartanDatum.typeB2`, whose first simple root is short, is the
Cartan datum `Canon.CartanDatum.typeB2`, whose first simple root is long, with the two simple roots
exchanged: after this renaming the bijection `cartanDatumEquiv` between the two structures of Cartan
data carries one to the other. -/
theorem cartanDatumEquiv_typeB2 :
    cartanDatumEquiv (relabel (Equiv.swap 0 1) QuantumGroup.CartanDatum.typeB2) =
      Canon.CartanDatum.typeB2 :=
  canonCartanDatum_ext (by decide) (by decide)

/-- The exchange is the only renaming of the simple roots that makes the two data of type `B₂`
equal. -/
theorem cartanDatumEquiv_relabel_typeB2_iff (e : Equiv.Perm (Fin 2)) :
    cartanDatumEquiv (relabel e QuantumGroup.CartanDatum.typeB2) = Canon.CartanDatum.typeB2 ↔
      e = Equiv.swap 0 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ cartanDatumEquiv_typeB2⟩
  have h0 : QuantumGroup.CartanDatum.typeB2.d (e.symm 0) = Canon.CartanDatum.typeB2.d 0 :=
    congrArg (fun D : Canon.CartanDatum (Fin 2) => D.d 0) h
  clear h
  revert e
  decide

end Published.Links.CartanDatum
