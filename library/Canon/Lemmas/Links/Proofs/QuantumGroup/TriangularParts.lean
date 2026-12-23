import Canon.Lemmas.Links.Proofs.QuantumGroup.Basic
import Canon.QuantumGroup.Triangular

/-!
# The parts of the triangular decomposition of a quantum group

The subalgebras `Canon.QuantumGroup.negativePart` and `Canon.QuantumGroup.zeroPart` of the quantum
group of a root datum are `QuantumGroup.Uq.negPart` and `QuantumGroup.Uq.cartanPart` of its lattice
data.

`QuantumGroup.Uq` is defined for more lattice data than come from a root datum: the pairing with the
simple root `α_i` need not be divisible by `d_i`.

## Main results

* `Published.Links.TriangularParts.map_negativePart`: the negative parts agree.
* `Published.Links.TriangularParts.map_zeroPart`: the Cartan parts agree.
* `Published.Links.TriangularParts.existsUnique_latticeDatum_iff`: the lattice data of root data.
-/

namespace Published.Links.TriangularParts

open _root_.QuantumGroup Published.Links.QuantumGroup

variable {I : Type*} {D : Canon.CartanDatum I} {X : Type*} [AddCommGroup X]

/-- The symmetrisers are not zero. -/
private theorem d_ne_zero (i : I) : (D.d i : ℤ) ≠ 0 := by exact_mod_cast (D.d_pos i).ne'

/-- A root datum is determined by its lattice data. -/
theorem latticeDatum_injective :
    Function.Injective (latticeDatum : Canon.RootDatum D X → LatticeDatum _ X) := by
  intro R S h
  have hr : R.root = S.root := congrArg LatticeDatum.root h
  have hc : R.coroot = S.coroot := funext fun i => LinearMap.ext fun x =>
    mul_left_cancel₀ (d_ne_zero i) (by rw [← latticeDatum_pairing, h, latticeDatum_pairing])
  cases R
  cases S
  congr

/-- Lattice data come from a root datum, and from one only, exactly when the pairing with each
simple root `α_i` is divisible by `d_i`. -/
theorem existsUnique_latticeDatum_iff
    (L : LatticeDatum (Published.Links.CartanDatum.cartanDatumEquiv.symm D) X) :
    (∃! R : Canon.RootDatum D X, latticeDatum R = L) ↔ ∀ i x, (D.d i : ℤ) ∣ L.pairing i x := by
  constructor
  · rintro ⟨R, rfl, -⟩ i x
    exact ⟨_, latticeDatum_pairing R i x⟩
  · intro h
    choose c hc using h
    let S : Canon.RootDatum D X :=
      { root := L.root
        coroot := fun i => AddMonoidHom.toIntLinearMap (AddMonoidHom.mk' (c i) fun x y =>
          mul_left_cancel₀ (d_ne_zero i) (by rw [mul_add, ← hc, ← hc, ← hc, map_add]))
        coroot_root := fun i j => mul_left_cancel₀ (d_ne_zero i) (by
          show (D.d i : ℤ) * c i (L.root j) = _
          rw [← hc, D.symmetrizable]
          exact L.pairing_root j i) }
    have hS : latticeDatum S = L := Subtype.ext (Prod.ext rfl (funext fun i => by
      ext x
      exact (latticeDatum_pairing S i x).trans (hc i x).symm))
    exact ⟨S, hS, fun R hR => latticeDatum_injective (hR.trans hS.symm)⟩

variable (R : Canon.RootDatum D X) {k : Type*} [Field k] (q : kˣ)

/-- **The negative parts agree**: the isomorphism of the two quantum groups of a root datum carries
`Canon.QuantumGroup.negativePart` onto `QuantumGroup.Uq.negPart`. -/
theorem map_negativePart :
    (Canon.QuantumGroup.negativePart R q).map (equiv R q).toAlgHom =
      Uq.negPart k q (latticeDatum R) := by
  rw [Canon.QuantumGroup.negativePart, AlgHom.map_adjoin, ← Set.range_comp]
  exact congrArg (fun f => Algebra.adjoin k (Set.range f)) (funext (equiv_F R q))

/-- **The Cartan parts agree**: the isomorphism of the two quantum groups of a root datum carries
`Canon.QuantumGroup.zeroPart` onto `QuantumGroup.Uq.cartanPart`. -/
theorem map_zeroPart :
    (Canon.QuantumGroup.zeroPart R q).map (equiv R q).toAlgHom =
      Uq.cartanPart k q (latticeDatum R) := by
  rw [Canon.QuantumGroup.zeroPart, AlgHom.map_adjoin, ← Set.range_comp]
  exact congrArg (fun f => Algebra.adjoin k (Set.range f)) (funext (equiv_K R q))

end Published.Links.TriangularParts
