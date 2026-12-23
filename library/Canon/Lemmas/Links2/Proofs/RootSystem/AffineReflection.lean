/-
Affine reflections of the weight lattice.
-/
import Canon.Bridge.Proofs.QuantumGroup.Datum
import Canon.Lemmas.FurtherNotions.MathlibLinks.CartanRootSystem
import Canon.LinearAlgebra.RootSystem.AffineWeylGroup
import Canon.Other.Proofs.QuantumGroup.AffineWeylGroup

/-!
# Affine reflections of the weight lattice

The official affine reflection `s_{β,m}` of a root pairing is the reflection in the root `β`,
followed by the translation by `m β`.  `Canon.CartanDatum.affineSimpleReflection` is the reflection
of the weight lattice of a Cartan datum for a simple root.  It is the official affine reflection at
this simple root, for every root pairing on the weight lattice that has the simple root and its
coroot among its roots and coroots; the roots of a datum of finite type are such a root pairing.

## Main results

* `Published2.Links.AffineReflection.affineSimpleReflection_eq`: any root pairing with the simple
  root.
* `Published2.Links.AffineReflection.affineReflection_simpleIndex`: the root system of a Cartan
  datum of finite type.
-/

open QuantumGroup QuantumGroup.CartanDatum FurtherNotions.QuantumGroup.CartanDatum

namespace Published2.Links.AffineReflection

/-- Let `P` be a root pairing on the weight lattice of the Cartan datum `D` that has the simple root
`α_i` as its root `k`, with the simple coroot.  Then the affine reflection of `D` at `i` is the
official affine reflection of `P` at `k`, for every integer `c`. -/
theorem affineSimpleReflection_eq {I ι N : Type*} [AddCommGroup N] (D : Canon.CartanDatum I)
    (P : RootPairing ι ℤ (I → ℤ) N) {i : I} {k : ι} (hroot : P.root k = D.weightLattice.root i)
    (hcoroot : P.coroot' k = D.weightLattice.coroot i) (c : ℤ) :
    D.affineSimpleReflection i c = P.affineReflection k c := by
  have h : D.weightLattice.reflection i = P.reflection k := LinearEquiv.ext fun x => by
    rw [Canon.RootDatum.reflection_apply, RootPairing.reflection_apply, hroot, hcoroot]
  rw [Canon.CartanDatum.affineSimpleReflection, RootPairing.affineReflection, h, hroot]

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- For a Cartan datum of finite type, the official affine reflection at the simple root `α_i` is
the affine simple reflection of the datum, for every integer `c`. -/
theorem affineReflection_simpleIndex (hC : C.IsFiniteType) (i : I) (c : ℤ) :
    (IsFiniteType.rootPairing ℤ hC).affineReflection (simpleIndex C i) c =
      C.toOther.affineSimpleReflection i c := by
  refine (affineSimpleReflection_eq C.toOther (IsFiniteType.rootPairing ℤ hC) ?_ ?_ c).symm
  · funext j
    rw [IsFiniteType.rootPairing_root_apply, coe_simpleIndex, toWeight_single]
    rfl
  · refine LinearMap.ext fun x => ?_
    have h := IsFiniteType.rootPairing_coroot'_intCast (R := ℤ) hC (simpleIndex C i) x
    simp only [Int.cast_id] at h
    rw [h, coe_simpleIndex, corootPairing_single_left]
    rfl

end Published2.Links.AffineReflection
