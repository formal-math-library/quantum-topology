import Canon.Lemmas.FurtherNotions.MathlibLinks.CartanRootSystem
import Canon.Lemmas.RootSystem.Walls.Defs
import Canon.LinearAlgebra.RootSystem.AffineWeylGroup

/-!
# Reflections in the walls of a Cartan datum and affine reflections of a root pairing

The affine reflection `x ↦ x - (⟨x, β^∨⟩ - n) β` of a lattice of weights is defined twice in the
library: as `RootPairing.affineReflection` for the roots of a root pairing of Mathlib, and as
`QuantumGroup.CartanDatum.wallReflection` for a Cartan datum, on the lattice of weights with the
coordinates `⟨x, α_i^∨⟩`.  For the roots of the datum the two agree.

## Main results

* `Published.Links.WallReflection.wallReflection_eq_affineReflection`: for a datum of finite type
  the reflection of the second kind in a root is that of the first kind for the root pairing of the
  datum.
* `Published.Links.WallReflection.coroot'_affineReflection`: in the coordinates `⟨x, α_i^∨⟩` every
  affine reflection of a finite reduced root pairing over `ℤ` is one of the second kind.
* `Published.Links.WallReflection.exists_wallReflection_eq_affineReflection`: for any datum the
  reflection in a root is an affine reflection of a root pairing.
* `Published.Links.WallReflection.wallReflection_zero_ne_affineReflection`: the element `0` of the
  root lattice, which is no root, does not give an affine reflection.
-/

open QuantumGroup QuantumGroup.CartanDatum
open FurtherNotions FurtherNotions.QuantumGroup.CartanDatum

namespace Published.Links.WallReflection

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- If a root pairing on the weight lattice has a root and a coroot with the values of `β` and its
coroot, then `QuantumGroup.CartanDatum.wallReflection` at `β` is `RootPairing.affineReflection` at
this root. -/
theorem wallReflection_eq_affineReflection_of_root {ι N : Type*} [AddCommGroup N]
    {P : RootPairing ι ℤ (I → ℤ) N} {i : ι} {β : I → ℤ} (hr : P.root i = C.toWeight β)
    (hc : ∀ v, P.coroot' i v = C.corootPairing β v) (n : ℤ) :
    C.wallReflection β n = P.affineReflection i n := by
  funext v
  rw [wallReflection, RootPairing.affineReflection_apply, RootPairing.reflection_apply, hr, hc,
    sub_smul]
  abel

section FiniteType

variable [DecidableEq I]

/-- For a Cartan datum of finite type the reflection `QuantumGroup.CartanDatum.wallReflection` in
the hyperplane `⟨v, β^∨⟩ = n` of a root `β` is the affine reflection `RootPairing.affineReflection`
of the root pairing of the datum on the weight lattice. -/
theorem wallReflection_eq_affineReflection (hC : C.IsFiniteType) (β : C.roots) (n : ℤ) :
    C.wallReflection β n = (IsFiniteType.rootPairing ℤ hC).affineReflection β n :=
  wallReflection_eq_affineReflection_of_root
    (funext fun i => IsFiniteType.rootPairing_root_apply (R := ℤ) hC β i)
    (fun v => IsFiniteType.rootPairing_coroot'_intCast (R := ℤ) hC β v) n

/-- Every affine reflection `RootPairing.affineReflection` of a finite reduced root pairing over `ℤ`
is `QuantumGroup.CartanDatum.wallReflection` for the Cartan datum of a base, in the coordinates
`⟨x, α_j^∨⟩`: the roots of the pairing are numbered by those of the datum, and the coordinates of
`s_{β,n} x` are those that the datum gives. -/
theorem coroot'_affineReflection {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} [P.IsCrystallographic] [P.IsReduced] (b : P.Base) :
    ∃ (C : CartanDatum b.support) (e : ι ≃ C.roots), C.IsFiniteType ∧
      C.cartan = b.cartanMatrix.transpose ∧ ∀ i n x, (fun j : b.support =>
        P.coroot' j (P.affineReflection i n x)) =
          C.wallReflection (e i) n fun j => P.coroot' j x := by
  classical
  obtain ⟨C, hC, h⟩ := exists_cartan_eq_transpose_cartanMatrix b
  obtain ⟨e, he⟩ := exists_equiv_rootPairingOf b hC h
  refine ⟨C, e, hC, h, fun i n x => funext fun j => ?_⟩
  have h1 : P.coroot' j (P.root i) = C.toWeight (e i) j := by
    rw [(he i).1, IsFiniteType.rootPairingOf_root]
    exact apply_sum_smul_simpleCoroot P.toLinearMap (apply_root_coroot_of_cartan_eq h) (e i) j
  have h2 : P.coroot' i x = C.corootPairing (e i) fun j => P.coroot' j x := by
    rw [corootPairing_eq_sum_of_mem_roots C (e i).2]
    change P.toLinearMap x (P.coroot i) = _
    rw [(he i).2, IsFiniteType.rootPairingOf_coroot, map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_zsmul, zsmul_eq_mul, mul_comm]
      rfl
  rw [RootPairing.affineReflection_apply, RootPairing.reflection_apply, map_add, map_sub, map_smul,
    map_smul, h1, h2, wallReflection, Pi.sub_apply, Pi.smul_apply]
  simp only [smul_eq_mul]
  ring

end FiniteType

/-- Two elements of modules in perfect pairing whose pairing is `2`, with their opposites, form a
root pairing. -/
def rankOne {M N : Type*} [AddCommGroup M] [AddCommGroup N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {a : M} {b : N} (h : p a b = 2) : RootPairing ℤˣ ℤ M N where
  toLinearMap := p
  root := ⟨fun ε => (ε : ℤ) • a, fun ε δ e => Units.ext (by
    simpa [h] using congrArg (fun v => p v b) e)⟩
  coroot := ⟨fun ε => (ε : ℤ) • b, fun ε δ e => Units.ext (by
    simpa [h] using congrArg (p a) e)⟩
  root_coroot_two ε := by
    change p ((ε : ℤ) • a) ((ε : ℤ) • b) = 2
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [h]
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root ε δ := by
    change (δ : ℤ) • a - p ((δ : ℤ) • a) ((ε : ℤ) • b) • (ε : ℤ) • a = ((-δ : ℤˣ) : ℤ) • a
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl <;>
      simp [h, two_smul]
  reflectionPerm_coroot ε δ := by
    change (δ : ℤ) • b - p ((ε : ℤ) • a) ((δ : ℤ) • b) • (ε : ℤ) • b = ((-δ : ℤˣ) : ℤ) • b
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl <;>
      simp [h, two_smul]

/-- For every Cartan datum, not only one of finite type, the reflection
`QuantumGroup.CartanDatum.wallReflection` in a hyperplane of a root is an affine reflection
`RootPairing.affineReflection` of a root pairing on the weight lattice. -/
theorem exists_wallReflection_eq_affineReflection {β : I → ℤ} (hβ : β ∈ C.roots) :
    ∃ (P : RootPairing ℤˣ ℤ (I → ℤ) (I → ℤ)) (i : ℤˣ), P.root i = C.toWeight β ∧
      (∀ v, P.coroot' i v = C.corootPairing β v) ∧
        ∀ n, C.wallReflection β n = P.affineReflection i n := by
  classical
  have h (v : I → ℤ) : (dotProductEquiv ℤ I).toLinearMap v
      (fun i => C.corootPairing β (Pi.single i 1)) = C.corootPairing β v :=
    (corootPairing_eq_sum_of_mem_roots C hβ v).symm
  let P := rankOne (dotProductEquiv ℤ I).toLinearMap ((h _).trans (corootPairing_toWeight_self hβ))
  have hr : P.root 1 = C.toWeight β := one_smul ℤ _
  have hc (v : I → ℤ) : P.coroot' 1 v = C.corootPairing β v := by
    refine Eq.trans ?_ (h v)
    exact congrArg ((dotProductEquiv ℤ I).toLinearMap v) (one_smul ℤ _)
  exact ⟨P, 1, hr, hc, wallReflection_eq_affineReflection_of_root hr hc⟩

/-- For an element of the root lattice that is no root, `QuantumGroup.CartanDatum.wallReflection`
need not be an affine reflection `RootPairing.affineReflection`: for the element `0` it is the
identity. -/
theorem wallReflection_zero_ne_affineReflection {ι N : Type*} [AddCommGroup N]
    (P : RootPairing ι ℤ (I → ℤ) N) (i : ι) (m n : ℤ) :
    C.wallReflection 0 n ≠ P.affineReflection i m := by
  intro h
  have h0 (v : I → ℤ) : P.affineReflection i m v = v := by
    rw [← h, wallReflection]
    simp [toWeight]
  have h1 := h0 0
  have h2 := h0 (P.root i)
  rw [RootPairing.affineReflection_apply, map_zero, add_zero] at h1
  rw [RootPairing.affineReflection_apply, h1, RootPairing.reflection_apply_self, zero_add,
    neg_eq_self] at h2
  have h3 := P.root_coroot_two i
  rw [h2, map_zero] at h3
  exact two_ne_zero h3.symm

end Published.Links.WallReflection
