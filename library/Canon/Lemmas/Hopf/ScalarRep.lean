/-
Representations of bialgebras that act by scalars or through the counit: tensor products, duals
and the characters of a group algebra.
-/
import Canon.RingTheory.HopfAlgebra.Reconstruction
import Canon.RingTheory.HopfAlgebra.Ribbon.Star
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Representations acting by scalars

An element `a` of a bialgebra `H` over `k` acts by a scalar `c` in a representation `ρ` when
`ρ a = c • 1`. This file collects what the tests of representations of tensor products of Hopf
algebras need about such elements.

* `Bialgebra.tensorRep_eq_smul_one`: a group-like element that acts by `c` and by `d` acts by
  `c * d` in the tensor product of the two representations.
* `Bialgebra.tensorRep_of_counit_right`, `Bialgebra.tensorRep_of_counit_left`: if one of two
  representations acts through the counit, their tensor product acts by the other one on its
  own factor and by the identity on the other factor.
* `HopfAlgebra.dualRep_eq_smul_one`: if the antipode of `a` acts by `c`, then `a` acts by `c` in
  the contragredient representation.
* `PiTensorProduct.map_smul_one`: the tensor product of the scalar endomorphisms `c i` of a
  finite family of modules is the scalar endomorphism `∏ i, c i`.
* `MonoidAlgebra.unitsCharRep φ`: the representation of the group algebra `k[G]` on `k` of a
  homomorphism `φ : G →* kˣ`, in which `g` acts by `φ g`; in its contragredient `g` acts by
  `(φ g)⁻¹`.
-/

open TensorProduct Coalgebra

namespace Bialgebra

variable {k H X Y : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H] [AddCommMonoid X]
  [Module k X] [AddCommMonoid Y] [Module k Y]

/-- A group-like element that acts by the scalar `c` in `ρ` and by the scalar `d` in `σ` acts by
`c * d` in the tensor product of the two representations. -/
theorem tensorRep_eq_smul_one (ρ : H →ₐ[k] Module.End k X) (σ : H →ₐ[k] Module.End k Y) {a : H}
    (ha : comul (R := k) a = a ⊗ₜ a) {c d : k} (hρ : ρ a = c • 1) (hσ : σ a = d • 1) :
    tensorRep ρ σ a = (c * d) • 1 := by
  apply TensorProduct.ext'
  intro x y
  simp only [tensorRep, AlgHom.coe_comp, Function.comp_apply, comulAlgHom_apply, ha,
    Algebra.TensorProduct.map_tmul, hρ, hσ, Module.endTensorEndAlgHom_apply,
    AlgebraTensorModule.map_tmul, LinearMap.smul_apply, Module.End.one_apply]
  rw [smul_tmul_smul]

/-- The comultiplication of an element as a finite sum of pure tensors. -/
private theorem exists_comul_eq_sum (a : H) :
    ∃ (s : Finset (H × H)) (l r : H × H → H), comul (R := k) a = ∑ i ∈ s, l i ⊗ₜ r i :=
  let ⟨s, hs⟩ := TensorProduct.exists_finset (comul (R := k) a)
  ⟨s, Prod.fst, Prod.snd, hs⟩

/-- If the second representation acts through the counit, the tensor product of two
representations acts by the first representation on the first factor. -/
theorem tensorRep_of_counit_right (ρ : H →ₐ[k] Module.End k X) (σ : H →ₐ[k] Module.End k Y)
    (hσ : ∀ a, σ a = counit (R := k) a • 1) (a : H) :
    tensorRep ρ σ a = _root_.TensorProduct.map (ρ a) LinearMap.id := by
  obtain ⟨s, l, r, h⟩ := exists_comul_eq_sum (k := k) a
  have key : ∑ i ∈ s, counit (R := k) (r i) • l i = a := by
    simpa [h] using congrArg (_root_.TensorProduct.rid k H)
      (Coalgebra.lTensor_counit_comul (R := k) a)
  have hρa : ∑ i ∈ s, counit (R := k) (r i) • ρ (l i) = ρ a := by
    rw [← key, map_sum]
    simp only [map_smul]
  apply TensorProduct.ext'
  intro x y
  simp only [tensorRep, AlgHom.coe_comp, Function.comp_apply, comulAlgHom_apply, h,
    map_sum, Algebra.TensorProduct.map_tmul, hσ, Module.endTensorEndAlgHom_apply,
    LinearMap.sum_apply, AlgebraTensorModule.map_tmul, LinearMap.smul_apply,
    Module.End.one_apply, _root_.TensorProduct.map_tmul, LinearMap.id_apply]
  rw [← hρa]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_tmul, smul_tmul]

/-- If the first representation acts through the counit, the tensor product of two
representations acts by the second representation on the second factor. -/
theorem tensorRep_of_counit_left (ρ : H →ₐ[k] Module.End k X) (σ : H →ₐ[k] Module.End k Y)
    (hρ : ∀ a, ρ a = counit (R := k) a • 1) (a : H) :
    tensorRep ρ σ a = _root_.TensorProduct.map LinearMap.id (σ a) := by
  obtain ⟨s, l, r, h⟩ := exists_comul_eq_sum (k := k) a
  have key : ∑ i ∈ s, counit (R := k) (l i) • r i = a := by
    simpa [h] using congrArg (_root_.TensorProduct.lid k H)
      (Coalgebra.rTensor_counit_comul (R := k) a)
  have hσa : ∑ i ∈ s, counit (R := k) (l i) • σ (r i) = σ a := by
    rw [← key, map_sum]
    simp only [map_smul]
  apply TensorProduct.ext'
  intro x y
  simp only [tensorRep, AlgHom.coe_comp, Function.comp_apply, comulAlgHom_apply, h,
    map_sum, Algebra.TensorProduct.map_tmul, hρ, Module.endTensorEndAlgHom_apply,
    LinearMap.sum_apply, AlgebraTensorModule.map_tmul, LinearMap.smul_apply,
    Module.End.one_apply, _root_.TensorProduct.map_tmul, LinearMap.id_apply]
  rw [← hσa]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, tmul_sum, smul_tmul]

end Bialgebra

namespace HopfAlgebra

variable {k H V : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]

/-- If the antipode of `a` acts by the scalar `c`, then `a` acts by `c` in the contragredient
representation. -/
theorem dualRep_eq_smul_one (τ : H →ₐ[k] Module.End k V) {a : H} {c : k}
    (h : τ (antipode k a) = c • 1) : dualRep τ a = c • 1 := by
  change Module.Dual.transpose (R := k) (τ (antipode k a)) = c • 1
  rw [h]
  ext φ v
  simp [Module.Dual.transpose_apply]

end HopfAlgebra

namespace PiTensorProduct

variable {k ι : Type*} [CommSemiring k] [Fintype ι] {s : ι → Type*} [∀ i, AddCommMonoid (s i)]
  [∀ i, Module k (s i)]

/-- The tensor product of the scalar endomorphisms `c i` of a finite family of modules is the
scalar endomorphism `∏ i, c i`. -/
theorem map_smul_one (c : ι → k) :
    PiTensorProduct.map (fun i => c i • (1 : Module.End k (s i))) = (∏ i, c i) • 1 := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro m
  simp [map_tprod, MultilinearMap.map_smul_univ]

end PiTensorProduct

namespace MonoidAlgebra

variable {k G : Type*} [CommRing k] [Group G]

/-- The representation of the group algebra `k[G]` on `k` of a homomorphism `φ : G →* kˣ`: the
element `g` acts by the scalar `φ g`. -/
noncomputable def unitsCharRep (φ : G →* kˣ) : MonoidAlgebra k G →ₐ[k] Module.End k k :=
  (Algebra.ofId k (Module.End k k)).comp (lift k k G ((Units.coeHom k).comp φ))

/-- In the representation of `φ`, the element `g` acts by `φ g`. -/
theorem unitsCharRep_of (φ : G →* kˣ) (g : G) :
    unitsCharRep φ (of k G g) = (φ g : k) • 1 := by
  simp [unitsCharRep, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]

/-- In the contragredient of the representation of `φ`, the element `g` acts by `(φ g)⁻¹`. -/
theorem dualRep_unitsCharRep_of (φ : G →* kˣ) (g : G) :
    HopfAlgebra.dualRep (unitsCharRep φ) (of k G g) = ((φ g)⁻¹ : kˣ) • 1 := by
  apply HopfAlgebra.dualRep_eq_smul_one
  have h : HopfAlgebra.antipode k (of k G g) = of k G g⁻¹ := by
    simp [of_apply, antipode_single]
  rw [h, unitsCharRep_of, map_inv]

/-- The elements of the group are group-like in the group algebra. -/
theorem comul_of (g : G) : comul (R := k) (of k G g) = of k G g ⊗ₜ of k G g := by
  simp [of_apply]

/-- The counit of the group algebra is `1` on the elements of the group. -/
theorem counit_of (g : G) : counit (R := k) (of k G g) = 1 := by
  simp [of_apply]

end MonoidAlgebra
