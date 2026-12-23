/-
Cochains with coefficients in a representation of a complex of modules over a group ring.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RepresentationTheory.Basic

/-!
# Cochains with coefficients in a representation

Let `C` be a chain complex of modules over the group ring `ℤ[Γ]` and `α` a representation of `Γ` on
a vector space `V`.  The additive maps `f` from `C_q` to `V` with `f (g x) = α(g) (f x)` are the
cochains of degree `q` of `C` with coefficients in `V`, with the coboundary `f ↦ f ∘ ∂`.  When `C`
is the cellular chain complex of the universal covering of a complex `K`, they are the cellular
cochains of `K` with coefficients in the flat bundle with fibre `V` given by `α`.

## Main definitions

* `EquivariantCochains.cochains α C`: the space of the additive maps `f` with
  `f (g x) = α(g) (f x)`.
* `EquivariantCochains.complex α C`: the cochain complex.
* `EquivariantCochains.basis α b v`: the basis of the cochains given by a basis `b` of `C_q` over
  the group ring and a basis `v` of `V`.
-/

open CategoryTheory

universe u v w

noncomputable section

namespace EquivariantCochains

variable {k : Type*} [CommRing k] {Γ : Type w} [Group Γ] {V : Type v} [AddCommGroup V] [Module k V]
  (α : Representation k Γ V)

section Modules

variable (C : Type*) [AddCommGroup C] [Module (MonoidAlgebra ℤ Γ) C]

/-- The additive maps `f` from a module `C` over the group ring `ℤ[Γ]` to `V` with
`f (g x) = α(g) (f x)`. -/
def cochains : Submodule k (C →+ V) where
  carrier := {f | ∀ (g : Γ) (x : C), f (MonoidAlgebra.of ℤ Γ g • x) = α g (f x)}
  add_mem' {f f'} hf hf' g x := by
    rw [AddMonoidHom.add_apply, hf g x, hf' g x, AddMonoidHom.add_apply, map_add]
  zero_mem' g x := (map_zero (α g)).symm
  smul_mem' c f hf g x := by
    rw [AddMonoidHom.smul_apply, hf g x, AddMonoidHom.smul_apply, map_smul]

end Modules

section Basis

variable {C D : Type*} [AddCommGroup C] [Module (MonoidAlgebra ℤ Γ) C] [AddCommGroup D]
  [Module (MonoidAlgebra ℤ Γ) D]

/-- The cochain `f ∘ d` for a linear map `d` of modules over the group ring. -/
def precomp (d : C →ₗ[MonoidAlgebra ℤ Γ] D) : cochains α D →ₗ[k] cochains α C where
  toFun f := ⟨f.1.comp d.toAddMonoidHom, fun g x => by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    exact (congrArg f.1 (d.map_smul _ x)).trans (f.2 g (d x))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The action of the group ring on the vector space of the representation. -/
private def action : MonoidAlgebra ℤ Γ →ₐ[ℤ] Module.End k V := MonoidAlgebra.lift ℤ _ _ α

/-- A cochain is compatible with the action of the group ring. -/
private theorem cochains.map_smul (f : cochains α C) (a : MonoidAlgebra ℤ Γ) (x : C) :
    f.1 (a • x) = action α a (f.1 x) := by
  induction a using MonoidAlgebra.induction_on with
  | of g => exact (f.2 g x).trans (by simp [action])
  | add a b ha hb => rw [add_smul, map_add, ha, hb, map_add, LinearMap.add_apply]
  | smul n a ha => rw [smul_assoc, map_zsmul, ha, map_zsmul, LinearMap.smul_apply]

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι (MonoidAlgebra ℤ Γ) C)

/-- A cochain is given by its values on a basis of the module. -/
def valuesEquiv : cochains α C ≃ₗ[k] (ι → V) where
  toFun f i := f.1 (b i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ := ⟨AddMonoidHom.mk' (fun x => ∑ i, action α (b.repr x i) (φ i)) fun x y => by
      simp [Finset.sum_add_distrib], fun g x => by
      simp [action, map_sum]⟩
  left_inv f := Subtype.ext <| AddMonoidHom.ext fun x => by
    have h : f.1 x = f.1 (∑ i, b.repr x i • b i) := by rw [b.sum_repr]
    refine Eq.trans ?_ h.symm
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (cochains.map_smul α f _ _).symm
  right_inv φ := by
    classical
    refine funext fun i => ?_
    refine (Finset.sum_eq_single i (fun j _ hj => ?_)
      fun h => absurd (Finset.mem_univ i) h).trans ?_
    · rw [b.repr_self, Finsupp.single_eq_of_ne hj, map_zero, LinearMap.zero_apply]
    · rw [b.repr_self, Finsupp.single_eq_same, map_one, Module.End.one_apply]

variable {κ : Type*} (v : Module.Basis κ k V)

/-- The basis of the cochains given by a basis `b` of the module over the group ring and a basis `v`
of the vector space: the cochain of `(i, j)` has the value `v j` at `b i` and vanishes at the other
elements of the basis. -/
def basis : Module.Basis (ι × κ) k (cochains α C) :=
  ((Pi.basis fun _ : ι => v).map (valuesEquiv α b).symm).reindex (Equiv.sigmaEquivProd ι κ)

/-- The values of the elements of the basis. -/
theorem basis_apply [DecidableEq ι] (i i' : ι) (j : κ) :
    (basis α b v (i, j)).1 (b i') = if i' = i then v j else 0 := by
  have h : (valuesEquiv α b) (basis α b v (i, j)) = Pi.single i (v j) := by
    simp [basis]
  exact (congrFun h i').trans (Pi.single_apply _ _ _)

end Basis

/-- The cochain complex of a chain complex `C` of modules over the group ring `ℤ[Γ]` with
coefficients in a representation `α` of `Γ` on `V`: in degree `q` it has the additive maps `f` from
`C_q` to `V` with `f (g x) = α(g) (f x)`, and the coboundary of `f` is `f ∘ ∂`. -/
def complex (C : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ Γ)) ℕ) :
    CochainComplex (ModuleCat.{max u v} k) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of k (cochains α (C.X q)))
    (fun q => ModuleCat.ofHom (precomp α (C.d (q + 1) q).hom)) fun q =>
      ModuleCat.hom_ext <| LinearMap.ext fun f => Subtype.ext <| AddMonoidHom.ext fun x => by
        have h : (C.d (q + 1) q).hom ((C.d (q + 2) (q + 1)).hom x) = 0 :=
          LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (C.d_comp_d (q + 2) (q + 1) q)) x
        exact (congrArg f.1 h).trans (map_zero f.1)

/-- The coboundary of a cochain. -/
theorem complex_d_apply (C : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ Γ)) ℕ) (q : ℕ)
    (f : cochains α (C.X q)) (x : C.X (q + 1)) :
    (((complex α C).d q (q + 1)).hom f : cochains α (C.X (q + 1))).1 x =
      f.1 ((C.d (q + 1) q).hom x) := by
  have h : (complex α C).d q (q + 1) = ModuleCat.ofHom (precomp α (C.d (q + 1) q).hom) :=
    CochainComplex.of_d (fun q => ModuleCat.of k (cochains α (C.X q)))
      (fun q => ModuleCat.ofHom (precomp α (C.d (q + 1) q).hom)) q
  rw [h]
  rfl

end EquivariantCochains
