import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.Links.Proofs.QuantumGroup.Basic
import Canon.Lemmas.QuantumGroup.AntipodeCopInverse
import Canon.Lemmas.QuantumGroup.HopfAlgebra

/-!
# The Hopf algebra structure of the quantum group of a root datum

The quantum groups `Canon.QuantumGroup R q` and `QuantumGroup.Uq k q (latticeDatum R)` of a root
datum `R` are isomorphic as Hopf algebras, by the isomorphism that matches the generators.  So the
comultiplication `Canon.QuantumGroup.comulHom`, the counit `Canon.QuantumGroup.counitHom` and the
antipode `Canon.QuantumGroup.antipodeHom` are those of `QuantumGroup.Uq.hopfAlgebra`, where
`Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i` and `S E_i = -E_i K_i⁻¹`.

In the other convention, `QuantumGroup.Uq.bialgebraCop` and `QuantumGroup.Uq.antipodeCop`, the
coproduct is `Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i` and the antipode `S E_i = -K_i⁻¹ E_i`: it has the
opposite comultiplication, the same counit and the inverse antipode.

## Main results

* `Published.Links.QuantumGroup.bialgEquiv`: the isomorphism of Hopf algebras.
* `Published.Links.QuantumGroup.map_comulHom`, `Published.Links.QuantumGroup.counit_equiv`,
  `Published.Links.QuantumGroup.equiv_antipodeHom`: the three structure maps agree.
* `Published.Links.QuantumGroup.bialgebraCop_comul_equiv`,
  `Published.Links.QuantumGroup.bialgebraCop_counit_equiv`,
  `Published.Links.QuantumGroup.antipodeCop_equiv_antipodeHom`,
  `Published.Links.QuantumGroup.antipodeHom_symm_antipodeCop`: the other convention.
-/

noncomputable section

open scoped TensorProduct

namespace Published.Links.QuantumGroup

open _root_.QuantumGroup

section Antipode

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- The antipode for the opposite coproduct undoes the antipode of `U_q(𝔤)`. -/
theorem antipodeCop_antipode (x : Uq k q R) :
    Uq.antipodeCop k q R (HopfAlgebra.antipode k x) = x := by
  have h : (AlgHom.op (Uq.antipodeOp k q R)).comp (Uq.antipode k q R) =
      (AlgEquiv.opOp k (Uq k q R)).toAlgHom := by
    apply Uq.hom_ext <;> intro <;> apply MulOpposite.unop_injective <;>
      apply MulOpposite.unop_injective
    · simp [← mul_assoc]
    · simp [mul_assoc]
    · simp
  exact congrArg (fun y => MulOpposite.unop (MulOpposite.unop y)) (DFunLike.congr_fun h x)

end Antipode

variable {I : Type*} {D : Canon.CartanDatum I} {X : Type*} [AddCommGroup X]
  (R : Canon.RootDatum D X) {k : Type*} [Field k] (q : kˣ)

/-- **The two quantum groups of a root datum are isomorphic Hopf algebras**, by the isomorphism
that matches the generators. -/
def bialgEquiv : Canon.QuantumGroup R q ≃ₐc[k] Uq k q (latticeDatum R) :=
  BialgEquiv.ofAlgEquiv (equiv R q)
    (Canon.QuantumGroup.algHom_ext (fun i => by simp [Uq.counit_apply])
      (fun i => by simp [Uq.counit_apply]) fun γ => by simp [Uq.counit_apply])
    (Canon.QuantumGroup.algHom_ext
      (fun i => by simp [Uq.comul_apply, Canon.QuantumGroup.Ki_eq])
      (fun i => by simp [Uq.comul_apply]) fun γ => by simp [Uq.comul_apply])

/-- The isomorphism of Hopf algebras is the isomorphism that matches the generators. -/
@[simp]
theorem bialgEquiv_apply (x : Canon.QuantumGroup R q) : bialgEquiv R q x = equiv R q x := rfl

/-- **The comultiplications agree**: `Canon.QuantumGroup.comulHom` is the comultiplication of the
Hopf algebra `QuantumGroup.Uq`. -/
theorem map_comulHom (x : Canon.QuantumGroup R q) :
    Algebra.TensorProduct.map (equiv R q).toAlgHom (equiv R q).toAlgHom
        (Canon.QuantumGroup.comulHom R q x) =
      Coalgebra.comul (R := k) (equiv R q x) :=
  CoalgHomClass.map_comp_comul_apply (bialgEquiv R q) x

/-- **The counits agree**: `Canon.QuantumGroup.counitHom` is the counit of the Hopf algebra
`QuantumGroup.Uq`. -/
theorem counit_equiv (x : Canon.QuantumGroup R q) :
    Coalgebra.counit (R := k) (equiv R q x) = Canon.QuantumGroup.counitHom R q x :=
  CoalgHomClass.counit_comp_apply (bialgEquiv R q) x

/-- **The antipodes agree**: `Canon.QuantumGroup.antipodeHom` is the antipode of the Hopf algebra
`QuantumGroup.Uq`. -/
theorem equiv_antipodeHom (x : Canon.QuantumGroup R q) :
    equiv R q (Canon.QuantumGroup.antipodeHom R q x).unop =
      HopfAlgebra.antipode k (equiv R q x) :=
  Hopf.bialgHom_antipode (bialgEquiv R q).toBialgHom x

/-- The comultiplication of `QuantumGroup.Uq.bialgebraCop` is the opposite of
`Canon.QuantumGroup.comulHom`. -/
theorem bialgebraCop_comul_equiv (x : Canon.QuantumGroup R q) :
    (Uq.bialgebraCop k q (latticeDatum R)).comul (equiv R q x) =
      Algebra.TensorProduct.map (equiv R q).toAlgHom (equiv R q).toAlgHom
        (Algebra.TensorProduct.comm k _ _ (Canon.QuantumGroup.comulHom R q x)) := by
  have h (t : Canon.QuantumGroup R q ⊗[k] Canon.QuantumGroup R q) :
      Algebra.TensorProduct.map (equiv R q).toAlgHom (equiv R q).toAlgHom
          (Algebra.TensorProduct.comm k _ _ t) =
        Algebra.TensorProduct.comm k _ _
          (Algebra.TensorProduct.map (equiv R q).toAlgHom (equiv R q).toAlgHom t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [h, map_comulHom]
  exact DFunLike.congr_fun Uq.comulOp_eq _

/-- The counit of `QuantumGroup.Uq.bialgebraCop` is `Canon.QuantumGroup.counitHom`. -/
theorem bialgebraCop_counit_equiv (x : Canon.QuantumGroup R q) :
    (Uq.bialgebraCop k q (latticeDatum R)).counit (equiv R q x) =
      Canon.QuantumGroup.counitHom R q x :=
  counit_equiv R q x

/-- The antipode `QuantumGroup.Uq.antipodeCop` undoes `Canon.QuantumGroup.antipodeHom`. -/
theorem antipodeCop_equiv_antipodeHom (x : Canon.QuantumGroup R q) :
    Uq.antipodeCop k q (latticeDatum R) (equiv R q (Canon.QuantumGroup.antipodeHom R q x).unop) =
      equiv R q x := by
  rw [equiv_antipodeHom, antipodeCop_antipode]

/-- `Canon.QuantumGroup.antipodeHom` undoes the antipode `QuantumGroup.Uq.antipodeCop`. -/
theorem antipodeHom_symm_antipodeCop (x : Canon.QuantumGroup R q) :
    (Canon.QuantumGroup.antipodeHom R q
      ((equiv R q).symm (Uq.antipodeCop k q (latticeDatum R) (equiv R q x)))).unop = x := by
  apply (equiv R q).injective
  rw [equiv_antipodeHom, AlgEquiv.apply_symm_apply, Uq.antipode_antipodeCop]

end Published.Links.QuantumGroup
