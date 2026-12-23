import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiBraiding
import Canon.QuantumGroup.LusztigRepRibbon

/-!
# The arcs on the other side in the representations of a quantum group

In the ribbon category of the quantum group the evaluation `X ⊗ X* → k` is `v ⊗ f ↦ f (g v)` and
the coevaluation `k → X* ⊗ X` is the element of `g⁻¹`, where `g` is the pivotal operator.

## Main results

* `FloerLinks.Webster.laurentRibbon_twist_eq`: the twist is that of the pivotal structure.
* `FloerLinks.Webster.evaluation_braiding_twist`: the evaluation on the other side.
* `FloerLinks.Webster.dualTensorHom_coevaluation_pivot`: the coevaluation on the other side.
-/

universe u

open CategoryTheory MonoidalCategory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

open QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

section Laurent

variable {q : ℤ[T;T⁻¹]ˣ} (D : RibbonDatum G ℤ[T;T⁻¹] q)
  (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)

/-- The twist of the ribbon category over the Laurent polynomials is that of the pivotal
structure of the data. -/
theorem laurentRibbon_twist_eq :
    letI : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
    (D.laurentRibbon hD).twist = FreeLusztigRep.twist D.parity D.parity_root := by
  let _ : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
  have hc : FreeLusztigRep.IsRMatrixBraiding D :=
    (D.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent hD).exists.choose_spec.1
  have ht : FreeLusztigRep.IsRibbonTwist D (D.laurentRibbon hD).twist :=
    (D.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent hD).exists.choose_spec.2
  exact FreeLusztigRep.natIso_eq_of_isDomain RibbonDatum.laurentPolynomial_two_ne_zero
    (D.pow_ne_one_of_qRoot_eq_T hD) _ _
    (fun x => (((-1) ^ (D.parity x).val * D.bicharacter x (x + G.twoRho) : ℤ[T;T⁻¹]ˣ) :
      ℤ[T;T⁻¹]))
    ht.2 fun X => (FreeLusztigRep.isDrinfeldTwist_twist D).isTwistAt hc X

end Laurent

variable {k : Type u} [CommRing k] {q : kˣ} [BraidedCategory (FreeLusztigRep G k q)]
  (D : RibbonDatum G k q)

/-- Twist, braiding and evaluation pair `v ⊗ f` to the value of `f` at the pivotal image of
`v`. -/
theorem evaluation_braiding_twist (X : FreeLusztigRep G k q) (v : X.obj.V)
    (f : Module.Dual k X.obj.V) :
    (ε_ X (Xᘁ : FreeLusztigRep G k q)).hom.1 ((β_ X (Xᘁ : FreeLusztigRep G k q)).hom.hom.1
      (((FreeLusztigRep.twist D.parity D.parity_root).hom.app X).hom.1 v ⊗ₜ[k] f)) =
      f (X.obj.pivot D.parity v) := by
  rw [← FreeLusztigRep.drinfeldMorphism_apply X _ f]
  have h : (TensorCat.drinfeldMorphism X).hom.1
      (((FreeLusztigRep.twist D.parity D.parity_root).hom.app X).hom.1 v) =
      (FreeLusztigRep.pivotalIso D.parity D.parity_root X).hom.hom.1 v :=
    congrArg (fun g : X ⟶ ((Xᘁ : FreeLusztigRep G k q)ᘁ : FreeLusztigRep G k q) => g.hom.1 v)
      (FreeLusztigRep.twist_hom_app_comp_drinfeldMorphism D.parity D.parity_root X)
  rw [h]
  exact FreeLusztigRep.pivotalIso_hom_apply D.parity D.parity_root X v f

/-- Coevaluation, inverse braiding and inverse twist give the element of `X* ⊗ X` of the inverse
of the pivotal operator. -/
theorem dualTensorHom_coevaluation_pivot (X : FreeLusztigRep G k q) (v : X.obj.V) :
    dualTensorHom k X.obj.V X.obj.V
      (((Xᘁ : FreeLusztigRep G k q) ◁
          (FreeLusztigRep.twist D.parity D.parity_root).inv.app X).hom.1
        ((β_ (Xᘁ : FreeLusztigRep G k q) X).inv.hom.1
          ((η_ X (Xᘁ : FreeLusztigRep G k q)).hom.1 (1 : k))))
      (X.obj.pivot D.parity v) = v := by
  let θ := FreeLusztigRep.twist (k := k) (q := q) D.parity D.parity_root
  let X' : FreeLusztigRep G k q := Xᘁ
  let ti : X.obj.V →ₗ[k] X.obj.V := (θ.inv.app X).hom.1
  let th : X.obj.V →ₗ[k] X.obj.V := (θ.hom.app X).hom.1
  let ev : X.obj.V ⊗[k] Module.Dual k X.obj.V →ₗ[k] k := ((β_ X X').hom ≫ ε_ X X').hom.1
  let z : Module.Dual k X.obj.V ⊗[k] X.obj.V := (η_ X X' ≫ (β_ X' X).inv).hom.1 (1 : k)
  have hev : ∀ (u : X.obj.V) (f : Module.Dual k X.obj.V),
      ev (u ⊗ₜ[k] f) = f (X.obj.pivot D.parity (ti u)) := fun u f => by
    have h : th (ti u) = u := congrArg (fun g : X ⟶ X => g.hom.1 u) (θ.inv_hom_id_app X)
    refine Eq.trans ?_ (evaluation_braiding_twist D X (ti u) f)
    show ev (u ⊗ₜ[k] f) = ev (th (ti u) ⊗ₜ[k] f)
    rw [h]
  let P := BraidedCategory.exactPairing_swap X X'
  have hzig : TensorProduct.lid k X.obj.V (LinearMap.rTensor X.obj.V ev
      ((TensorProduct.assoc k X.obj.V (Module.Dual k X.obj.V) X.obj.V).symm
        (th v ⊗ₜ[k] z))) = th v := by
    refine (congrArg (TensorProduct.lid k X.obj.V)
      (congrArg (fun g : X ⊗ 𝟙_ (FreeLusztigRep G k q) ⟶ 𝟙_ (FreeLusztigRep G k q) ⊗ X =>
        g.hom.1 (th v ⊗ₜ[k] (1 : k))) P.coevaluation_evaluation')).trans ?_
    show TensorProduct.lid k X.obj.V ((TensorProduct.lid k X.obj.V).symm
      (TensorProduct.rid k X.obj.V (th v ⊗ₜ[k] (1 : k)))) = th v
    simp
  have hexp : ∀ t : Module.Dual k X.obj.V ⊗[k] X.obj.V,
      TensorProduct.lid k X.obj.V (LinearMap.rTensor X.obj.V ev
        ((TensorProduct.assoc k X.obj.V (Module.Dual k X.obj.V) X.obj.V).symm
          (th v ⊗ₜ[k] t))) = dualTensorHom k X.obj.V X.obj.V t (X.obj.pivot D.parity v) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp [TensorProduct.tmul_add, hs, ht]
    | tmul f u =>
      have h : ti (th v) = v := congrArg (fun g : X ⟶ X => g.hom.1 v) (θ.hom_inv_id_app X)
      simp [hev, h]
  have hwhisk : ∀ t : Module.Dual k X.obj.V ⊗[k] X.obj.V,
      dualTensorHom k X.obj.V X.obj.V (LinearMap.lTensor (Module.Dual k X.obj.V) ti t) =
        ti ∘ₗ dualTensorHom k X.obj.V X.obj.V t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, LinearMap.comp_add]
    | tmul f u =>
      refine LinearMap.ext fun x => ?_
      show f x • ti u = ti (f x • u)
      rw [map_smul]
  show dualTensorHom k X.obj.V X.obj.V (LinearMap.lTensor (Module.Dual k X.obj.V) ti z) _ = v
  rw [hwhisk, LinearMap.comp_apply, ← hexp z, hzig]
  exact congrArg (fun g : X ⟶ X => g.hom.1 v) (θ.hom_inv_id_app X)

end FloerLinks.Webster

end
