/-
Residual coactions: commuting coactions, restriction to stable subalgebras and images.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Construction
import Canon.Lemmas.InvariantTheory.Comodule.Reduction

/-!
# Residual coactions

Commuting coactions pass to tensor products and quotients, and a coaction restricts to a stable
subalgebra, so a coaction that commutes with a second one acts on the invariants of the second.
The image of an equivariant map is stable.

## Main results

* `RightComodule.IsAlgebraCoaction.restrict`: restriction to a stable subalgebra.
* `RightComodule.Commutes.tensor`, `RightComodule.Commutes.quotient`: commuting coactions on
  tensor products and quotients.
* `RightComodule.IsEquivariant.isStable_range`: images are stable.
-/

noncomputable section

open Coalgebra TensorProduct

namespace RightComodule

variable {k H H' A B : Type*} [Field k] [CommRing H] [Bialgebra k H] [CommRing H']
  [Bialgebra k H'] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- The image of an equivariant map is stable. -/
theorem IsEquivariant.isStable_range {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] {P : RightComodule k H M} {Q : RightComodule k H N} {f : M →ₗ[k] N}
    (hf : P.IsEquivariant Q f) : Q.IsStable (LinearMap.range f) := by
  rintro _ ⟨m, rfl⟩
  refine ⟨f.rangeRestrict.rTensor H (P.coact m), ?_⟩
  rw [← LinearMap.rTensor_comp_apply, ← hf.apply]
  rfl

/-- Commuting is symmetric. -/
theorem Commutes.symm {P : RightComodule k H A} {Q : RightComodule k H' A} (h : P.Commutes Q) :
    Q.Commutes P := fun a ↦ by
  have e : ∀ z : (A ⊗[k] H') ⊗[k] H, TensorProduct.rightComm k A H H'
      (TensorProduct.rightComm k A H' H z) = z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x c =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
      | tmul u v => simp
  rw [h a, e]

/-- Every coaction commutes with the trivial one. -/
theorem commutes_trivialAlgebra (P : RightComodule k H A) :
    P.Commutes (trivialAlgebra k H' A) := fun a ↦ by
  simp only [trivialAlgebra_coact, LinearMap.rTensor_tmul]
  induction P.coact a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
  | tmul x c => simp

/-- Equivariant images of commuting coactions commute. -/
theorem Commutes.apply_of_isEquivariant {P : RightComodule k H A} {Q : RightComodule k H' A}
    (h : P.Commutes Q) {P' : RightComodule k H B} {Q' : RightComodule k H' B} {f : A →ₗ[k] B}
    (hP : P.IsEquivariant P' f) (hQ : Q.IsEquivariant Q' f) (a : A) :
    P'.coact.rTensor H' (Q'.coact (f a)) =
      TensorProduct.rightComm k B H' H (Q'.coact.rTensor H (P'.coact (f a))) := by
  have e₁ : ∀ z : (A ⊗[k] H') ⊗[k] H, TensorProduct.rightComm k B H' H
      ((f.rTensor H').rTensor H z) =
        (f.rTensor H).rTensor H' (TensorProduct.rightComm k A H' H z) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x c =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
      | tmul u v => simp
  rw [← hQ.apply, ← hP.apply, ← LinearMap.rTensor_comp_apply, ← hP, ← LinearMap.rTensor_comp_apply,
    ← hQ, LinearMap.rTensor_comp_apply, LinearMap.rTensor_comp_apply, e₁, h a]

/-- Commuting coactions pass to the quotient by an ideal stable under both. -/
theorem Commutes.quotient {P : RightComodule k H A} {Q : RightComodule k H' A}
    (h : P.Commutes Q) (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction) (I : Ideal A)
    (hI : P.IsStable (I.restrictScalars k)) (hI' : Q.IsStable (I.restrictScalars k)) :
    (hP.quotient I hI).Commutes (hQ.quotient I hI') := fun x ↦ by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact h.apply_of_isEquivariant (hP.isEquivariant_mk I hI) (hQ.isEquivariant_mk I hI') a

/-- Diagonal coactions of commuting coactions commute. -/
theorem Commutes.tensor {P : RightComodule k H A} {Q : RightComodule k H' A}
    {P' : RightComodule k H B} {Q' : RightComodule k H' B} (h : P.Commutes Q)
    (h' : P'.Commutes Q') (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction)
    (hP' : P'.IsAlgebraCoaction) (hQ' : Q'.IsAlgebraCoaction) :
    (hP.tensor hP').Commutes (hQ.tensor hQ') := by
  intro z
  have hl := h.apply_of_isEquivariant (hP.isEquivariant_includeLeft hP')
    (hQ.isEquivariant_includeLeft hQ')
  have hr := h'.apply_of_isEquivariant (hP.isEquivariant_includeRight hP')
    (hQ.isEquivariant_includeRight hQ')
  let f₁ : A ⊗[k] B →ₐ[k] ((A ⊗[k] B) ⊗[k] H) ⊗[k] H' :=
    (Algebra.TensorProduct.map (hP.isAlgebraCoaction_tensor hP').algHom (AlgHom.id k H')).comp
      (hQ.isAlgebraCoaction_tensor hQ').algHom
  let f₂ : A ⊗[k] B →ₐ[k] ((A ⊗[k] B) ⊗[k] H') ⊗[k] H :=
    (Algebra.TensorProduct.map (hQ.isAlgebraCoaction_tensor hQ').algHom (AlgHom.id k H)).comp
      (hP.isAlgebraCoaction_tensor hP').algHom
  let e : ((A ⊗[k] B) ⊗[k] H') ⊗[k] H ≃ₐ[k] ((A ⊗[k] B) ⊗[k] H) ⊗[k] H' :=
    ((Algebra.TensorProduct.assoc k k k (A ⊗[k] B) H' H).trans
      (Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.comm k H' H))).trans
      (Algebra.TensorProduct.assoc k k k (A ⊗[k] B) H H').symm
  have he : ∀ u, TensorProduct.rightComm k (A ⊗[k] B) H' H u = e u := fun u ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x c =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
      | tmul u v => simp [e]
  show f₁ z = TensorProduct.rightComm k (A ⊗[k] B) H' H (f₂ z)
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [he, ← mul_one a, ← one_mul b, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, map_mul,
      map_mul]
    exact congrArg₂ (· * ·) ((hl a).trans (he _)) ((hr b).trans (he _))

namespace IsAlgebraCoaction

variable {P : RightComodule k H A}

set_option synthInstance.maxHeartbeats 40000 in
-- the search for the classes of maps between triple tensor products is long
/-- The coaction on a stable subalgebra. -/
def restrict (hP : P.IsAlgebraCoaction) (S : Subalgebra k A)
    (hS : P.IsStable (Subalgebra.toSubmodule S)) : RightComodule k H S :=
  let j : S ⊗[k] H →ₐ[k] A ⊗[k] H := Algebra.TensorProduct.map S.val (AlgHom.id k H)
  have hj : Function.Injective j :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  let ρ : S →ₐ[k] S ⊗[k] H :=
    ((AlgEquiv.ofInjective j hj).symm : j.range →ₐ[k] S ⊗[k] H).comp
      ((hP.algHom.comp S.val).codRestrict j.range fun s ↦ hS s s.2)
  have hρ : ∀ s, j (ρ s) = P.coact s := fun s ↦
    congrArg Subtype.val ((AlgEquiv.ofInjective j hj).apply_symm_apply _)
  have hj3 : Function.Injective (S.val.toLinearMap.rTensor (H ⊗[k] H)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  ofAlgHom ρ
    (LinearMap.ext fun s ↦ hj3 <| by
      have h := P.assoc_rTensor_coact (s : A)
      rw [← hρ s] at h
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      have key : ∀ z : (S ⊗[k] H) ⊗[k] H,
          S.val.toLinearMap.rTensor (H ⊗[k] H) (TensorProduct.assoc k S H H z) =
            TensorProduct.assoc k A H H ((S.val.toLinearMap.rTensor H).rTensor H z) := fun z ↦ by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x c =>
          induction x using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
          | tmul u v => simp
      refine (key _).trans (Eq.trans ?_ (h.trans ?_))
      · show _ = TensorProduct.assoc k A H H (P.coact.rTensor H (S.val.toLinearMap.rTensor H (ρ s)))
        rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply,
          show P.coact ∘ₗ S.val.toLinearMap = j.toLinearMap ∘ₗ ρ.toLinearMap from
            LinearMap.ext fun t ↦ (hρ t).symm]
        rfl
      · show LinearMap.lTensor A _ (S.val.toLinearMap.rTensor H (ρ s)) = _
        rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
          ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
        rfl)
    (LinearMap.ext fun s ↦ Subtype.ext <| by
      have h := P.rid_lTensor_counit_coact (s : A)
      rw [← hρ s] at h
      refine Eq.trans ?_ h
      show S.val.toLinearMap (TensorProduct.rid k S _) = TensorProduct.rid k A
        (LinearMap.lTensor A counit (S.val.toLinearMap.rTensor H (ρ s)))
      rw [rid_lTensor_rTensor]
      rfl)

/-- The restricted coaction is an algebra map. -/
theorem isAlgebraCoaction_restrict (hP : P.IsAlgebraCoaction) (S : Subalgebra k A)
    (hS : P.IsStable (Subalgebra.toSubmodule S)) : (hP.restrict S hS).IsAlgebraCoaction :=
  isAlgebraCoaction_ofAlgHom _ _

/-- The inclusion of a stable subalgebra is equivariant. -/
theorem isEquivariant_val (hP : P.IsAlgebraCoaction) (S : Subalgebra k A)
    (hS : P.IsStable (Subalgebra.toSubmodule S)) :
    (hP.restrict S hS).IsEquivariant P S.val.toLinearMap :=
  LinearMap.ext fun _ ↦ congrArg Subtype.val
    ((AlgEquiv.ofInjective (Algebra.TensorProduct.map S.val (AlgHom.id k H))
      (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective)).apply_symm_apply
      _)

end IsAlgebraCoaction

end RightComodule
