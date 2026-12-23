/-
First consequences of the laws of classes in `K̄₁` of linear equivalences between based modules.
-/
import Canon.Lemmas.KTheory.BasedClass

/-!
# Classes of linear equivalences in `K̄₁`: first consequences

* `BasedModule.reducedClass_refl`, `BasedModule.reducedClass_symm`: identity and inverse.
* `BasedModule.reducedClass_of_isEmpty`: the class is trivial on modules of rank zero.
* `BasedModule.reducedClass_reindex`: the class does not depend on the indexing of the bases.
* `BasedModule.reducedClass_prodCongr_refl`: the class of `P × id`.
-/

universe u v

open AlgebraicKTheory

namespace AlgebraicKTheory

/-- The structure of a commutative group on `K̄₁` of a ring, by the Whitehead lemma. -/
@[reducible] noncomputable def ReducedK₁.commGroup (R : Type u) [Ring R] :
    CommGroup (ReducedK₁ R) :=
  { (inferInstance : Group (ReducedK₁ R)) with mul_comm := ReducedK₁.mul_comm }

end AlgebraicKTheory

namespace BasedModule

variable {R : Type u} [Ring R]
variable {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι''] {X Y Z : Type v}
    [AddCommGroup X] [Module Rᵐᵒᵖ X] [AddCommGroup Y] [Module Rᵐᵒᵖ Y]
    [AddCommGroup Z] [Module Rᵐᵒᵖ Z]

/-- The class of the identity in one basis is trivial. -/
theorem reducedClass_refl (b : Module.Basis ι Rᵐᵒᵖ X) :
    reducedClass b b (LinearEquiv.refl Rᵐᵒᵖ X) = 1 :=
  reducedClass_eq_one_of_forall b b _ (Equiv.refl ι) fun _ => rfl

/-- The class of the inverse is the inverse of the class. -/
theorem reducedClass_symm (b : Module.Basis ι Rᵐᵒᵖ X) (c : Module.Basis ι' Rᵐᵒᵖ Y)
    (e : X ≃ₗ[Rᵐᵒᵖ] Y) (h : Fintype.card ι = Fintype.card ι') :
    reducedClass c b e.symm = (reducedClass b c e)⁻¹ := by
  have h1 := reducedClass_trans b c b e e.symm h h.symm
  rw [LinearEquiv.self_trans_symm, reducedClass_refl] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

/-- The class of a linear equivalence between modules with empty bases is trivial. -/
theorem reducedClass_of_isEmpty [IsEmpty ι] [IsEmpty ι'] (b : Module.Basis ι Rᵐᵒᵖ X)
    (c : Module.Basis ι' Rᵐᵒᵖ Y) (e : X ≃ₗ[Rᵐᵒᵖ] Y) : reducedClass b c e = 1 :=
  reducedClass_eq_one_of_forall b c e (Equiv.equivOfIsEmpty ι ι') fun i => isEmptyElim i

/-- The class of a linear equivalence does not depend on the indexing of the bases. -/
theorem reducedClass_reindex {κ κ' : Type} [Fintype κ] [Fintype κ'] (b : Module.Basis ι Rᵐᵒᵖ X)
    (c : Module.Basis ι' Rᵐᵒᵖ Y) (e : X ≃ₗ[Rᵐᵒᵖ] Y) (σ : ι ≃ κ) (τ : ι' ≃ κ')
    (h : Fintype.card ι = Fintype.card ι') :
    reducedClass (b.reindex σ) (c.reindex τ) e = reducedClass b c e := by
  have hσ : Fintype.card κ = Fintype.card ι := Fintype.card_congr σ.symm
  have hτ : Fintype.card ι' = Fintype.card κ' := Fintype.card_congr τ
  have h1 : reducedClass (b.reindex σ) b (LinearEquiv.refl Rᵐᵒᵖ X) = 1 :=
    reducedClass_eq_one_of_forall _ _ _ σ.symm fun i => by
      simp only [Module.Basis.reindex_apply, LinearEquiv.refl_apply]
  have h2 : reducedClass c (c.reindex τ) (LinearEquiv.refl Rᵐᵒᵖ Y) = 1 :=
    reducedClass_eq_one_of_forall _ _ _ τ fun i => by
      simp only [Module.Basis.reindex_apply, LinearEquiv.refl_apply, Equiv.symm_apply_apply]
  have h3 := reducedClass_trans (b.reindex σ) b (c.reindex τ) (LinearEquiv.refl Rᵐᵒᵖ X) e hσ
    (h.trans hτ)
  have h4 := reducedClass_trans b c (c.reindex τ) e (LinearEquiv.refl Rᵐᵒᵖ Y) h hτ
  rw [LinearEquiv.refl_trans] at h3
  rw [LinearEquiv.trans_refl] at h4
  rw [h3, h1, one_mul, h4, h2, mul_one]

/-- The class of `P × id` in product bases is the class of `P`. -/
theorem reducedClass_prodCongr_refl {κ : Type} [Fintype κ] (b : Module.Basis ι Rᵐᵒᵖ X)
    (c : Module.Basis ι' Rᵐᵒᵖ Y) (d : Module.Basis κ Rᵐᵒᵖ Z) (P : X ≃ₗ[Rᵐᵒᵖ] Y)
    (h : Fintype.card ι = Fintype.card ι') :
    reducedClass (b.prod d) (c.prod d) (P.prodCongr (LinearEquiv.refl Rᵐᵒᵖ Z)) =
      reducedClass b c P := by
  rw [reducedClass_prod_lower b d c d h rfl (P.prodCongr (LinearEquiv.refl Rᵐᵒᵖ Z)) P
    (LinearEquiv.refl Rᵐᵒᵖ Z) (fun x y => rfl) (fun y => by
      simp only [LinearEquiv.prodCongr_apply, map_zero, LinearEquiv.refl_apply]),
    reducedClass_refl, mul_one]

end BasedModule
