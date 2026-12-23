/-
Monoidal automorphisms of the identity functor act trivially on the coend.
-/
import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Algebra
import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendAlgebra
import Canon.TensorCat.QuotientBraided

/-!
# Monoidal automorphisms of the identity functor and the coend

An automorphism `u` of the identity functor of a monoidal category is monoidal when
`u_{X ⊗ Y} = u_X ⊗ u_Y`.  On a dual it is then the mate of `u⁻¹`, and so it is the identity on the
coend `∫ Vᘁ ⊗ V` and on its tensor powers.

## Main results

* `FurtherProofs.ModuliAlgebra.app_coend`: the value at the coend is the identity.
* `FurtherProofs.ModuliAlgebra.app_tensorPow`: so are the values at its tensor powers.
* `FurtherProofs.ModuliAlgebra.natIsoId_tensor`: the automorphism of a quotient category.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BraidedCategory

namespace FurtherProofs.ModuliAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {u : 𝟭 C ≅ 𝟭 C}

/-- A monoidal automorphism of the identity functor is the identity on the unit object. -/
theorem app_unit (hu : ∀ X Y : C, u.hom.app (X ⊗ Y) = (u.hom.app X ⊗ₘ u.hom.app Y)) :
    u.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
  let a : 𝟙_ C ⟶ 𝟙_ C := u.hom.app (𝟙_ C)
  have ha : (λ_ (𝟙_ C)).hom ≫ a = (a ⊗ₘ a) ≫ (λ_ (𝟙_ C)).hom := by
    have h := u.hom.naturality (λ_ (𝟙_ C)).hom
    simp only [Functor.id_map] at h
    exact h.trans (congrArg (· ≫ (λ_ (𝟙_ C)).hom) (hu _ _))
  have hinv : a ≫ u.inv.app (𝟙_ C) = 𝟙 (𝟙_ C) := u.hom_inv_id_app _
  have h2 : (a ⊗ₘ a) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ a ≫ a := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
      rightUnitor_naturality_assoc]
  have h3 : a = a ≫ a := (cancel_epi (λ_ (𝟙_ C)).hom).1 (ha.trans h2)
  calc a = a ≫ a ≫ u.inv.app (𝟙_ C) := by rw [hinv, Category.comp_id]
    _ = (a ≫ a) ≫ u.inv.app (𝟙_ C) := (Category.assoc _ _ _).symm
    _ = 𝟙 _ := by rw [← h3, hinv]

/-- On a dual a monoidal automorphism of the identity functor is the mate of the inverse. -/
theorem app_rightDual (hu : ∀ X Y : C, u.hom.app (X ⊗ Y) = (u.hom.app X ⊗ₘ u.hom.app Y))
    (V : C) [HasRightDual V] :
    u.hom.app (Vᘁ : C) = rightAdjointMate (X := V) (Y := V) (u.inv.app V) := by
  let b : (Vᘁ : C) ⟶ (Vᘁ : C) := u.hom.app (Vᘁ : C)
  let a : V ⟶ V := u.hom.app V
  let a' : V ⟶ V := u.inv.app V
  have ha : a' ≫ a = 𝟙 V := u.inv_hom_id_app V
  have h1 : b ▷ V ≫ (Vᘁ : C) ◁ a ≫ ε_ V (Vᘁ : C) = ε_ V (Vᘁ : C) := by
    have h := u.hom.naturality (ε_ V (Vᘁ : C))
    simp only [Functor.id_map] at h
    rw [app_unit hu] at h
    rw [← Category.assoc, ← MonoidalCategory.tensorHom_def]
    exact (congrArg (· ≫ ε_ V (Vᘁ : C)) (hu (Vᘁ : C) V).symm).trans
      (h.symm.trans (Category.comp_id _))
  have h2 : b ▷ V ≫ ε_ V (Vᘁ : C) = (Vᘁ : C) ◁ a' ≫ ε_ V (Vᘁ : C) := by
    calc b ▷ V ≫ ε_ V (Vᘁ : C) = b ▷ V ≫ (Vᘁ : C) ◁ (a' ≫ a) ≫ ε_ V (Vᘁ : C) := by
          rw [ha]; simp
      _ = (Vᘁ : C) ◁ a' ≫ b ▷ V ≫ (Vᘁ : C) ◁ a ≫ ε_ V (Vᘁ : C) := by
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]
      _ = _ := by rw [h1]
  have h3 : (a'ᘁ : (Vᘁ : C) ⟶ (Vᘁ : C)) ▷ V ≫ ε_ V (Vᘁ : C) = (Vᘁ : C) ◁ a' ≫ ε_ V (Vᘁ : C) :=
    rightAdjointMate_comp_evaluation a'
  refine (cancel_mono (λ_ (Vᘁ : C)).inv).1 ?_
  rw [← tensorRightHomEquiv_whiskerRight_comp_evaluation,
    ← tensorRightHomEquiv_whiskerRight_comp_evaluation]
  exact congrArg _ (h2.trans h3.symm)

variable [BraidedCategory C]

/-- **A monoidal automorphism of the identity functor is the identity on the coend.** -/
theorem app_coend (hu : ∀ X Y : C, u.hom.app (X ⊗ Y) = (u.hom.app X ⊗ₘ u.hom.app Y))
    (F : CoendAlgebra C) : u.hom.app F.X = 𝟙 F.X := by
  refine (F.universal F.X (fun V _ => F.ι V) F.dinatural).unique (fun V _ => ?_)
    fun V _ => Category.comp_id _
  let a : V ⟶ V := u.hom.app V
  let a' : V ⟶ V := u.inv.app V
  have ha : a ≫ a' = 𝟙 V := u.hom_inv_id_app V
  have h := u.hom.naturality (F.ι V)
  simp only [Functor.id_map] at h
  rw [h, hu, app_rightDual hu]
  change (a'ᘁ ⊗ₘ a) ≫ F.ι V = F.ι V
  rw [MonoidalCategory.tensorHom_def', Category.assoc, F.dinatural, ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ha, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- A monoidal automorphism of the identity functor is the identity on the tensor powers of the
coend. -/
theorem app_tensorPow (hu : ∀ X Y : C, u.hom.app (X ⊗ Y) = (u.hom.app X ⊗ₘ u.hom.app Y))
    (F : CoendAlgebra C) :
    ∀ g : ℕ, u.hom.app (GluingPattern.tensorPow F.X g) = 𝟙 (GluingPattern.tensorPow F.X g)
  | 0 => app_unit hu
  | g + 1 => by
    refine (hu _ _).trans ?_
    rw [app_tensorPow hu F g, app_coend hu F]
    exact MonoidalCategory.id_tensorHom_id _ _

omit [BraidedCategory C] in
/-- The automorphism that a monoidal automorphism of the identity functor induces on the quotient by
a tensor ideal is monoidal. -/
theorem natIsoId_tensor {k : Type*} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (N : TensorIdeal k C)
    (hu : ∀ X Y : C, u.hom.app (X ⊗ Y) = (u.hom.app X ⊗ₘ u.hom.app Y)) (X Y : N.Quotient) :
    (TensorIdeal.Quotient.natIsoId N u).hom.app (X ⊗ Y) =
      ((TensorIdeal.Quotient.natIsoId N u).hom.app X ⊗ₘ
        (TensorIdeal.Quotient.natIsoId N u).hom.app Y) := by
  rw [MonoidalCategory.tensorHom_def]
  refine (congrArg N.quotientFunctor.map ((hu X.as Y.as).trans
    (MonoidalCategory.tensorHom_def _ _))).trans ?_
  exact N.quotientFunctor.map_comp _ _

end FurtherProofs.ModuliAlgebra
