import Canon.Published2.FreeModule.Left
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationFiber

/-!
# Relative tensor products with free modules

Let `A` be the algebra of a central functor from the representations of a finite group to `D`.  For
an `A`-module `M` and an object `Y` of `D` the tensor product over `A` of `M` and the free module
`A ⊗ Y` is `M ⊗ Y`.

## Main results

* `Published2.DeEquivariantization.isIso_whiskerLeft_freeUnit_projection`: the map
  `M ⊗ Y ⟶ M ⊗ (A ⊗ Y) ⟶ M ⊗_A (A ⊗ Y)` is an isomorphism.
-/

open CategoryTheory MonoidalCategory MonObj Limits

universe v₁ u₁ u

namespace Published2.DeEquivariantization

open FreeModule

section Unit

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (A : C) [MonObj A]

/-- The object `X` generates the free module `A ⊗ X` by the unit of `A`. -/
def freeUnit (X : C) : X ⟶ A ⊗ X :=
  (λ_ X).inv ≫ η[A] ▷ X

/-- Acting on the generating object gives back the element. -/
theorem whiskerLeft_freeUnit_smul (X : C) :
    A ◁ freeUnit A X ≫ (α_ A A X).inv ≫ μ[A] ▷ X = 𝟙 (A ⊗ X) := by
  unfold freeUnit
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one]
  monoidal

/-- When `A` acts on a quotient of `(A ⊗ X) ⊗ (A ⊗ Y)` through the first factor, acting on the
class of the generators gives the class of `(A ⊗ X) ⊗ Y`. -/
theorem whiskerLeft_freeUnit_tensor_comp {X Y P : C} (p : (A ⊗ X) ⊗ (A ⊗ Y) ⟶ P) (s : A ⊗ P ⟶ P)
    (h : A ◁ p ≫ s =
      (α_ A (A ⊗ X) (A ⊗ Y)).inv ≫ ((α_ A A X).inv ≫ μ[A] ▷ X) ▷ (A ⊗ Y) ≫ p) :
    A ◁ ((freeUnit A X ⊗ₘ freeUnit A Y) ≫ p) ≫ s =
      (α_ A X Y).inv ≫ (A ⊗ X) ◁ freeUnit A Y ≫ p := by
  rw [MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.tensorHom_def,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    whiskerLeft_freeUnit_smul, id_whiskerRight, Category.id_comp]

/-- Acting on the image of the unit under a linear map from `A` gives the map. -/
theorem whiskerLeft_one_comp_act {P : C} (v : A ⟶ P) (s : A ⊗ P ⟶ P) (h : μ[A] ≫ v = A ◁ v ≫ s) :
    A ◁ (η[A] ≫ v) ≫ s = (ρ_ A).hom ≫ v := by
  rw [MonoidalCategory.whiskerLeft_comp_assoc, ← h, MonObj.mul_one_assoc]

/-- The action of `A` on a module, as a morphism of modules from a free module. -/
def actHom (M : Mod C A) : (freeLeft A).obj M.X ⟶ M :=
  Mod.Hom.mk' (ModObj.smul (M := A) (X := M.X)) (by
    change ((α_ A A M.X).inv ≫ μ[A] ▷ M.X) ≫ ModObj.smul (M := A) (X := M.X) =
      A ◁ ModObj.smul (M := A) (X := M.X) ≫ ModObj.smul (M := A) (X := M.X)
    rw [Category.assoc, ModObj.mul_smul_self, Iso.inv_hom_id_assoc])

/-- The free module functor is left adjoint to forgetting the action. -/
def adjunction : freeLeft A ⊣ Mod.forget (D := C) A :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := freeUnit A
          naturality := fun X Y f => by
            change f ≫ (λ_ Y).inv ≫ η[A] ▷ Y = ((λ_ X).inv ≫ η[A] ▷ X) ≫ A ◁ f
            rw [leftUnitor_inv_naturality_assoc, Category.assoc, whisker_exchange] }
      counit :=
        { app := actHom A
          naturality := fun M N f => Mod.hom_ext _ _
            (IsModHom.smul_hom (A := A) (f := f.hom)).symm }
      left_triangle := NatTrans.ext (funext fun X => Mod.hom_ext _ _ (by
        change A ◁ freeUnit A X ≫ 𝟙 (A ⊗ A ⊗ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X = 𝟙 (A ⊗ X)
        rw [Category.id_comp]
        exact whiskerLeft_freeUnit_smul A X))
      right_triangle := NatTrans.ext (funext fun M => by
        change ((λ_ M.X).inv ≫ η[A] ▷ M.X) ≫ 𝟙 (A ⊗ M.X) ≫ ModObj.smul (M := A) (X := M.X) = 𝟙 M.X
        rw [Category.id_comp, Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]) }

variable {A} in
/-- A morphism of modules is invertible when its underlying morphism is. -/
theorem isIso_of_isIso_hom {M N : Mod C A} (f : M ⟶ N) [IsIso f.hom] : IsIso f :=
  haveI : IsModHom A (asIso f.hom).hom := inferInstanceAs (IsModHom A f.hom)
  ⟨⟨(asIso f.hom).inv⟩, Mod.hom_ext _ _ (IsIso.hom_inv_id _), Mod.hom_ext _ _ (IsIso.inv_hom_id _)⟩

end Unit

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {T : CentralFunctor (Rep.FinDim k G) D}

/-- The right action of `A` is unital. -/
theorem regularRightAction_one (M : Mod D T.regularAlgebra.X) :
    M.X ◁ η[T.regularAlgebra.X] ≫ T.regularRightAction M = (ρ_ M.X).hom :=
  CentralCommAlgebra.rightAction_one (CentralFunctor.𝔸 T) M

/-- The right action of `A` is associative. -/
theorem regularRightAction_mul (M : Mod D T.regularAlgebra.X) :
    M.X ◁ μ[T.regularAlgebra.X] ≫ T.regularRightAction M =
      (α_ M.X T.regularAlgebra.X T.regularAlgebra.X).inv ≫
        T.regularRightAction M ▷ T.regularAlgebra.X ≫ T.regularRightAction M :=
  CentralCommAlgebra.rightAction_assoc (CentralFunctor.𝔸 T) M

/-- The coefficient of the free module `A ⊗ Y` acts on `M`. -/
noncomputable def coefficient (M : Mod D T.regularAlgebra.X) (Y : D) :
    M.X ⊗ (T.regularAlgebra.X ⊗ Y) ⟶ M.X ⊗ Y :=
  (α_ M.X T.regularAlgebra.X Y).inv ≫ T.regularRightAction M ▷ Y

/-- The unit coefficient acts trivially. -/
theorem whiskerLeft_freeUnit_coefficient (M : Mod D T.regularAlgebra.X) (Y : D) :
    M.X ◁ freeUnit T.regularAlgebra.X Y ≫ coefficient M Y = 𝟙 (M.X ⊗ Y) := by
  unfold freeUnit coefficient
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight, regularRightAction_one]
  monoidal

/-- Letting the coefficient act respects the two actions of `A` on `M ⊗ (A ⊗ Y)`. -/
theorem coefficient_condition (M : Mod D T.regularAlgebra.X) (Y : D) :
    T.regularRightAction M ▷ (T.regularAlgebra.X ⊗ Y) ≫ coefficient M Y =
      ((α_ M.X T.regularAlgebra.X (T.regularAlgebra.X ⊗ Y)).hom ≫
        M.X ◁ ((α_ T.regularAlgebra.X T.regularAlgebra.X Y).inv ≫ μ[T.regularAlgebra.X] ▷ Y)) ≫
          coefficient M Y := by
  unfold coefficient
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight, regularRightAction_mul]
  monoidal

section Tensor

variable [m : MonoidalCategory (Mod D T.regularAlgebra.X)]
  [L : (Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal]

/-- The projection `M ⊗ (A ⊗ Y) ⟶ M ⊗_A (A ⊗ Y)`. -/
noncomputable def projection (M : Mod D T.regularAlgebra.X) (Y : D) :
    M.X ⊗ (T.regularAlgebra.X ⊗ Y) ⟶ (M ⊗ (freeLeft T.regularAlgebra.X).obj Y).X :=
  Functor.LaxMonoidal.μ (Mod.forget (D := D) T.regularAlgebra.X) M
    ((freeLeft T.regularAlgebra.X).obj Y)

variable (h : T.IsRelativeTensor m L)

include h in
/-- The projection respects the two actions of `A`. -/
theorem projection_condition (M : Mod D T.regularAlgebra.X) (Y : D) :
    T.regularRightAction M ▷ (T.regularAlgebra.X ⊗ Y) ≫ projection M Y =
      ((α_ M.X T.regularAlgebra.X (T.regularAlgebra.X ⊗ Y)).hom ≫
        M.X ◁ ((α_ T.regularAlgebra.X T.regularAlgebra.X Y).inv ≫ μ[T.regularAlgebra.X] ▷ Y)) ≫
          projection M Y :=
  (h.2.2 M ((freeLeft T.regularAlgebra.X).obj Y)).choose

include h in
/-- Morphisms out of `M ⊗_A (A ⊗ Y)` that agree after the projection are equal. -/
theorem projection_hom_ext (M : Mod D T.regularAlgebra.X) (Y : D) {Z : D}
    {f g : (M ⊗ (freeLeft T.regularAlgebra.X).obj Y).X ⟶ Z}
    (e : projection M Y ≫ f = projection M Y ≫ g) : f = g := by
  obtain ⟨w, ⟨hc⟩⟩ := h.2.2 M ((freeLeft T.regularAlgebra.X).obj Y)
  exact Cofork.IsColimit.hom_ext hc e

include h in
/-- Letting the coefficient act is defined on `M ⊗_A (A ⊗ Y)`. -/
theorem exists_projection_comp_eq (M : Mod D T.regularAlgebra.X) (Y : D) :
    ∃ d : (M ⊗ (freeLeft T.regularAlgebra.X).obj Y).X ⟶ M.X ⊗ Y,
      projection M Y ≫ d = coefficient M Y := by
  obtain ⟨w, ⟨hc⟩⟩ := h.2.2 M ((freeLeft T.regularAlgebra.X).obj Y)
  exact ⟨Cofork.IsColimit.desc hc (coefficient M Y) (coefficient_condition M Y),
    Cofork.IsColimit.π_desc' hc _ _⟩

include h in
/-- The coefficient is moved to the other side of the projection. -/
theorem coefficient_projection (M : Mod D T.regularAlgebra.X) (Y : D) :
    coefficient M Y ≫ M.X ◁ freeUnit T.regularAlgebra.X Y ≫ projection M Y = projection M Y := by
  unfold coefficient
  rw [Category.assoc, ← whisker_exchange_assoc, projection_condition h, Category.assoc,
    associator_naturality_right_assoc, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_freeUnit_smul,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

include h in
/-- The map `M ⊗ Y ⟶ M ⊗ (A ⊗ Y) ⟶ M ⊗_A (A ⊗ Y)` is an isomorphism. -/
theorem isIso_whiskerLeft_freeUnit_projection (M : Mod D T.regularAlgebra.X) (Y : D) :
    IsIso (M.X ◁ freeUnit T.regularAlgebra.X Y ≫ projection M Y) := by
  obtain ⟨d, hd⟩ := exists_projection_comp_eq h M Y
  refine ⟨d, ?_, projection_hom_ext h M Y ?_⟩
  · rw [Category.assoc, hd, whiskerLeft_freeUnit_coefficient]
  · rw [reassoc_of% hd, coefficient_projection h, Category.comp_id]

variable (T) in
/-- The free module functor is oplax monoidal, being left adjoint to the lax monoidal functor that
forgets the action. -/
@[instance_reducible]
noncomputable def oplaxMonoidal : (freeLeft T.regularAlgebra.X).OplaxMonoidal :=
  (adjunction T.regularAlgebra.X).leftAdjointOplaxMonoidal

include h in
/-- The comparison of the free module on `X ⊗ Y` with the tensor product over `A` is the inclusion
of `(A ⊗ X) ⊗ Y`. -/
theorem delta_hom (X Y : D) :
    letI := oplaxMonoidal T
    (Functor.OplaxMonoidal.δ (freeLeft T.regularAlgebra.X) X Y).hom =
      (α_ T.regularAlgebra.X X Y).inv ≫
        ((freeLeft T.regularAlgebra.X).obj X).X ◁ freeUnit T.regularAlgebra.X Y ≫
          projection ((freeLeft T.regularAlgebra.X).obj X) Y := by
  exact whiskerLeft_freeUnit_tensor_comp T.regularAlgebra.X _ _
    (h.2.1 ((freeLeft T.regularAlgebra.X).obj X) ((freeLeft T.regularAlgebra.X).obj Y))

include h in
/-- The comparison of the free module on `X ⊗ Y` with the tensor product over `A` is invertible. -/
theorem isIso_delta (X Y : D) :
    letI := oplaxMonoidal T
    IsIso (Functor.OplaxMonoidal.δ (freeLeft T.regularAlgebra.X) X Y) := by
  let _ := oplaxMonoidal T
  have : IsIso (Functor.OplaxMonoidal.δ (freeLeft T.regularAlgebra.X) X Y).hom := by
    rw [delta_hom h]
    exact IsIso.comp_isIso' (α_ T.regularAlgebra.X X Y).symm.isIso_hom
      (isIso_whiskerLeft_freeUnit_projection h ((freeLeft T.regularAlgebra.X).obj X) Y)
  exact isIso_of_isIso_hom _

include h in
/-- The comparison of the free module on the unit with the unit module is invertible. -/
theorem isIso_eta :
    letI := oplaxMonoidal T
    IsIso (Functor.OplaxMonoidal.η (freeLeft T.regularAlgebra.X)) := by
  let _ := oplaxMonoidal T
  obtain ⟨u, hu⟩ := h.1
  have e : (Functor.OplaxMonoidal.η (freeLeft T.regularAlgebra.X)).hom =
      (ρ_ T.regularAlgebra.X).hom ≫ u.hom.hom :=
    (congrArg (fun v => T.regularAlgebra.X ◁ v ≫ _) hu).trans
      (whiskerLeft_one_comp_act T.regularAlgebra.X _ _
        (IsModHom.smul_hom (A := T.regularAlgebra.X) (f := u.hom.hom)))
  have : IsIso u.hom.hom := inferInstanceAs (IsIso ((Mod.forget (D := D) _).map u.hom))
  have : IsIso (Functor.OplaxMonoidal.η (freeLeft T.regularAlgebra.X)).hom := by
    rw [e]
    exact IsIso.comp_isIso' (ρ_ T.regularAlgebra.X).isIso_hom this
  exact isIso_of_isIso_hom _

end Tensor

end Published2.DeEquivariantization
