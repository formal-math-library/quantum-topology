import Canon.Lemmas.TensorCat.GroupTheoretical.RightInternalHom
import Canon.Published.ModuleCategory.InternalHomFunctor

/-!
# The internal Hom functor of a choice of universal evaluations

Let a monoidal category `C` act on the right on `D` and let `m` be an object of `D`. The structure
`TensorCat.RightAction.Evaluations` chooses internal Homs out of `m` with their universal
evaluations, while the official internal Hom is the right adjoint of `X ↦ m ⊙ᵣ X`. Any choice is
isomorphic to the official one, by the only isomorphisms that keep the evaluations, and these carry
every construction on the chosen internal Homs to the official one.

The functor `TensorCat.RightAction.Evaluations.toMod` to modules is defined for each algebra `A`
that acts on `m`. The official functor `Published.ModuleCategory.internalHomModuleFunctor` is the
case of the algebra `End(m)`, and each other case is its restriction along the morphism
`A ⟶ End(m)`.

## Main results

* `Published.Links.InternalHomFunctor.iso`: the isomorphisms to the official internal Homs.
* `Published.Links.InternalHomFunctor.coev_iso`: the coevaluation is the unit of the adjunction.
* `Published.Links.InternalHomFunctor.tau_iso`: the canonical morphisms
  `Hom(m, n) ⊗ X ⟶ Hom(m, n ⊙ᵣ X)` agree.
* `Published.Links.InternalHomFunctor.toModIso`,
  `Published.Links.InternalHomFunctor.toModEndIso`: the functors to modules agree, for an algebra
  that acts on `m` and for `End(m)`.
* `Published.Links.InternalHomFunctor.toModLineator_iso` and
  `Published.Links.InternalHomFunctor.toModEndIso_δᵣ`: they agree as functors of module categories.
-/

universe v u₁ u₂

noncomputable section

namespace Published.Links.InternalHomFunctor

open CategoryTheory MonoidalCategory MonoidalRightAction MonObj TensorCat.RightAction
  Published.ModuleCategory

variable {C : Type u₁} [Category.{v} C]

/-- In a commutative square two parallel invertible sides may be replaced by their inverses. -/
theorem comp_eq_comp_of_inverse {W X Y Z : C} {s : W ⟶ X} {s' : X ⟶ W} {t : Y ⟶ Z} {t' : Z ⟶ Y}
    {f : W ⟶ Y} {g : X ⟶ Z} (h : s ≫ g = f ≫ t) (hs : s' ≫ s = 𝟙 X) (ht : t ≫ t' = 𝟙 Y) :
    g ≫ t' = s' ≫ f := by
  rw [← Category.id_comp g, ← hs, Category.assoc, Category.assoc, reassoc_of% h, ht,
    Category.comp_id]

variable [MonoidalCategory C] {D : Type u₂} [Category.{v} D] [MonoidalRightAction C D] {m : D}
  (E : Evaluations C m)

section Adjoint

/-- A composite in front of an evaluation. -/
theorem comp_ev {X X' : C} {n : D} (f : X' ⟶ X) (g : X ⟶ E.obj n) :
    m ⊴ᵣ (f ≫ g) ≫ E.ev n = m ⊴ᵣ f ≫ m ⊴ᵣ g ≫ E.ev n := by
  rw [actionHomRight_comp, Category.assoc]

/-- The lift of a composite. -/
theorem lift_comp {X : C} {n n' : D} (f : m ⊙ᵣ X ⟶ n) (g : n ⟶ n') :
    E.lift (f ≫ g) = E.lift f ≫ E.map g :=
  E.hom_ext (by rw [comp_ev, E.map_ev, E.lift_ev, E.lift_ev_assoc])

include E in
/-- If there are universal evaluations out of `m`, then `X ↦ m ⊙ᵣ X` has a right adjoint, so that
the official internal Homs out of `m` are defined. -/
theorem isLeftAdjoint_actionLeft : (actionLeft C m).IsLeftAdjoint :=
  ⟨{ obj := E.obj, map := E.map, map_id := E.map_id, map_comp := E.map_comp },
    ⟨Adjunction.mkOfHomEquiv
      { homEquiv := fun _ n =>
          { toFun := E.lift
            invFun := fun f => m ⊴ᵣ f ≫ E.ev n
            left_inv := fun g => E.lift_ev g
            right_inv := fun _ => E.hom_ext (E.lift_ev _) }
        homEquiv_naturality_left_symm := comp_ev E
        homEquiv_naturality_right := lift_comp E }⟩⟩

end Adjoint

variable [(actionLeft C m).IsLeftAdjoint]

/-- The isomorphism from an internal Hom of a choice of universal evaluations to the official
internal Hom. By `iso_ev` it keeps the evaluations, and it is the only morphism that does. -/
def iso (n : D) : E.obj n ≅ (actionLeft C m).rightAdjoint.obj n where
  hom := (Adjunction.ofIsLeftAdjoint (actionLeft C m)).homEquiv _ n (E.ev n)
  inv := E.lift (internalHomEv m n)
  hom_inv_id := E.hom_ext (by
    rw [comp_ev, E.lift_ev, homEquiv_ev, actionHomRight_id, Category.id_comp])
  inv_hom_id := hom_ext (by
    rw [actionHomRight_comp, Category.assoc, homEquiv_ev, E.lift_ev, actionHomRight_id,
      Category.id_comp])

/-- The isomorphism to the official internal Hom keeps the evaluations. -/
@[reassoc]
theorem iso_ev (n : D) : m ⊴ᵣ (iso E n).hom ≫ internalHomEv m n = E.ev n :=
  homEquiv_ev m _

/-- The isomorphism to the official internal Hom is natural. -/
theorem map_iso {n n' : D} (f : n ⟶ n') :
    E.map f ≫ (iso E n').hom = (iso E n).hom ≫ (actionLeft C m).rightAdjoint.map f := by
  apply hom_ext
  rw [actionHomRight_comp, Category.assoc, iso_ev, E.map_ev, actionHomRight_comp, Category.assoc,
    map_ev, iso_ev_assoc]

/-- **The coevaluation is the unit of the adjunction**: the isomorphism to the official internal
Homs carries `TensorCat.RightAction.Evaluations.coev` to the unit of the adjunction between
`X ↦ m ⊙ᵣ X` and the internal Hom, whose counit is the official evaluation
`CategoryTheory.MonoidalCategory.MonoidalRightAction.internalHomEv`. -/
theorem coev_iso (X : C) :
    E.coev X ≫ (iso E (m ⊙ᵣ X)).hom =
      (Adjunction.ofIsLeftAdjoint (actionLeft C m)).unit.app X := by
  apply hom_ext
  rw [actionHomRight_comp, Category.assoc, iso_ev, Evaluations.coev, E.lift_ev]
  exact ((Adjunction.ofIsLeftAdjoint (actionLeft C m)).left_triangle_components X).symm

/-- **The canonical morphisms agree**: the isomorphism to the official internal Homs carries
`TensorCat.RightAction.Evaluations.tau` to the canonical morphism
`Published.ModuleCategory.internalHomTensor` of the official internal Hom functor. -/
theorem tau_iso (n : D) (X : C) :
    E.tau n X ≫ (iso E (n ⊙ᵣ X)).hom = (iso E n).hom ▷ X ≫ internalHomTensor m n X := by
  apply hom_ext
  rw [actionHomRight_comp, Category.assoc, iso_ev, E.tau_ev, actionHomRight_comp, Category.assoc,
    internalHomTensor_ev, actionHomRight_whiskerRight_assoc, Iso.inv_hom_id_assoc,
    ← comp_actionHomLeft, iso_ev]

section Modules

variable {A : C} (u : m ⊙ᵣ A ⟶ m)

/-- The morphism from `A` to the internal endomorphisms of `m` that belongs to a morphism
`m ⊙ᵣ A ⟶ m`. -/
def toEnd : A ⟶ (actionLeft C m).rightAdjoint.obj m :=
  (Adjunction.ofIsLeftAdjoint (actionLeft C m)).homEquiv A m u

/-- The morphism to the internal endomorphisms, followed by the evaluation. -/
@[reassoc]
theorem toEnd_ev : m ⊴ᵣ toEnd u ≫ internalHomEv m m = u :=
  homEquiv_ev m u

/-- An action of `A` on `m` gives the action of `A` on the internal Homs by composition with
internal endomorphisms. -/
theorem act_iso (n : D) :
    E.act u n ≫ (iso E n).hom =
      A ◁ (iso E n).hom ≫ toEnd u ▷ _ ≫ internalHomComp m m n := by
  apply hom_ext
  rw [actionHomRight_comp, Category.assoc, iso_ev, E.act_ev]
  simp only [actionHomRight_comp, Category.assoc]
  rw [internalHomComp_ev, actionHomRight_whiskerRight_assoc, Iso.inv_hom_id_assoc,
    ← comp_actionHomLeft_assoc, toEnd_ev, whiskerRight_actionHomLeft, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, action_exchange_assoc, iso_ev]

variable [MonObj A] (hone : m ⊴ᵣ η[A] ≫ u = (ρᵣ m).hom)
  (hmul : m ⊴ᵣ μ[A] ≫ u = (αᵣ m A A).hom ≫ u ⊵ᵣ A ≫ u)

include hone hmul in
/-- The morphism from an algebra that acts on `m` to the internal endomorphisms of `m` is a morphism
of algebras. -/
theorem isMonHom_toEnd : IsMonHom (toEnd u) where
  one_hom := by
    apply hom_ext
    rw [actionHomRight_comp, Category.assoc, toEnd_ev, hone]
    exact (homEquiv_ev m _).symm
  mul_hom := by
    apply hom_ext
    rw [actionHomRight_comp, Category.assoc, toEnd_ev, hmul, actionHomRight_comp, Category.assoc]
    have h : m ⊴ᵣ μ[(actionLeft C m).rightAdjoint.obj m] ≫ internalHomEv m m =
      (αᵣ m _ _).hom ≫ internalHomEv m m ⊵ᵣ _ ≫ internalHomEv m m := internalHomComp_ev m m
    rw [h, MonoidalCategory.tensorHom_def, actionHomRight_comp, Category.assoc,
      actionHomRight_whiskerRight_assoc, whiskerRight_actionHomLeft, Category.assoc,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, action_exchange_assoc, toEnd_ev,
      ← comp_actionHomLeft_assoc, toEnd_ev]

/-- Restriction of scalars from the internal endomorphisms of `m` to an algebra that acts on `m`. -/
def restrictScalars : Mod C (internalEnd (A := C) m).X ⥤ Mod C A :=
  haveI : IsMonHom (N := (internalEnd (A := C) m).X) (toEnd u) := isMonHom_toEnd u hone hmul
  Mod.comap (B := (internalEnd (A := C) m).X) (toEnd u)

/-- **The functor to modules over an algebra that acts on `m`**: the functor
`TensorCat.RightAction.Evaluations.toMod` is the functor of the official
`Published.ModuleCategory.internalHomModuleFunctor`, followed by restriction of scalars from the
internal endomorphisms of `m`. The isomorphism is the one of the internal Homs. -/
def toModIso : E.toMod u hone hmul ≅ internalHomMod m ⋙ restrictScalars u hone hmul :=
  NatIso.ofComponents (fun n =>
    let f : (E.toMod u hone hmul).obj n ⟶ (internalHomMod m ⋙ restrictScalars u hone hmul).obj n :=
      Mod.Hom.mk' (iso E n).hom (act_iso E u n)
    haveI : IsIso f := Evaluations.isIso_of_isIso_hom f (inferInstanceAs (IsIso (iso E n).hom))
    asIso f) fun f => Mod.hom_ext _ _ (map_iso E f)

/-- The morphism under the isomorphism of the functors to modules. -/
theorem toModIso_hom_app_hom (n : D) :
    ((toModIso E u hone hmul).hom.app n).hom = (iso E n).hom := rfl

variable [LeftRigidCategory C]

/-- **The lineators agree**: the isomorphism of the internal Homs carries
`TensorCat.RightAction.Evaluations.toModLineator` to the canonical morphism of modules
`Published.ModuleCategory.internalHomModTensor`, whose inverse is the structure morphism of
`Published.ModuleCategory.internalHomModuleFunctor`. -/
theorem toModLineator_iso (n : D) (X : C) :
    (E.toModLineator u hone hmul n X).hom.hom ≫ (iso E (n ⊙ᵣ X)).hom =
      (iso E n).hom ▷ X ≫ (internalHomModTensor m n X).hom :=
  tau_iso E n X

/-- The isomorphism of the internal Homs carries the structure morphisms of the right linear
structure `TensorCat.RightAction.Evaluations.toModRightLinear` to those of the official
`Published.ModuleCategory.internalHomModuleFunctor`, for every algebra that acts on `m`. -/
theorem toModRightLinear_iso (n : D) (X : C) :
    letI := E.toModRightLinear u hone hmul
    (iso E (n ⊙ᵣ X)).hom ≫
        (Functor.OplaxRightLinear.δᵣ (internalHomModuleFunctor (C := C) m).functor n X).hom =
      (Functor.OplaxRightLinear.δᵣ (E.toMod u hone hmul) n X).hom ≫ (iso E n).hom ▷ X := by
  have h : internalHomTensor m n X ≫
      (Functor.OplaxRightLinear.δᵣ (internalHomModuleFunctor (C := C) m).functor n X).hom = 𝟙 _ :=
    congrArg Mod.Hom.hom (IsIso.hom_inv_id (internalHomModTensor m n X))
  have h' : (E.toModLineator u hone hmul n X).inv.hom ≫ E.tau n X = 𝟙 _ :=
    congrArg Mod.Hom.hom (E.toModLineator u hone hmul n X).inv_hom_id
  exact comp_eq_comp_of_inverse (tau_iso E n X) h' h

end Modules

section End

/-- The algebra of internal endomorphisms acts on the internal Homs of a choice of universal
evaluations as on the official ones. -/
theorem act_internalHomEv_iso (n : D) :
    E.act (internalHomEv (A := C) m m) n ≫ (iso E n).hom =
      (actionLeft C m).rightAdjoint.obj m ◁ (iso E n).hom ≫ internalHomComp m m n := by
  have h : toEnd (internalHomEv (A := C) m m) = 𝟙 _ := hom_ext (by
    rw [toEnd_ev, actionHomRight_id, Category.id_comp])
  rw [act_iso, h, id_whiskerRight, Category.id_comp]

/-- For the algebra of internal endomorphisms of `m`, which acts on `m` by the evaluation, the
functor `TensorCat.RightAction.Evaluations.toMod` is isomorphic to the functor of the official
`Published.ModuleCategory.internalHomModuleFunctor`. -/
def toModEndIso :
    E.toMod (internalHomEv m m) (homEquiv_ev m _) (internalHomComp_ev m m) ≅
      internalHomMod (C := C) m :=
  NatIso.ofComponents (fun n =>
    let f : (E.toMod (internalHomEv m m) (homEquiv_ev m _) (internalHomComp_ev m m)).obj n ⟶
        (internalHomMod (C := C) m).obj n :=
      Mod.Hom.mk' (iso E n).hom (act_internalHomEv_iso E n)
    haveI : IsIso f := Evaluations.isIso_of_isIso_hom f (inferInstanceAs (IsIso (iso E n).hom))
    asIso f) fun f => Mod.hom_ext _ _ (map_iso E f)

/-- **The functors of right module categories agree**: for the algebra of internal endomorphisms of
`m`, the isomorphism `toModEndIso` carries the structure morphisms of the right linear structure
`TensorCat.RightAction.Evaluations.toModRightLinear` to those of the official functor of right
module categories `Published.ModuleCategory.internalHomModuleFunctor`. -/
theorem toModEndIso_δᵣ [LeftRigidCategory C] (n : D) (X : C) :
    letI := E.toModRightLinear (internalHomEv m m) (homEquiv_ev m _) (internalHomComp_ev m m)
    (toModEndIso E).hom.app (n ⊙ᵣ X) ≫
        Functor.OplaxRightLinear.δᵣ (internalHomModuleFunctor (C := C) m).functor n X =
      Functor.OplaxRightLinear.δᵣ
          (E.toMod (internalHomEv m m) (homEquiv_ev m _) (internalHomComp_ev m m)) n X ≫
        (toModEndIso E).hom.app n ⊵ᵣ X :=
  Mod.hom_ext _ _ (toModRightLinear_iso E (internalHomEv m m) _ _ n X)

end End

end Published.Links.InternalHomFunctor
