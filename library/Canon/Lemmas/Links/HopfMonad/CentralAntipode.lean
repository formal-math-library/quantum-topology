/-
The antipodes of the central Hopf monad on the universal natural transformation.
-/
import Canon.Lemmas.CategoryTheory.BimonadDuals
import Canon.Lemmas.Links.HopfMonad.CentralQuasitriangular
import Canon.Lemmas.Links.HopfMonad.DualHalfBraiding
import Canon.Published.HopfMonad.CenterComparison

/-!
# The antipodes of the central Hopf monad

* `Published.HopfMonad.universalMap_leftAntipode`, `Published.HopfMonad.universalMap_rightAntipode`:
  the universal natural transformation, followed by an antipode, is the dual of the universal
  natural transformation.
* `Published.HopfMonad.universalMap_dualAction`, `Published.HopfMonad.universalMap_rightDualAction`:
  the half-braidings of the duals of a module.
-/

universe v u

open CategoryTheory MonoidalCategory CentralMonad

namespace Published.HopfMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section RightRigid

variable [RightRigidCategory C] {Z : Centralizer C} (s : Z.Structure) {V W : C}
  (a : (Z.cowedge V).pt ⟶ V) (r : (Z.cowedge W).pt ⟶ W)

/-- The universal natural transformation is the half-braiding of a free module, preceded by the
unit. -/
theorem unit_universalMap_mul (X Y : C) :
    s.η.app X ▷ Y ≫ universalMap Z (Z.functor.obj X) Y ≫ Y ◁ s.μ.app X = universalMap Z X Y := by
  rw [universalMap_eq, universalMap_eq]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y ◁ s.μ.app X)
    (Z.u_map_leg (V := X) (s.η.app X) Y).symm).trans ?_)
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  refine (congrArg (fun f => bend (Z.leg X) Y ≫ Y ◁ f) (s.map_η_μ X)).trans ?_
  exact (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.comp_id _)

/-- The families of two actions with a linear pairing commute with the pairing. -/
theorem evaluation_family (e : V ⊗ W ⟶ 𝟙_ C) (h : s.δ V W ≫ (a ⊗ₘ r) ≫ e = Z.map e ≫ s.ε)
    (Y : C) :
    V ◁ (bend (Z.leg W) Y ≫ Y ◁ r) ⊗≫ (bend (Z.leg V) Y ≫ Y ◁ a) ▷ W ⊗≫ Y ◁ e ⊗≫ 𝟙 Y =
      𝟙 (V ⊗ W ⊗ Y) ⊗≫ e ▷ Y ⊗≫ 𝟙 Y := by
  have h' := congrArg (fun f => bend (Z.leg (V ⊗ W)) Y ≫ Y ◁ f) h
  dsimp only at h'
  rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% (s.u_δ V W Y),
    MonoidalCategory.whiskerLeft_comp Y (Z.map e), reassoc_of% (Z.u_map_leg e Y),
    s.u_ε, MonoidalCategory.tensorHom_def'] at h'
  calc
    _ = 𝟙 _ ⊗≫ V ◁ bend (Z.leg W) Y ⊗≫ ((V ⊗ Y) ◁ r ≫ bend (Z.leg V) Y ▷ W) ⊗≫
          Y ◁ a ▷ W ⊗≫ Y ◁ e ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((α_ V W Y).hom ≫ V ◁ bend (Z.leg W) Y ≫ (α_ V Y (Z.cowedge W).pt).inv ≫
          bend (Z.leg V) Y ▷ (Z.cowedge W).pt ≫
            (α_ Y (Z.cowedge V).pt (Z.cowedge W).pt).hom ≫
              Y ◁ (((Z.cowedge V).pt ◁ r ≫ a ▷ W) ≫ e)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [h']; monoidal

/-- The families of two actions with a linear copairing commute with the copairing. -/
theorem coevaluation_family (c : 𝟙_ C ⟶ V ⊗ W) (h : Z.map c ≫ s.δ V W ≫ (a ⊗ₘ r) = s.ε ≫ c)
    (Y : C) :
    𝟙 Y ⊗≫ c ▷ Y ⊗≫ V ◁ (bend (Z.leg W) Y ≫ Y ◁ r) ⊗≫ (bend (Z.leg V) Y ≫ Y ◁ a) ▷ W ⊗≫
      𝟙 (Y ⊗ V ⊗ W) = 𝟙 Y ⊗≫ Y ◁ c := by
  have h' := congrArg (fun f => bend (Z.leg (𝟙_ C)) Y ≫ Y ◁ f) h
  dsimp only at h'
  rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% (Z.u_map_leg c Y),
    MonoidalCategory.whiskerLeft_comp Y (s.δ V W), reassoc_of% (s.u_δ V W Y),
    MonoidalCategory.whiskerLeft_comp Y s.ε, reassoc_of% (s.u_ε Y),
    MonoidalCategory.tensorHom_def'] at h'
  calc
    _ = 𝟙 _ ⊗≫ c ▷ Y ⊗≫ V ◁ bend (Z.leg W) Y ⊗≫ ((V ⊗ Y) ◁ r ≫ bend (Z.leg V) Y ▷ W) ⊗≫
          Y ◁ a ▷ W ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (c ▷ Y ≫ (α_ V W Y).hom ≫ V ◁ bend (Z.leg W) Y ≫ (α_ V Y (Z.cowedge W).pt).inv ≫
          bend (Z.leg V) Y ▷ (Z.cowedge W).pt ≫
            (α_ Y (Z.cowedge V).pt (Z.cowedge W).pt).hom ≫
              Y ◁ ((Z.cowedge V).pt ◁ r ≫ a ▷ W)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [h']; monoidal

end RightRigid

variable [RigidCategory C] {Z : Centralizer C} (s : Z.Structure)

/-- The half-braiding of the dual of a module is the dual of its half-braiding. -/
theorem universalMap_dualAction (t : s.toMonad.LeftAntipode) (M : s.toMonad.Algebra) (Y : C) :
    universalMap Z (M.Aᘁ : C) Y ≫ Y ◁ t.dualAction M =
      leftTranspose (universalMap Z M.A (ᘁY : C) ≫ (ᘁY : C) ◁ M.a) := by
  obtain ⟨b, hb⟩ := exists_halfBraiding s M
  rw [universalMap_eq, universalMap_eq, ← hb]
  refine eq_leftTranspose_halfBraiding b _ ?_
  rw [hb]
  exact evaluation_family s (t.dualAction M) M.a _ (t.dualAction_evaluation M) Y

omit [RigidCategory C] in
/-- A left antipode is the action on the dual of a free module, followed by the dual of the unit. -/
theorem leftAntipode_eq [RightRigidCategory C] {T : Monad C} [T.toFunctor.OplaxMonoidal]
    (t : T.LeftAntipode) (X : C) :
    t.app X = (T.map (rightAdjointMate (T.μ.app X)) ≫ t.app (T.obj X)) ≫
      rightAdjointMate (X := X) (T.η.app X) := by
  have h : T.map (rightAdjointMate (T.map (T.η.app X))) ≫ t.app X =
      t.app (T.obj X) ≫ rightAdjointMate (X := X) (T.η.app X) := t.naturality (T.η.app X)
  rw [Category.assoc, ← h, ← T.map_comp_assoc, ← comp_rightAdjointMate, T.right_unit,
    rightAdjointMate_id]
  exact ((congrArg (· ≫ t.app X) (T.map_id _)).trans (Category.id_comp _)).symm

/-- The left antipode on the universal natural transformation. -/
theorem universalMap_leftAntipode (t : s.toMonad.LeftAntipode) (X Y : C) :
    universalMap Z ((Z.functor.obj X)ᘁ : C) Y ≫ Y ◁ t.app X =
      leftTranspose (universalMap Z X (ᘁY : C)) := by
  have h : universalMap Z ((Z.functor.obj X)ᘁ : C) Y ≫
      Y ◁ (Z.functor.map (rightAdjointMate (s.μ.app X)) ≫ t.app (Z.functor.obj X)) =
        leftTranspose (universalMap Z (Z.functor.obj X) (ᘁY : C) ≫ (ᘁY : C) ◁ s.μ.app X) :=
    universalMap_dualAction s t (s.toMonad.free.obj X) Y
  have e : t.app X = (Z.functor.map (rightAdjointMate (s.μ.app X)) ≫ t.app (Z.functor.obj X)) ≫
      rightAdjointMate (X := X) (s.η.app X) := leftAntipode_eq t X
  rw [e, MonoidalCategory.whiskerLeft_comp, reassoc_of% h]
  refine (leftTranspose_whiskerRight_comp (X' := X) (s.η.app X) _).symm.trans ?_
  exact congrArg leftTranspose (unit_universalMap_mul s X _)

omit [RigidCategory C] in
/-- A right antipode makes the coevaluation of a module linear. -/
theorem rightAntipode_coevaluation [LeftRigidCategory C] {T : Monad C} [T.toFunctor.OplaxMonoidal]
    (t : T.RightAntipode) (M : T.Algebra) :
    T.map (η_ (ᘁM.A : C) M.A) ≫ Functor.OplaxMonoidal.δ T.toFunctor (ᘁM.A : C) M.A ≫
        ((T.map (leftAdjointMate M.a) ≫ t.app M.A) ⊗ₘ M.a) =
      Functor.OplaxMonoidal.η T.toFunctor ≫ η_ (ᘁM.A : C) M.A := by
  rw [← whiskerRight_comp_tensorHom, Functor.OplaxMonoidal.δ_natural_left_assoc, ← T.map_comp_assoc,
    coevaluation_comp_leftAdjointMate, T.map_comp_assoc,
    ← Functor.OplaxMonoidal.δ_natural_right_assoc, whiskerLeft_comp_tensorHom, ← M.assoc,
    ← tensorHom_comp_whiskerLeft, ← reassoc_of% (t.coevaluation M.A)]
  congr 1
  erw [← MonoidalCategory.whiskerLeft_comp, M.unit, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

omit [RigidCategory C] in
/-- A right antipode is the action on the dual of a free module, followed by the dual of the
unit. -/
theorem rightAntipode_eq [LeftRigidCategory C] {T : Monad C} [T.toFunctor.OplaxMonoidal]
    (t : T.RightAntipode) (X : C) :
    t.app X = (T.map (leftAdjointMate (T.μ.app X)) ≫ t.app (T.obj X)) ≫
      leftAdjointMate (X := X) (T.η.app X) := by
  have h : T.map (leftAdjointMate (T.map (T.η.app X))) ≫ t.app X =
      t.app (T.obj X) ≫ leftAdjointMate (X := X) (T.η.app X) := t.naturality (T.η.app X)
  rw [Category.assoc, ← h, ← T.map_comp_assoc, ← comp_leftAdjointMate, T.right_unit,
    leftAdjointMate_id]
  exact ((congrArg (· ≫ t.app X) (T.map_id _)).trans (Category.id_comp _)).symm

/-- The half-braiding of the right dual of a module is the right dual of its half-braiding. -/
theorem universalMap_rightDualAction (t : s.toMonad.RightAntipode) (M : s.toMonad.Algebra) (Y : C) :
    universalMap Z (ᘁM.A : C) Y ≫
        Y ◁ (s.toMonad.map (leftAdjointMate M.a) ≫ t.app M.A) =
      rightTranspose (universalMap Z M.A (Yᘁ : C) ≫ (Yᘁ : C) ◁ M.a) := by
  obtain ⟨b, hb⟩ := exists_halfBraiding s M
  rw [universalMap_eq, universalMap_eq, ← hb]
  refine eq_rightTranspose_halfBraiding b _ ?_
  rw [hb]
  exact coevaluation_family s (s.toMonad.map (leftAdjointMate M.a) ≫ t.app M.A) M.a _
    (rightAntipode_coevaluation t M) Y

/-- The right antipode on the universal natural transformation. -/
theorem universalMap_rightAntipode (t : s.toMonad.RightAntipode) (X Y : C) :
    universalMap Z (ᘁ(Z.functor.obj X) : C) Y ≫ Y ◁ t.app X =
      rightTranspose (universalMap Z X (Yᘁ : C)) := by
  have h : universalMap Z (ᘁ(Z.functor.obj X) : C) Y ≫
      Y ◁ (Z.functor.map (leftAdjointMate (s.μ.app X)) ≫ t.app (Z.functor.obj X)) =
        rightTranspose (universalMap Z (Z.functor.obj X) (Yᘁ : C) ≫ (Yᘁ : C) ◁ s.μ.app X) :=
    universalMap_rightDualAction s t (s.toMonad.free.obj X) Y
  have e : t.app X = (Z.functor.map (leftAdjointMate (s.μ.app X)) ≫ t.app (Z.functor.obj X)) ≫
      leftAdjointMate (X := X) (s.η.app X) := rightAntipode_eq t X
  rw [e, MonoidalCategory.whiskerLeft_comp, reassoc_of% h]
  refine (rightTranspose_whiskerRight_comp (X' := X) (s.η.app X) _).symm.trans ?_
  exact congrArg rightTranspose (unit_universalMap_mul s X _)

end Published.HopfMonad
