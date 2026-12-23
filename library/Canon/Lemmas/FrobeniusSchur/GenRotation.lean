/-
The rotation operators of the generalized Frobenius–Schur indicators: the rules that hold in
every pivotal category.
-/
import Canon.FrobeniusSchur.Generalized
import Canon.Lemmas.Center.Rotate
import Canon.Lemmas.DrinfeldCenter.TwistKink
import Canon.Lemmas.FrobeniusSchur.CenterTurn
import Canon.Lemmas.FrobeniusSchur.Rotation
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Rules for the rotations of the generalized Frobenius–Schur indicators

Let `C` be a pivotal category, `X` an object of its Drinfeld centre and `V` an object of `C`.
The rotation `FrobeniusSchur.genIndicator.rotate X V m` turns the first tensor factor of a
morphism `X ⟶ V^{⊗m}` around `X` to the last place, and `rotateInv` turns the last one to the
first place.

* For the unit object of the centre the rotation is the rotation of the Frobenius–Schur
  indicators (`genIndicator.rotate_unit_succ`, `genIndicator_unit_one`), and for `m = 0` the
  two rotations send the identity of the unit object to the two dimensions of `V`
  (`genIndicator.rotate_unit_zero`, `genIndicator.rotateInv_unit_zero`).
* With at least one tensor factor the reverse rotation is the inverse of the rotation
  (`genIndicator.rotateInv_rotate_succ`, `genIndicator.rotate_rotateInv_succ`), so that the
  operators `E^{(m,l)}` are the integer powers of the rotation
  (`genIndicator.rotationPow_succ_add`).  For `m = 0` the reverse loop of `V` is the loop of
  the dual of `V` (`genIndicator.rotateInv_zero_eq_rotate_rightDual`,
  `genIndicator_zero_neg_natCast`).
* The full turn: the `m`-th power of the rotation on `Hom(X, V^{⊗m})` is composition with the
  inverse of the twist of `X` in the centre (`genIndicator.iterate_rotate_self`,
  `genIndicator.rotation_pow_self`), so that `ν^X_{m,l+m}(V) = θ_X⁻¹ · ν^X_{m,l}(V)` when the
  twist of `X` is a scalar (`genIndicator_add_self`).
* The rotation is natural in the object of the centre (`genIndicator.rotate_comp`).
* `ν^X_{m,0}(V)` is the dimension of `Hom(X, V^{⊗m})` (`genIndicator_natCast_zero`).
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace FrobeniusSchur

universe w v u

open CategoryTheory MonoidalCategory TensorCat BraidRep

section Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace genIndicator

/-- A planar identity behind `rotate_unit_succ`: the reassociation can be applied before or
after the evaluation. -/
theorem rotate_unit_aux (V W T : C) (c : 𝟙_ C ⟶ (Vᘁ : C) ⊗ W) (j : W ⟶ V)
    (f : 𝟙_ C ⟶ V ⊗ T) (s : T ⊗ V ⟶ V ⊗ T) :
    (λ_ (𝟙_ C)).inv ≫ (c ≫ (Vᘁ : C) ◁ j) ▷ 𝟙_ C ≫ (α_ (Vᘁ : C) V (𝟙_ C)).hom ≫
      (Vᘁ : C) ◁ (((ρ_ V).hom ≫ (λ_ V).inv) ≫ f ▷ V ≫ (α_ V T V).hom ≫ V ◁ s) ≫
      (α_ (Vᘁ : C) V (V ⊗ T)).inv ≫ ε_ V (Vᘁ : C) ▷ (V ⊗ T) ≫
      (λ_ (V ⊗ T)).hom =
    (c ≫ (Vᘁ : C) ◁ j ≫ ((ρ_ (Vᘁ : C)).inv ≫ (Vᘁ : C) ◁ f ≫ (α_ (Vᘁ : C) V T).inv ≫
      ε_ V (Vᘁ : C) ▷ T ≫ (λ_ T).hom) ▷ V) ≫ s := by
  calc
    _ = 𝟙 _ ⊗≫ c ⊗≫ (Vᘁ : C) ◁ j ⊗≫ (Vᘁ : C) ◁ f ▷ V ⊗≫
        (((Vᘁ : C) ⊗ V) ◁ s ≫ ε_ V (Vᘁ : C) ▷ (V ⊗ T)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ c ⊗≫ (Vᘁ : C) ◁ j ⊗≫ (Vᘁ : C) ◁ f ▷ V ⊗≫
        (ε_ V (Vᘁ : C) ▷ (T ⊗ V) ≫ 𝟙_ C ◁ s) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

variable [PivotalCategoryB C]

/-- For the unit object of the centre and `n + 1` tensor factors, the rotation around `X` is the
rotation `rotate` of the Frobenius–Schur indicators followed by the reassociation. -/
theorem rotate_unit_succ (V : C) (n : ℕ) (f : 𝟙_ C ⟶ V ⊗ tensorPow V n) :
    rotate (𝟙_ (Center C)) V (n + 1) f = FrobeniusSchur.rotate f ≫ (tensorPowShift V n).hom := by
  have hβ : ((𝟙_ (Center C)).2.β V).inv = (ρ_ V).hom ≫ (λ_ V).inv := by
    rw [Center.tensorUnit_β]; rfl
  have hs : (tensorPowShift V (n + 1)).hom =
      (α_ V (tensorPow V n) V).hom ≫ V ◁ (tensorPowShift V n).hom := rfl
  unfold rotate FrobeniusSchur.rotate
  rw [hβ, hs]
  exact rotate_unit_aux V _ (tensorPow V n) _ _ f (tensorPowShift V n).hom

/-- For the unit object of the centre and no tensor factor, the rotation sends the identity of
the unit object to the dimension of `V`: the loop closed by the left trace. -/
theorem rotate_unit_zero (V : C) :
    rotate (𝟙_ (Center C)) V 0 (𝟙 (𝟙_ C)) = PivotalCategoryB.dim V := by
  have hβ : ((𝟙_ (Center C)).2.β V).inv = (ρ_ V).hom ≫ (λ_ V).inv := by
    rw [Center.tensorUnit_β]; rfl
  have hs : (tensorPowShift V 0).hom = (λ_ V).hom ≫ (ρ_ V).inv := rfl
  unfold rotate PivotalCategoryB.dim PivotalCategoryB.leftTrace
  rw [hβ, hs]
  show (λ_ (𝟙_ C)).inv ≫
      (η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ (PivotalCategoryB.pivotalIso V).inv) ▷ 𝟙_ C ≫
      (α_ (Vᘁ : C) V (𝟙_ C)).hom ≫
      (Vᘁ : C) ◁ (((ρ_ V).hom ≫ (λ_ V).inv) ≫ 𝟙 (𝟙_ C) ▷ V ≫ (λ_ V).hom ≫ (ρ_ V).inv) ≫
      (α_ (Vᘁ : C) V (𝟙_ C)).inv ≫ ε_ V (Vᘁ : C) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = _
  rw [Category.comp_id]
  monoidal

/-- For the unit object of the centre and no tensor factor, the reverse rotation sends the
identity of the unit object to the right trace of the identity of `V`: the loop closed on the
other side. -/
theorem rotateInv_unit_zero (V : C) :
    rotateInv (𝟙_ (Center C)) V 0 (𝟙 (𝟙_ C)) = PivotalCategoryB.rightTrace (𝟙 V) := by
  have hβ : ((𝟙_ (Center C)).2.β V).hom = (λ_ V).hom ≫ (ρ_ V).inv := by
    rw [Center.tensorUnit_β]; rfl
  have hs : (tensorPowShift V 0).inv = (ρ_ V).hom ≫ (λ_ V).inv := rfl
  unfold rotateInv PivotalCategoryB.rightTrace
  rw [hβ, hs]
  show (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η_ V (Vᘁ : C) ≫ (α_ (𝟙_ C) V (Vᘁ : C)).inv ≫
      (((λ_ V).hom ≫ (ρ_ V).inv) ≫ V ◁ 𝟙 (𝟙_ C) ≫ (ρ_ V).hom ≫ (λ_ V).inv) ▷ (Vᘁ : C) ≫
      (α_ (𝟙_ C) V (Vᘁ : C)).hom ≫
      𝟙_ C ◁ ((PivotalCategoryB.pivotalIso V).hom ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)) ≫
      (ρ_ (𝟙_ C)).hom = _
  rw [Category.id_comp]
  monoidal

end genIndicator

end Unit

section Inverse

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace genIndicator

/-- A planar identity behind `rotate_succ`: the reassociation can be applied before or after
the evaluation. -/
theorem rotate_succ_aux (V T X : C) (c : 𝟙_ C ⟶ (Vᘁ : C) ⊗ V) (r : V ⊗ X ⟶ X ⊗ V)
    (f : X ⟶ V ⊗ T) (s : T ⊗ V ⟶ V ⊗ T) :
    (λ_ X).inv ≫ c ▷ X ≫ (α_ (Vᘁ : C) V X).hom ≫
      (Vᘁ : C) ◁ (r ≫ f ▷ V ≫ (α_ V T V).hom ≫ V ◁ s) ≫
      (α_ (Vᘁ : C) V (V ⊗ T)).inv ≫ ε_ V (Vᘁ : C) ▷ (V ⊗ T) ≫ (λ_ (V ⊗ T)).hom =
    ((λ_ X).inv ≫ c ▷ X ≫ (α_ (Vᘁ : C) V X).hom ≫
      (Vᘁ : C) ◁ (r ≫ f ▷ V ≫ (α_ V T V).hom) ≫
      (α_ (Vᘁ : C) V (T ⊗ V)).inv ≫ ε_ V (Vᘁ : C) ▷ (T ⊗ V) ≫ (λ_ (T ⊗ V)).hom) ≫ s := by
  calc
    _ = 𝟙 _ ⊗≫ c ▷ X ⊗≫ (Vᘁ : C) ◁ r ⊗≫ (Vᘁ : C) ◁ f ▷ V ⊗≫
        (((Vᘁ : C) ⊗ V) ◁ s ≫ ε_ V (Vᘁ : C) ▷ (V ⊗ T)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ c ▷ X ⊗≫ (Vᘁ : C) ◁ r ⊗≫ (Vᘁ : C) ◁ f ▷ V ⊗≫
        (ε_ V (Vᘁ : C) ▷ (T ⊗ V) ≫ 𝟙_ C ◁ s) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

variable [PivotalCategoryB C]

/-- For `m + 1` tensor factors the rotation is the bijection `HalfBraiding.rotateEquiv`, for the
two-sided dual `Vᘁ` that the pivotal structure gives, followed by the reassociation. -/
theorem rotate_succ (X : Center C) (V : C) (m : ℕ) (f : X.1 ⟶ V ⊗ tensorPow V m) :
    rotate X V (m + 1) f =
      @HalfBraiding.rotateEquiv C _ _ X.1 X.2 V (Vᘁ : C) (tensorPow V m) _
        (PivotalCategoryB.leftDualPairing V) f ≫ (tensorPowShift V m).hom := by
  have hs : (tensorPowShift V (m + 1)).hom =
      (α_ V (tensorPow V m) V).hom ≫ V ◁ (tensorPowShift V m).hom := rfl
  rw [HalfBraiding.rotateEquiv_apply, PivotalCategoryB.leftDualPairing_coevaluation]
  unfold rotate
  rw [hs]
  exact rotate_succ_aux V (tensorPow V m) X.1 _ _ f (tensorPowShift V m).hom

/-- For `m + 1` tensor factors the reverse rotation is the reassociation followed by the inverse
of the bijection `HalfBraiding.rotateEquiv`. -/
theorem rotateInv_succ (X : Center C) (V : C) (m : ℕ) (g : X.1 ⟶ V ⊗ tensorPow V m) :
    rotateInv X V (m + 1) g =
      (@HalfBraiding.rotateEquiv C _ _ X.1 X.2 V (Vᘁ : C) (tensorPow V m) _
        (PivotalCategoryB.leftDualPairing V)).symm (g ≫ (tensorPowShift V m).inv) := by
  have hs : (tensorPowShift V (m + 1)).inv =
      V ◁ (tensorPowShift V m).inv ≫ (α_ V (tensorPow V m) V).inv := rfl
  rw [HalfBraiding.rotateEquiv_symm_apply, PivotalCategoryB.leftDualPairing_evaluation]
  unfold rotateInv
  rw [hs]
  simp [tensorPow]

/-- With at least one tensor factor, the reverse rotation undoes the rotation. -/
theorem rotateInv_rotate_succ (X : Center C) (V : C) (m : ℕ)
    (f : X.1 ⟶ tensorPow V (m + 1)) :
    rotateInv X V (m + 1) (rotate X V (m + 1) f) = f := by
  refine (rotateInv_succ X V m _).trans ?_
  refine (congrArg _ (congrArg (· ≫ (tensorPowShift V m).inv) (rotate_succ X V m f))).trans ?_
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact Equiv.symm_apply_apply _ _

/-- With at least one tensor factor, the rotation undoes the reverse rotation. -/
theorem rotate_rotateInv_succ (X : Center C) (V : C) (m : ℕ)
    (f : X.1 ⟶ tensorPow V (m + 1)) :
    rotate X V (m + 1) (rotateInv X V (m + 1) f) = f := by
  refine (rotate_succ X V m _).trans ?_
  refine (congrArg (· ≫ (tensorPowShift V m).hom)
    (congrArg _ (rotateInv_succ X V m f))).trans ?_
  simp only [Equiv.apply_symm_apply]
  exact (Category.assoc f _ _).trans
    ((congrArg (f ≫ ·) (tensorPowShift V m).inv_hom_id).trans (Category.comp_id f))

/-- For `m = 0` the reverse loop of `V` around `X` is the loop of the dual `Vᘁ` around `X`. -/
theorem rotateInv_zero_eq_rotate_rightDual (X : Center C) (V : C) (f : X.1 ⟶ 𝟙_ C) :
    rotateInv X V 0 f = rotate X (Vᘁ : C) 0 f := by
  have hj : rightAdjointMate (PivotalCategoryB.pivotalIso V).hom =
      (PivotalCategoryB.pivotalIso (Vᘁ : C)).inv := by
    rw [← cancel_epi (PivotalCategoryB.pivotalIso (Vᘁ : C)).hom,
      PivotalCategoryB.pivotalIso_rightDual_hom_comp, Iso.hom_inv_id]
  have hη : η_ V (Vᘁ : C) ≫ (PivotalCategoryB.pivotalIso V).hom ▷ (Vᘁ : C) =
      η_ ((Vᘁ : C)ᘁ : C) (((Vᘁ : C)ᘁ : C)ᘁ : C) ≫
        ((Vᘁ : C)ᘁ : C) ◁ (PivotalCategoryB.pivotalIso (Vᘁ : C)).inv := by
    rw [← hj, coevaluation_comp_rightAdjointMate]
  have hs := X.2.whiskerLeft_comp_β (η_ V (Vᘁ : C))
  have hinv : (tensorPowShift V 0).inv = (ρ_ V).hom ≫ (λ_ V).inv := rfl
  have hhom : (tensorPowShift (Vᘁ : C) 0).hom = (λ_ (Vᘁ : C)).hom ≫ (ρ_ (Vᘁ : C)).inv := rfl
  unfold rotateInv rotate
  rw [hinv, hhom]
  show _ = (λ_ X.1).inv ≫
    (η_ ((Vᘁ : C)ᘁ : C) (((Vᘁ : C)ᘁ : C)ᘁ : C) ≫
      ((Vᘁ : C)ᘁ : C) ◁ (PivotalCategoryB.pivotalIso (Vᘁ : C)).inv) ▷ X.1 ≫
    (α_ ((Vᘁ : C)ᘁ : C) (Vᘁ : C) X.1).hom ≫
    ((Vᘁ : C)ᘁ : C) ◁ ((X.2.β (Vᘁ : C)).inv ≫ f ▷ (Vᘁ : C) ≫
      (λ_ (Vᘁ : C)).hom ≫ (ρ_ (Vᘁ : C)).inv) ≫
    (α_ ((Vᘁ : C)ᘁ : C) (Vᘁ : C) (𝟙_ C)).inv ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ▷ (𝟙_ C) ≫
    (λ_ (𝟙_ C)).hom
  rw [← hη]
  calc
    _ = (ρ_ X.1).inv ≫ (X.1 ◁ η_ V (Vᘁ : C) ≫ (α_ X.1 V (Vᘁ : C)).inv ≫
          (X.2.β V).hom ▷ (Vᘁ : C) ≫ (α_ V X.1 (Vᘁ : C)).hom) ⊗≫ V ◁ f ▷ (Vᘁ : C) ⊗≫
          (PivotalCategoryB.pivotalIso V).hom ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ V (Vᘁ : C) ▷ X.1 ⊗≫
          (V ◁ ((X.2.β (Vᘁ : C)).inv ≫ f ▷ (Vᘁ : C)) ≫
            (PivotalCategoryB.pivotalIso V).hom ▷ (𝟙_ C ⊗ (Vᘁ : C))) ⊗≫
          ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) := by
      rw [hs]; monoidal
    _ = 𝟙 _ ⊗≫ η_ V (Vᘁ : C) ▷ X.1 ⊗≫
          ((PivotalCategoryB.pivotalIso V).hom ▷ ((Vᘁ : C) ⊗ X.1) ≫
            ((Vᘁ : C)ᘁ : C) ◁ ((X.2.β (Vᘁ : C)).inv ≫ f ▷ (Vᘁ : C))) ⊗≫
          ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

end genIndicator

end Inverse

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C]

namespace genIndicator

/-- **The full turn for one tensor factor.**  Rotating the only tensor factor of a morphism
`f : X ⟶ V^{⊗1}` once around `X` composes `f` with the inverse of the twist of `X` in the
Drinfeld centre, for the pivotal structure that the centre inherits from `C`. -/
theorem rotate_one_eq_twist_inv_comp (X : DrinfeldCenter C) (V : C)
    (f : (DrinfeldCenter.forget C).obj X ⟶ tensorPow V 1) :
    rotate X V 1 f =
      (DrinfeldCenter.forget C).map ((pivotalTwist (DrinfeldCenter C)
        pivotalIso pivotalIso_naturality).inv.app X) ≫ f := by
  have h := @HalfBraiding.rotateEquiv_unit C _ _ ((DrinfeldCenter.forget C).obj X)
    (show Center C from X).2 (((DrinfeldCenter.forget C).obj X)ᘁ : C) V (Vᘁ : C) _
    (PivotalCategoryB.leftDualPairing _) _ (PivotalCategoryB.leftDualPairing V)
    ((show (DrinfeldCenter.forget C).obj X ⟶ V ⊗ 𝟙_ C from f) ≫ (ρ_ V).hom)
    (PivotalCategoryB.matesAgree _)
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  refine (rotate_succ (show Center C from X) V 0 f).trans ?_
  refine (congrArg (· ≫ (tensorPowShift V 0).hom) h).trans ?_
  rw [DrinfeldCenter.forget_map_pivotalTwist_inv_app]
  have key : ∀ {A B : C} (t : A ⟶ B) (g : B ⟶ V ⊗ 𝟙_ C),
      (t ≫ (g ≫ (ρ_ V).hom) ≫ (λ_ V).inv) ≫ (λ_ V).hom ≫ (ρ_ V).inv = t ≫ g := by
    intro A B t g
    simp
  exact key _ f

/-- **The full turn.**  For every `m`, turning each of the `m` tensor factors of a morphism
`f : X ⟶ V^{⊗m}` once around `X`, that is applying the rotation `m` times, composes `f` with the
inverse of the twist of `X` in the Drinfeld centre.  For `m = 0` this says that the twist of
`X` acts trivially on the morphisms from `X` to the unit object. -/
theorem iterate_rotate_self (X : DrinfeldCenter C) (V : C) (m : ℕ)
    (f : (DrinfeldCenter.forget C).obj X ⟶ tensorPow V m) :
    (rotate X V m)^[m] f =
      (DrinfeldCenter.forget C).map ((pivotalTwist (DrinfeldCenter C)
        pivotalIso pivotalIso_naturality).inv.app X) ≫ f := by
  rw [DrinfeldCenter.forget_map_pivotalTwist_inv_app]
  exact iterate_rotate_eq_leftPartialTrace_comp (show Center C from X) V m f

end genIndicator

end Twist

section Natural

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

namespace genIndicator

/-- The rotation is natural in the object of the centre: for a morphism `φ : Y ⟶ X` of the
centre, rotating `φ ≫ g` around `Y` is `φ` followed by the rotation of `g` around `X`. -/
theorem rotate_comp {X Y : Center C} (φ : Y ⟶ X) (V : C) (m : ℕ) (g : X.1 ⟶ tensorPow V m) :
    rotate Y V m (φ.f ≫ g) = φ.f ≫ rotate X V m g := by
  have h : (Y.2.β V).inv ≫ φ.f ▷ V = V ◁ φ.f ≫ (X.2.β V).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, φ.comm]
  unfold rotate
  generalize tensorPowShift V m = s
  generalize η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ (PivotalCategoryB.pivotalIso V).inv = c
  calc
    _ = 𝟙 _ ⊗≫ c ▷ Y.1 ⊗≫ (Vᘁ : C) ◁ ((Y.2.β V).inv ≫ φ.f ▷ V) ⊗≫ (Vᘁ : C) ◁ g ▷ V ⊗≫
          (Vᘁ : C) ◁ s.hom ⊗≫ ε_ V (Vᘁ : C) ▷ tensorPow V m ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (c ▷ Y.1 ≫ ((Vᘁ : C) ⊗ V) ◁ φ.f) ⊗≫ (Vᘁ : C) ◁ (X.2.β V).inv ⊗≫
          (Vᘁ : C) ◁ g ▷ V ⊗≫ (Vᘁ : C) ◁ s.hom ⊗≫ ε_ V (Vᘁ : C) ▷ tensorPow V m ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ φ.f ≫ c ▷ X.1) ⊗≫ (Vᘁ : C) ◁ (X.2.β V).inv ⊗≫
          (Vᘁ : C) ◁ g ▷ V ⊗≫ (Vᘁ : C) ◁ s.hom ⊗≫ ε_ V (Vᘁ : C) ▷ tensorPow V m ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

end genIndicator

end Natural

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

namespace genIndicator

/-- For a natural number `n` the operator `E^{(m,n)}` is the `n`-th power of the rotation. -/
theorem rotationPow_natCast (X : Center C) (V : C) (m n : ℕ) :
    rotationPow k X V m n = rotation k X V m ^ n := by
  simp [rotationPow]

/-- For a natural number `n` the operator `E^{(m,-n)}` is the `n`-th power of the reverse
rotation. -/
theorem rotationPow_neg_natCast (X : Center C) (V : C) (m n : ℕ) :
    rotationPow k X V m (-(n : ℤ)) = rotationInv k X V m ^ n := by
  rcases n with _ | n
  · simp [rotationPow]
  · have h : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
    rw [rotationPow, if_neg h, neg_neg, Int.toNat_natCast]

/-- With at least one tensor factor, the reverse rotation operator is a left inverse of the
rotation operator. -/
theorem rotationInv_mul_rotation_succ (X : Center C) (V : C) (m : ℕ) :
    rotationInv k X V (m + 1) * rotation k X V (m + 1) = 1 :=
  LinearMap.ext fun f => rotateInv_rotate_succ X V m f

/-- With at least one tensor factor, the reverse rotation operator is a right inverse of the
rotation operator. -/
theorem rotation_mul_rotationInv_succ (X : Center C) (V : C) (m : ℕ) :
    rotation k X V (m + 1) * rotationInv k X V (m + 1) = 1 :=
  LinearMap.ext fun f => rotate_rotateInv_succ X V m f

/-- With at least one tensor factor, the operators `E^{(m,l)}` are the integer powers of the
rotation operator: `E^{(m,l+l')} = E^{(m,l)} E^{(m,l')}` for all integers `l` and `l'`. -/
theorem rotationPow_succ_add (X : Center C) (V : C) (m : ℕ) (l l' : ℤ) :
    rotationPow k X V (m + 1) (l + l') =
      rotationPow k X V (m + 1) l * rotationPow k X V (m + 1) l' := by
  let u : (Module.End k (X.1 ⟶ tensorPow V (m + 1)))ˣ :=
    ⟨rotation k X V (m + 1), rotationInv k X V (m + 1),
      rotation_mul_rotationInv_succ k X V m, rotationInv_mul_rotation_succ k X V m⟩
  have key : ∀ n : ℤ, rotationPow k X V (m + 1) n =
      ((u ^ n : (Module.End k (X.1 ⟶ tensorPow V (m + 1)))ˣ) :
        Module.End k (X.1 ⟶ tensorPow V (m + 1))) := by
    intro n
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [rotationPow_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    · rw [rotationPow_neg_natCast, zpow_neg, zpow_natCast, ← inv_pow,
        Units.val_pow_eq_pow_val]
      rfl
  rw [key, key, key, zpow_add, Units.val_mul]

end genIndicator

/-- For `m ≥ 0` the indicator is the trace of `E^{(m,l)}` on `Hom(X, V^{⊗m})`. -/
theorem genIndicator_natCast (X : Center C) (V : C) (m : ℕ) (l : ℤ) :
    genIndicator k X V m l = LinearMap.trace k _ (genIndicator.rotationPow k X V m l) :=
  rfl

/-- For `m < 0` the indicator of `V` at `(m, l)` is the indicator of the dual at `(-m, -l)`. -/
theorem genIndicator_neg_succ (X : Center C) (V : C) (m : ℕ) (l : ℤ) :
    genIndicator k X V (-((m + 1 : ℕ) : ℤ)) l =
      genIndicator k X (Vᘁ : C) ((m + 1 : ℕ) : ℤ) (-l) :=
  rfl

/-- `ν^X_{m,0}(V)` is the dimension of `Hom(X, V^{⊗m})`. -/
theorem genIndicator_natCast_zero (X : Center C) (V : C) (m : ℕ) :
    genIndicator k X V m 0 = (Module.finrank k (X.1 ⟶ tensorPow V m) : k) := by
  rw [genIndicator_natCast]
  have h1 : genIndicator.rotationPow k X V m 0 = 1 := by simp [genIndicator.rotationPow]
  rw [h1]
  by_cases hfin : Module.Finite k (X.1 ⟶ tensorPow V m)
  · exact LinearMap.trace_one k _
  · rw [Module.finrank_of_not_finite hfin, Nat.cast_zero, LinearMap.trace, dif_neg,
      LinearMap.zero_apply]
    rintro ⟨s, ⟨b⟩⟩
    exact hfin (Module.Finite.of_basis b)

/-- For `m = 0` and `l ≤ 0` the indicator of `V` is the indicator of the dual at `-l`:
`ν^X_{0,-n}(V) = ν^X_{0,n}(Vᘁ)`. -/
theorem genIndicator_zero_neg_natCast (X : Center C) (V : C) (n : ℕ) :
    genIndicator k X V 0 (-(n : ℤ)) = genIndicator k X (Vᘁ : C) 0 n := by
  have h : genIndicator.rotationInv k X V 0 = genIndicator.rotation k X (Vᘁ : C) 0 :=
    LinearMap.ext fun f => genIndicator.rotateInv_zero_eq_rotate_rightDual X V f
  show LinearMap.trace k _ (genIndicator.rotationPow k X V 0 (-(n : ℤ))) =
    LinearMap.trace k _ (genIndicator.rotationPow k X (Vᘁ : C) 0 n)
  rw [genIndicator.rotationPow_neg_natCast, genIndicator.rotationPow_natCast, h]
  rfl

namespace genIndicator

/-- For the unit object of the centre the rotation operator on `Hom(𝟙, V^{⊗(n+1)})` is the
rotation operator of the Frobenius–Schur indicators. -/
theorem rotation_unit_succ (V : C) (n : ℕ) :
    rotation k (𝟙_ (Center C)) V (n + 1) = FrobeniusSchur.rotation k V (n + 1) :=
  LinearMap.ext fun f => rotate_unit_succ V n f

end genIndicator

/-- For the unit object of the centre, `ν^𝟙_{n,1}(V)` is the Frobenius–Schur indicator `ν_n(V)`,
for `n ≥ 1`. -/
theorem genIndicator_unit_one (V : C) (n : ℕ) :
    genIndicator k (𝟙_ (Center C)) V ((n + 1 : ℕ) : ℤ) 1 = indicator k (n + 1) V := by
  show LinearMap.trace k _ (genIndicator.rotationPow k (𝟙_ (Center C)) V (n + 1) 1) = _
  have h : genIndicator.rotationPow k (𝟙_ (Center C)) V (n + 1) 1 =
      FrobeniusSchur.rotation k V (n + 1) := by
    rw [← genIndicator.rotation_unit_succ]
    simp [genIndicator.rotationPow]
  rw [h]
  rfl

end Linear

section FullTurn

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]

namespace genIndicator

/-- The `m`-th power of the rotation operator on `Hom(X, V^{⊗m})` is composition with the
inverse of the twist of `X` in the Drinfeld centre: `(E_{X,V}^{(m,1)})^m = (θ_X⁻¹ ≫ ·)`. -/
theorem rotation_pow_self (X : DrinfeldCenter C) (V : C) (m : ℕ) :
    rotation k X V m ^ m =
      Linear.leftComp k (tensorPow V m)
        ((DrinfeldCenter.forget C).map ((pivotalTwist (DrinfeldCenter C)
          pivotalIso pivotalIso_naturality).inv.app X)) := by
  ext f
  rw [Module.End.pow_apply]
  exact iterate_rotate_self X V m f

end genIndicator

/-- **Full turns multiply the indicator by the inverse twist.**  If the inverse of the twist of
`X` in the Drinfeld centre is the scalar `c`, then `ν^X_{m,l+m}(V) = c · ν^X_{m,l}(V)` for every
`m ≥ 1` and every integer `l`. -/
theorem genIndicator_add_self (X : DrinfeldCenter C) (V : C) (m : ℕ) (l : ℤ) (c : k)
    (hc : (DrinfeldCenter.forget C).map ((pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality).inv.app X) =
      c • 𝟙 ((DrinfeldCenter.forget C).obj X)) :
    genIndicator k X V ((m + 1 : ℕ) : ℤ) (l + ((m + 1 : ℕ) : ℤ)) =
      c * genIndicator k X V ((m + 1 : ℕ) : ℤ) l := by
  have h1 : genIndicator.rotationPow k (show Center C from X) V (m + 1) ((m + 1 : ℕ) : ℤ) =
      c • (1 : Module.End k ((show Center C from X).1 ⟶ tensorPow V (m + 1))) := by
    rw [genIndicator.rotationPow_natCast]
    refine (genIndicator.rotation_pow_self k X V (m + 1)).trans ?_
    rw [hc]
    ext f
    simp
    rfl
  show LinearMap.trace k _ (genIndicator.rotationPow k (show Center C from X) V (m + 1)
      (l + ((m + 1 : ℕ) : ℤ))) =
    c * LinearMap.trace k _ (genIndicator.rotationPow k (show Center C from X) V (m + 1) l)
  rw [genIndicator.rotationPow_succ_add, h1, mul_smul_comm, mul_one, map_smul, smul_eq_mul]

end FullTurn

end FrobeniusSchur
