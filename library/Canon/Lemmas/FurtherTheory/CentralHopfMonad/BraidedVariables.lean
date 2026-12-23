/-
The central monad with the variables of the coend braided around each other.
-/
import Canon.Lemmas.CategoryTheory.CentralMonad.OfCentralizer
import Canon.Lemmas.FurtherTheory.CentralHopfMonad.TwistedMonad

/-!
# The central monad with braided variables

In a braided category the double braidings make the identity functor comonoidal. With them the
coends `Z(V)` have a second multiplication, in which `X` and `Y` are braided around each other
before the leg at `X ⊗ Y` is taken, and a second comultiplication.

* `FurtherTheory.CentralHopfMonad.doubleBraiding`: the double braidings of a category that has a
  braiding.
* `FurtherTheory.CentralHopfMonad.braidedMul`: the multiplication, with the laws of a monad.
* `FurtherTheory.CentralHopfMonad.Twist.comul_assoc`: the comultiplication is coassociative.
* `FurtherTheory.CentralHopfMonad.whiskerRight_eq_id`: half-braidings are modules of a twisted
  multiplication only if the twist is trivial.
-/

open CategoryTheory MonoidalCategory CentralMonad

universe v u v' u'

namespace FurtherTheory.CentralHopfMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Three strands can be turned over from either side. -/
theorem halfTwist_eq [BraidedCategory C] (X Y Z : C) :
    (β_ (X ⊗ Y) Z).hom ≫ Z ◁ (β_ X Y).hom =
      (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom := by
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc]
  rw [← BraidedCategory.yang_baxter]

/-- The double braidings of three objects are coassociative. -/
theorem doubleBraiding_coassoc [BraidedCategory C] (X Y Z : C) :
    ((β_ (X ⊗ Y) Z).hom ≫ (β_ Z (X ⊗ Y)).hom) ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ▷ Z =
      (α_ X Y Z).hom ≫ ((β_ X (Y ⊗ Z)).hom ≫ (β_ (Y ⊗ Z) X).hom) ≫
        X ◁ ((β_ Y Z).hom ≫ (β_ Z Y).hom) ≫ (α_ X Y Z).inv := by
  have h : (β_ Z (Y ⊗ X)).hom ≫ (β_ Y X).hom ▷ Z = (α_ Z Y X).inv ≫ (β_ (Z ⊗ Y) X).hom ≫
      X ◁ (β_ Z Y).hom ≫ (α_ X Y Z).inv := by
    rw [reassoc_of% (halfTwist_eq Z Y X)]
    simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [comp_whiskerRight, Category.assoc, ← BraidedCategory.braiding_naturality_right_assoc,
    reassoc_of% (halfTwist_eq X Y Z), MonoidalCategory.whiskerLeft_comp, h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [BraidedCategory.braiding_naturality_left_assoc]

open Classical in
/-- The double braiding of two objects of a category with a braiding, and the identity if it has
none. -/
noncomputable def doubleBraiding (X Y : C) : X ⊗ Y ⟶ X ⊗ Y :=
  if h : Nonempty (BraidedCategory C) then (h.some.braiding X Y).hom ≫ (h.some.braiding Y X).hom
  else 𝟙 _

namespace Twist

variable (C) in
/-- The identity functor is comonoidal with the double braidings. -/
noncomputable def braided : Twist C where
  t := doubleBraiding
  c := 𝟙 _
  natural_left f Y := by
    unfold doubleBraiding
    split_ifs with h
    · let _ := h.some
      change f ▷ Y ≫ (β_ _ _).hom ≫ (β_ _ _).hom = ((β_ _ _).hom ≫ (β_ _ _).hom) ≫ f ▷ Y
      simp
    · simp
  natural_right X _ _ f := by
    unfold doubleBraiding
    split_ifs with h
    · let _ := h.some
      change X ◁ f ≫ (β_ _ _).hom ≫ (β_ _ _).hom = ((β_ _ _).hom ≫ (β_ _ _).hom) ≫ X ◁ f
      simp
    · simp
  coassoc X Y Z := by
    unfold doubleBraiding
    split_ifs with h
    · exact @doubleBraiding_coassoc C _ _ h.some X Y Z
    · simp
  counit_left X := by
    unfold doubleBraiding
    split_ifs with h
    · let _ := h.some
      change ((β_ _ _).hom ≫ (β_ _ _).hom) ≫ 𝟙 _ ▷ X = 𝟙 _
      simp
    · simp
  counit_right X := by
    unfold doubleBraiding
    split_ifs with h
    · let _ := h.some
      change ((β_ _ _).hom ≫ (β_ _ _).hom) ≫ X ◁ 𝟙 _ = 𝟙 _
      simp
    · simp

section Comul

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (θ : Twist C) (F : C ⥤ D)
  (δ : ∀ V W : C, F.obj (V ⊗ W) ⟶ F.obj V ⊗ F.obj W)

/-- A family natural in the first variable stays so after `t`. -/
theorem comul_natural_left
    (nl : ∀ {V V' : C} (f : V ⟶ V') (W : C), δ V W ≫ F.map f ▷ F.obj W = F.map (f ▷ W) ≫ δ V' W)
    {V V' : C} (f : V ⟶ V') (W : C) :
    (F.map (θ.t V W) ≫ δ V W) ≫ F.map f ▷ F.obj W =
      F.map (f ▷ W) ≫ F.map (θ.t V' W) ≫ δ V' W := by
  rw [Category.assoc, nl, ← F.map_comp_assoc, ← F.map_comp_assoc, θ.natural_left]

/-- A family natural in the second variable stays so after `t`. -/
theorem comul_natural_right
    (nr : ∀ (V : C) {W W' : C} (f : W ⟶ W'), δ V W ≫ F.obj V ◁ F.map f = F.map (V ◁ f) ≫ δ V W')
    (V : C) {W W' : C} (f : W ⟶ W') :
    (F.map (θ.t V W) ≫ δ V W) ≫ F.obj V ◁ F.map f =
      F.map (V ◁ f) ≫ F.map (θ.t V W') ≫ δ V W' := by
  rw [Category.assoc, nr, ← F.map_comp_assoc, ← F.map_comp_assoc, θ.natural_right]

/-- A coassociative family stays so after `t`. -/
theorem comul_assoc
    (nl : ∀ {V V' : C} (f : V ⟶ V') (W : C), δ V W ≫ F.map f ▷ F.obj W = F.map (f ▷ W) ≫ δ V' W)
    (nr : ∀ (V : C) {W W' : C} (f : W ⟶ W'), δ V W ≫ F.obj V ◁ F.map f = F.map (V ◁ f) ≫ δ V W')
    (h : ∀ U V W : C, δ (U ⊗ V) W ≫ δ U V ▷ F.obj W ≫ (α_ _ _ _).hom =
      F.map (α_ U V W).hom ≫ δ U (V ⊗ W) ≫ F.obj U ◁ δ V W) (U V W : C) :
    (F.map (θ.t (U ⊗ V) W) ≫ δ (U ⊗ V) W) ≫ (F.map (θ.t U V) ≫ δ U V) ▷ F.obj W ≫
        (α_ _ _ _).hom =
      F.map (α_ U V W).hom ≫ (F.map (θ.t U (V ⊗ W)) ≫ δ U (V ⊗ W)) ≫
        F.obj U ◁ (F.map (θ.t V W) ≫ δ V W) := by
  rw [comp_whiskerRight_assoc, Category.assoc, reassoc_of% (nl (θ.t U V) W), h,
    ← F.map_comp_assoc, θ.coassoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    reassoc_of% (nr U (θ.t V W))]
  simp only [← F.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Comul

end Twist

/-- A functor carries the double braiding with the unit object on the left to an identity. -/
theorem map_doubleBraiding_unit_left {D : Type u'} [Category.{v'} D] (F : C ⥤ D) (V : C) {Y : D}
    (g : F.obj (𝟙_ C ⊗ V) ⟶ Y) : F.map (doubleBraiding (𝟙_ C) V) ≫ g = g := by
  have h : doubleBraiding (𝟙_ C) V = 𝟙 _ := by
    simpa [Twist.braided] using (Twist.braided C).counit_left V
  rw [h, F.map_id, Category.id_comp]

/-- A functor carries the double braiding with the unit object on the right to an identity. -/
theorem map_doubleBraiding_unit_right {D : Type u'} [Category.{v'} D] (F : C ⥤ D) (V : C) {Y : D}
    (g : F.obj (V ⊗ 𝟙_ C) ⟶ Y) : F.map (doubleBraiding V (𝟙_ C)) ≫ g = g := by
  have h : doubleBraiding V (𝟙_ C) = 𝟙 _ := by
    simpa [Twist.braided] using (Twist.braided C).counit_right V
  rw [h, F.map_id, Category.id_comp]

/-- If the action of a half-braiding is a module of the twisted multiplication, then `t` is trivial
on its object. -/
theorem whiskerRight_eq_id (θ : Twist C) (K : ∀ V : C, ConjCoend V) (M : Center C)
    (h : θ.mul K M.1 ≫ actionOfBraiding K M.2 =
      map K (actionOfBraiding K M.2) ≫ actionOfBraiding K M.2) (X Y : C) :
    θ.t X Y ▷ M.1 = 𝟙 _ := by
  let a := actionOfBraiding K M.2
  have ha : θ.braid K M.1 Y ≫ Y ◁ a = a ▷ Y ≫ (M.2.β Y).hom := by
    rw [← θ.u_mul, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h,
      MonoidalCategory.whiskerLeft_comp, u_map_assoc, u_actionOfBraiding]
  rw [← cancel_epi (M.2.β (X ⊗ Y)).hom, Category.comp_id]
  calc
    _ = (K M.1).u (X ⊗ Y) ≫ ((X ⊗ Y) ◁ a ≫ θ.t X Y ▷ M.1) := by
      rw [← u_actionOfBraiding K M.2, Category.assoc]
    _ = 𝟙 _ ⊗≫ ((α_ M.1 X Y).hom ≫ (K M.1).u (X ⊗ Y) ≫ θ.t X Y ▷ (K M.1).T ≫
          (α_ X Y (K M.1).T).hom) ⊗≫ X ◁ Y ◁ a ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (K M.1).u X ▷ Y ⊗≫ X ◁ (θ.braid K M.1 Y ≫ Y ◁ a) ⊗≫ 𝟙 _ := by
      rw [← θ.u_braid]; monoidal
    _ = 𝟙 _ ⊗≫ ((K M.1).u X ≫ X ◁ a) ▷ Y ⊗≫ X ◁ (M.2.β Y).hom ⊗≫ 𝟙 _ := by
      rw [ha]; monoidal
    _ = _ := by
      rw [u_actionOfBraiding, M.2.monoidal]; monoidal

section Legs

variable [RightRigidCategory C]

/-- A morphism out of `∨(X ⊗ Y) ⊗ V ⊗ X ⊗ Y`, composed with the isomorphism
`∨Y ⊗ ∨X ≅ ∨(X ⊗ Y)` and bent twice, is the morphism bent at once. -/
theorem doubleBend_tensor {V W : C} (X Y : C) (k : ((X ⊗ Y)ᘁ : C) ⊗ V ⊗ (X ⊗ Y) ⟶ W) :
    tensorLeftHomEquiv ((V ⊗ X) ⊗ Y) X (Xᘁ : C) (Y ⊗ W)
        (tensorLeftHomEquiv ((Xᘁ : C) ⊗ (V ⊗ X) ⊗ Y) Y (Yᘁ : C) W
          (𝟙 _ ⊗≫ (rightDualTensorIso X Y).inv ▷ (V ⊗ X ⊗ Y) ≫ k)) =
      (α_ V X Y).hom ≫ tensorLeftHomEquiv (V ⊗ X ⊗ Y) (X ⊗ Y) ((X ⊗ Y)ᘁ : C) W k ≫
        (α_ X Y W).hom := by
  dsimp only [tensorLeftHomEquiv, Equiv.coe_fn_mk]
  rw [coevaluation_tensor X Y]
  monoidal

variable (Z : Centralizer C)

/-- The twisted multiplication on the legs. -/
theorem ι_ι_mul (θ : Twist C) (V X Y : C) :
    ((Yᘁ : C) ◁ Z.ι V X) ▷ Y ≫ Z.ι (Z.cowedge V).pt Y ≫ θ.mul Z.conjCoend V =
      𝟙 _ ⊗≫ (rightDualTensorIso X Y).inv ▷ V ▷ (X ⊗ Y) ≫ (((X ⊗ Y)ᘁ : C) ⊗ V) ◁ θ.t X Y ≫
        Z.ι V (X ⊗ Y) := by
  have h : (Yᘁ : C) ◁ ((α_ (Xᘁ : C) (V ⊗ X) Y).inv ≫ Z.leg V X ▷ Y) ≫
      Z.leg (Z.cowedge V).pt Y ≫ θ.mul Z.conjCoend V =
        𝟙 _ ⊗≫ (rightDualTensorIso X Y).inv ▷ (V ⊗ X ⊗ Y) ≫
          ((X ⊗ Y)ᘁ : C) ◁ V ◁ θ.t X Y ≫ Z.leg V (X ⊗ Y) := by
    apply (tensorLeftHomEquiv _ Y (Yᘁ : C) _).injective
    apply (tensorLeftHomEquiv _ X (Xᘁ : C) _).injective
    rw [doubleBend_eq, doubleBend_tensor, tensorLeftHomEquiv_whiskerLeft_comp]
    refine (θ.u_u_mul Z.conjCoend V X Y).trans ?_
    rw [← Category.assoc ((Z.conjCoend V).u _), ← (Z.conjCoend V).u_natural (θ.t X Y)]
    rfl
  dsimp only [Centralizer.leg] at h
  calc
    _ = 𝟙 _ ⊗≫ ((Yᘁ : C) ◁ ((α_ (Xᘁ : C) (V ⊗ X) Y).inv ≫
          ((α_ (Xᘁ : C) V X).inv ≫ Z.ι V X) ▷ Y) ≫
            ((α_ (Yᘁ : C) (Z.cowedge V).pt Y).inv ≫ Z.ι (Z.cowedge V).pt Y) ≫
              θ.mul Z.conjCoend V) := by
      monoidal
    _ = _ := by rw [h]; monoidal

/-- The multiplication with the double braidings on the legs. -/
noncomputable def braidedMul : Z.functor ⋙ Z.functor ⟶ Z.functor where
  app V := (Twist.braided C).mul Z.conjCoend V
  naturality V W f := by
    change Z.map (Z.map f) ≫ _ = _ ≫ Z.map f
    rw [Z.map_eq, Z.map_eq]
    exact (Twist.braided C).mul_naturality Z.conjCoend f

/-- The multiplication with the double braidings is associative. -/
theorem braidedMul_assoc (V : C) :
    Z.functor.map ((braidedMul Z).app V) ≫ (braidedMul Z).app V =
      (braidedMul Z).app (Z.functor.obj V) ≫ (braidedMul Z).app V := by
  change Z.map _ ≫ _ = _
  rw [Z.map_eq]
  exact (Twist.braided C).mul_assoc Z.conjCoend V

variable {Z} (s : Z.Structure)

/-- The unit is the twisted one. -/
theorem η_app_eq (V : C) : s.η.app V = (Twist.braided C).unit Z.conjCoend V := by
  rw [s.η_app]
  simp [ConjCoend.ι, Twist.unit, Twist.braided]

/-- The left unit law. -/
theorem η_braidedMul (V : C) : s.η.app (Z.functor.obj V) ≫ (braidedMul Z).app V = 𝟙 _ := by
  rw [η_app_eq]
  exact (Twist.braided C).unit_mul Z.conjCoend V

/-- The right unit law. -/
theorem map_η_braidedMul (V : C) : Z.functor.map (s.η.app V) ≫ (braidedMul Z).app V = 𝟙 _ := by
  rw [η_app_eq]
  change Z.map _ ≫ _ = _
  rw [Z.map_eq]
  exact (Twist.braided C).map_unit_mul Z.conjCoend V

end Legs

end FurtherTheory.CentralHopfMonad
