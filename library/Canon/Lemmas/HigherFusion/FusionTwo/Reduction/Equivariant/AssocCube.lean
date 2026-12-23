/-
The cube of a module transformation between the two iterated actions.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.AssocSide

/-!
# Module transformations against the associativity

* `HigherFusion.Reduction.transformation_assoc_cube`: the equation at `(c, d, X)` as a cube.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

/-- A prism read as a cube between the inverses of its two ends. -/
theorem prism_cube {B : Type u} [Bicategory.{w, v} B]
    {P₁ Q₁ R₁ S₁ T₁ P₂ Q₂ R₂ S₂ T₂ : B}
    {a₁ : P₁ ⟶ Q₁} {c₁ : Q₁ ⟶ R₁} {d₁ : R₁ ⟶ T₁} {e₁ : P₁ ⟶ S₁} {h₁ : S₁ ⟶ T₁}
    {a₂ : P₂ ⟶ Q₂} {c₂ : Q₂ ⟶ R₂} {d₂ : R₂ ⟶ T₂} {e₂ : P₂ ⟶ S₂} {h₂ : S₂ ⟶ T₂}
    {p : P₁ ⟶ P₂} {q : Q₁ ⟶ Q₂} {r : R₁ ⟶ R₂} {s : S₁ ⟶ S₂} {t : T₁ ⟶ T₂}
    (ω : e₁ ≫ h₁ ≅ a₁ ≫ c₁ ≫ d₁) (ω' : e₂ ≫ h₂ ≅ a₂ ≫ c₂ ≫ d₂)
    (N : h₁ ≫ t ≅ s ≫ h₂) (Se : e₁ ≫ s ≅ p ≫ e₂) (Sd : d₁ ≫ t ≅ r ≫ d₂)
    (Sc : c₁ ≫ r ≅ q ≫ c₂) (Sa : p ≫ a₂ ≅ a₁ ≫ q)
    (hθ : e₁ ◁ N.inv ⊗≫ ω.hom ▷ t ⊗≫ (a₁ ≫ c₁) ◁ Sd.hom ⊗≫ a₁ ◁ Sc.hom ▷ d₂ =
      𝟙 _ ⊗≫ Se.hom ▷ h₂ ⊗≫ p ◁ ω'.hom ⊗≫ Sa.hom ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _) :
    SquareComm (pasteNat (α_ a₁ c₁ d₁ ≪≫ ω.symm) N)
      (pasteNat (sqVPaste Sa.symm Sc) (α_ a₂ c₂ d₂ ≪≫ ω'.symm)) Se.hom Sd.hom := by
  unfold SquareComm
  simp only [pasteNat, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (a₁ ≫ c₁) ◁ Sd.hom ⊗≫ a₁ ◁ Sc.hom ▷ d₂ ⊗≫ Sa.inv ▷ (c₂ ≫ d₂) ⊗≫
          p ◁ ω'.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ω.inv ▷ t ⊗≫ e₁ ◁ N.hom ⊗≫
          (e₁ ◁ N.inv ⊗≫ ω.hom ▷ t ⊗≫ (a₁ ≫ c₁) ◁ Sd.hom ⊗≫ a₁ ◁ Sc.hom ▷ d₂) ⊗≫
          Sa.inv ▷ (c₂ ≫ d₂) ⊗≫ p ◁ ω'.inv ⊗≫ 𝟙 _ := by
      symm
      calc
        _ = 𝟙 _ ⊗≫ ω.inv ▷ t ⊗≫ e₁ ◁ (N.hom ≫ N.inv) ⊗≫ ω.hom ▷ t ⊗≫
              (a₁ ≫ c₁) ◁ Sd.hom ⊗≫ a₁ ◁ Sc.hom ▷ d₂ ⊗≫
              Sa.inv ▷ (c₂ ≫ d₂) ⊗≫ p ◁ ω'.inv ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ (ω.inv ≫ ω.hom) ▷ t ⊗≫ (a₁ ≫ c₁) ◁ Sd.hom ⊗≫ a₁ ◁ Sc.hom ▷ d₂ ⊗≫
              Sa.inv ▷ (c₂ ≫ d₂) ⊗≫ p ◁ ω'.inv ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
        _ = _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ ω.inv ▷ t ⊗≫ e₁ ◁ N.hom ⊗≫ Se.hom ▷ h₂ ⊗≫ p ◁ ω'.hom ⊗≫
          (Sa.hom ≫ Sa.inv) ▷ (c₂ ≫ d₂) ⊗≫ p ◁ ω'.inv ⊗≫ 𝟙 _ := by rw [hθ]; bicategory
    _ = 𝟙 _ ⊗≫ ω.inv ▷ t ⊗≫ e₁ ◁ N.hom ⊗≫ Se.hom ▷ h₂ ⊗≫
          p ◁ (ω'.hom ≫ ω'.inv) ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The image of a cell against its legs, with the first pair of legs split. -/
theorem mapSquare_split {D : Type u₁} [Bicategory.{w₁, v₁} D] (P : B ⥤ᵖ D) {p q r t s : B}
    {f : p ⟶ q} {g : q ⟶ r} {h : r ⟶ t} {e : p ⟶ s} {l : s ⟶ t} (ω : e ≫ l ≅ f ≫ g ≫ h) :
    P.mapSquare (α_ f g h ≪≫ ω.symm) =
      whiskerRightIso (P.mapComp f g) (P.map h) ≪≫ α_ _ _ _ ≪≫
        ((P.mapComp e l).symm ≪≫ P.map₂Iso ω ≪≫ P.mapComp₃ f g h).symm := by
  ext
  change (P.mapComp (f ≫ g) h).inv ≫ P.map₂ ((α_ f g h).hom ≫ ω.inv) ≫ (P.mapComp e l).hom = _
  simp [Pseudofunctor.mapComp₃, P.map₂_associator]

/-- The cell of a composite against two pasted ones, as in a composite of module 2-functors. -/
theorem compCell_eq {P Q R S T U P₁ P₂ R₁ : B} {a : P ⟶ Q} {c₁ : Q ⟶ R} {c₂ : R ⟶ S}
    {cm : Q ⟶ S} {d : S ⟶ T} {d' : T ⟶ U} {eG : P ⟶ P₁} {e' : P₁ ⟶ P₂} {h : P₂ ⟶ U}
    {g₁ : P₁ ⟶ R₁} {g₂ : R₁ ⟶ T} {gc : P₁ ⟶ T} {dR : R ⟶ R₁} (mrg : c₁ ≫ c₂ ≅ cm)
    (mc : gc ≅ g₁ ≫ g₂) (ωG : eG ≫ g₁ ≅ a ≫ c₁ ≫ dR) (n : dR ≫ g₂ ≅ c₂ ≫ d)
    (W : e' ≫ h ≅ g₁ ≫ g₂ ≫ d') :
    α_ a cm (d ≫ d') ≪≫
        (α_ eG e' h ≪≫ whiskerLeftIso eG W ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso ωG (g₂ ≫ d') ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso a (α_ _ _ _ ≪≫ whiskerLeftIso c₁ ((α_ _ _ _).symm ≪≫
            whiskerRightIso n d' ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso mrg (d ≫ d'))).symm =
      pasteNat (whiskerRightIso (whiskerLeftIso a mrg.symm ≪≫ (α_ _ _ _).symm) d ≪≫
          sqVPaste (α_ a c₁ dR ≪≫ ωG.symm) n.symm ≪≫ whiskerLeftIso eG mc.symm)
        (whiskerRightIso mc d' ≪≫ α_ _ _ _ ≪≫ W.symm) := by
  ext
  simp only [pasteNat, sqVPaste, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv]
  symm
  calc
    _ = 𝟙 _ ⊗≫ a ◁ mrg.inv ▷ (d ≫ d') ⊗≫ (a ≫ c₁) ◁ n.inv ▷ d' ⊗≫
          ωG.inv ▷ (g₂ ≫ d') ⊗≫ eG ◁ (mc.inv ≫ mc.hom) ▷ d' ⊗≫ eG ◁ W.inv ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]; bicategory

end CategoryTheory.Bicategory

namespace HigherFusion.Reduction

open ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M}

/-- The square of the action on two identities, with a trivial first cell, is an image. -/
theorem actNat_refl_eq_mapSquare (c : C) {X Y Z W : M} {a : X ⟶ Y} {b : Y ⟶ W} {a' : X ⟶ Z}
    {b' : Z ⟶ W} (n : a ≫ b ≅ a' ≫ b') :
    A.actNat (Iso.refl (𝟙 c ≫ 𝟙 c)) n = (actLeft A c).mapSquare n := by
  have h : idNat (𝟙 c) = Iso.refl (𝟙 c ≫ 𝟙 c) := Iso.ext (by simp [idNat])
  rw [← h]
  exact Iso.ext (actLeft_actNat A c n).symm

/-- The equation of a module transformation at `(c, d, X)`, as a cube. -/
theorem transformation_assoc_cube {F G : ModuleTwoFunctor A A} (θ : Transformation F G) (c d : C)
    (X : M) :
    SquareComm (pasteNat (omegaLeg F X) (θ.trans.naturality (A.assocApp c d X)))
      (pasteNat (assocSide (θ.comparison d X)) (omegaLeg G X))
      (θ.comparison (MC.tensorObj c d) X).hom (θ.comparison c (A.actObj d X)).hom := by
  have h := prism_cube (F.ω c d X) (G.ω c d X) (θ.trans.naturality (A.assocApp c d X))
    (θ.comparison (MC.tensorObj c d) X) (θ.comparison c (A.actObj d X))
    (A.actNat (Iso.refl (𝟙 c ≫ 𝟙 c)) (θ.comparison d X))
    (A.assocIdNat c d (θ.trans.app X)) (θ.assoc_axiom c d X)
  rw [actNat_refl_eq_mapSquare] at h
  exact h

/-- The cell of associativity of a composite module 2-functor, as two pasted ones. -/
theorem omegaLeg_comp (F G : ModuleTwoFunctor A A) {c d : C} (X : M) :
    omegaLeg (c := c) (d := d) (F.comp G) X =
      pasteNat (assocLeg G (F.χApp d X)) (G.toPseudofunctor.mapSquare (omegaLeg F X)) := by
  have hm : A.mergeRight c (G.χApp d (F.obj X)) (G.map (F.χApp d X)) =
      ((actLeft A c).mapComp (G.χApp d (F.obj X)) (G.map (F.χApp d X))).symm :=
    (Iso.ext (actLeft_mapComp_inv A c _ _) : _ = A.mergeRight c _ _).symm
  change α_ _ _ _ ≪≫ (compω F G c d X).symm = pasteNat _ (G.toPseudofunctor.mapSquare
    (α_ _ _ _ ≪≫ (F.ω c d X).symm))
  rw [mapSquare_split]
  refine (compCell_eq (A.mergeRight c (G.χApp d (F.obj X)) (G.map (F.χApp d X)))
    (G.toPseudofunctor.mapComp (A.assocApp c d (F.obj X)) (A.actHom (𝟙 c) (F.χApp d X)))
    (G.ω c d (F.obj X)) (G.χNat (𝟙 c) (F.χApp d X)).symm _).trans ?_
  rw [hm]
  rfl

end HigherFusion.Reduction
