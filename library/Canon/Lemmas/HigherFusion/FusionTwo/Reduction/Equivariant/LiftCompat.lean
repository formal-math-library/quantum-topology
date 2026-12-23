/-
The cells of a lift to equivariant objects respect the squares.
-/
import Canon.Lemmas.Bicategory.LiftedComparison
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Forget
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.LiftData

/-!
# The cells of a lift respect the squares

For the data of a lift of a module 2-functor to equivariant objects, the comparison cells of the
pseudofunctor, the naturality cells of the comparison with acting and the cells `ω`, `γ` commute
with the squares: these are the laws of the module transformations of the data.

* `HigherFusion.Reduction.ModuleMerge.LiftData.isCompat_ω`,
  `HigherFusion.Reduction.ModuleMerge.LiftData.isCompat_γ`,
  `HigherFusion.Reduction.ModuleMerge.LiftData.isCompat_χNat`: compatibility.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction

/-- The image of a square with a reassociated end. -/
theorem mapSquare_assoc_end {B : Type u₂} [Bicategory.{w₂, v₂} B] {D : Type u}
    [Bicategory.{w, v} D] (T : B ⥤ᵖ D) {P Q R V S : B} {s : P ⟶ Q} {t : Q ⟶ R} {p : P ⟶ V}
    {q : V ⟶ S} {r : S ⟶ R} (e : s ≫ t ≅ p ≫ q ≫ r) :
    (T.mapSquare e).hom = (T.mapSquare (e ≪≫ (α_ p q r).symm)).hom ≫
      (T.mapComp p q).hom ▷ T.map r ≫ (α_ _ _ _).hom ≫ T.map p ◁ (T.mapComp q r).inv := by
  change (T.mapComp s t).inv ≫ T.map₂ e.hom ≫ (T.mapComp p (q ≫ r)).hom =
    ((T.mapComp s t).inv ≫ T.map₂ (e.hom ≫ (α_ p q r).inv) ≫ (T.mapComp (p ≫ q) r).hom) ≫
      (T.mapComp p q).hom ▷ T.map r ≫ (α_ _ _ _).hom ≫ T.map p ◁ (T.mapComp q r).inv
  simp [map₂_associator_inv']

/-- An image between the comparisons of a pair and of a triple. -/
theorem map₂_of_mapComp₃' {B : Type u₂} [Bicategory.{w₂, v₂} B] {D : Type u}
    [Bicategory.{w, v} D] (T : B ⥤ᵖ D) {X Y Z V U : B} {k : X ⟶ U} {l : U ⟶ V} {f : X ⟶ Y}
    {g : Y ⟶ Z} {h : Z ⟶ V} (e : k ≫ l ≅ f ≫ g ≫ h) :
    ((T.mapComp k l).hom ≫
        ((T.mapComp k l).symm ≪≫ T.map₂Iso e ≪≫ T.mapComp₃ f g h).hom) ≫
      T.map f ◁ (T.mapComp g h).inv ≫ (T.mapComp f (g ≫ h)).inv = T.map₂ e.hom := by
  simp [Pseudofunctor.mapComp₃]

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M}

/-- The action on identities and a square, with the composition comparisons. -/
theorem actComp_refl (c : C) {X Y Z W : M} {a : X ⟶ Y} {b : Y ⟶ W} {a' : X ⟶ Z} {b' : Z ⟶ W}
    (e : a ≫ b ≅ a' ≫ b') :
    A.actComp (𝟙 c) (𝟙 c) a b ≪≫ A.actHomIso (Iso.refl (𝟙 c ≫ 𝟙 c)) e ≪≫
        (A.actComp (𝟙 c) (𝟙 c) a' b').symm = A.actNat (idNat (𝟙 c)) e := by
  rw [idNat_id_eq_refl]
  rfl

namespace ModuleMerge

variable {K : Type} [Mul K] {N : Type u₂} [Bicategory.{w₂, v₂} N] {B : ModuleTwoCategory MC N}
  {W : ModuleMerge A K} {S : ModuleTwoFunctor B A} (L : W.LiftData S)

namespace LiftData

/-- The naturality of the transformations is compatibility of the images of 2-morphisms. -/
theorem isCompat_map₂ {X Y : N} {f g : X ⟶ Y} (η : f ⟶ g) :
    Pointed.IsCompat (L.map f).1 (L.map g).1 (S.map₂ η) := fun i =>
  (L.P i).trans.naturality_naturality η

/-- The comparisons at identities are compatible. -/
theorem isCompat_mapId (X : N) :
    Pointed.IsCompat (L.map (𝟙 X)).1 (𝟙 (L.obj X).toPointed) (S.mapId X).hom := fun i => by
  refine LegsComm.trans_right ((W.F i).mapId _).symm ?_
    (m := λ_ ((L.P i).trans.app X) ≪≫ (ρ_ _).symm)
    (t' := (W.F i).map₂ (S.mapId X).hom ≫ ((W.F i).mapId (S.obj X)).hom) ?_
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))
  · exact ((L.P i).trans.naturality_id X).symm

/-- The comparisons at composites are compatible. -/
theorem isCompat_mapComp {X Y Z : N} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Pointed.IsCompat (L.map (f ≫ g)).1 ((L.map f).1 ≫ (L.map g).1) (S.mapComp f g).hom :=
  fun i => by
  refine LegsComm.trans_right ((W.F i).mapComp _ _).symm ?_
    (m := sqVPaste ((L.P i).trans.naturality f) ((L.P i).trans.naturality g))
    (t' := (W.F i).map₂ (S.mapComp f g).hom ≫ ((W.F i).mapComp (S.map f) (S.map g)).hom) ?_
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))
  · exact ((L.P i).trans.naturality_comp f g).symm

/-- The naturality cells of the comparison are compatible. -/
theorem isCompat_χNat {c c' : C} (f : c ⟶ c') {X Y : N} (x : X ⟶ Y) :
    Pointed.IsCompat (W.actPointed f (L.map x).1 ≫ (L.χHom c' Y).1)
      ((L.χHom c X).1 ≫ (L.map (B.actHom f x)).1) (S.χNat f x).hom := fun i => by
  have h := legsComm_composite_natural (S.χNat f x) ((L.P i).trans.naturality (B.actHom f x))
    (A.actNat (idNat f) ((L.P i).trans.naturality x)) ((W.F i).χNat f (S.map x))
    ((W.F i).toPseudofunctor.mapSquare (S.χNat f x)) ((L.P i).comparison c X)
    ((L.P i).comparison c' Y) ((L.P i).comparison_naturality f x)
  exact legsComm_congr_right h ((W.F i).mapComp _ _).symm ((W.F i).mapComp _ _).symm
    (mapSquare_hom_comp_inv (W.F i).toPseudofunctor _).symm

/-- The cells of the unit are compatible. -/
theorem isCompat_γ (X : N) :
    Pointed.IsCompat (W.unitPointed (L.obj X).toPointed)
      ((L.χHom MC.tensorUnit.unit X).1 ≫ (L.map (B.unitApp X)).1) (S.γ X).hom := fun i => by
  have h := legsComm_composite_unit (S.γ X) ((L.P i).trans.naturality (B.unitApp X))
    ((L.P i).comparison MC.tensorUnit.unit X) (A.unitNat ((L.P i).trans.app X))
    ((W.F i).γ (S.obj X))
    ((W.F i).toPseudofunctor.map₂Iso (S.γ X) ≪≫ (W.F i).mapComp _ _)
    ((L.P i).unit_axiom X)
  refine LegsComm.trans_right ((W.F i).mapComp _ _).symm ?_ h
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))

/-- The cells of the associativity are compatible. -/
theorem isCompat_ω (a b : C) (X : N) :
    Pointed.IsCompat ((L.χHom (MC.tensorObj a b) X).1 ≫ (L.map (B.assocApp a b X)).1)
      (W.assocPointed a b (L.obj X).toPointed ≫ W.actPointed (𝟙 a) (L.χHom b X).1 ≫
        (L.χHom a (B.actObj b X)).1) (S.ω a b X).hom := fun i => by
  have hax := (L.P i).assoc_axiom a b X
  rw [actComp_refl] at hax
  have h := legsComm_composite_step ((L.P i).trans.naturality (B.assocApp a b X))
    ((L.P i).comparison (MC.tensorObj a b) X) ((L.P i).comparison a (B.actObj b X))
    (A.actNat (idNat (𝟙 a)) ((L.P i).comparison b X))
    (A.mergeRight a ((W.F i).χApp b (S.obj X)) ((W.F i).map (S.χApp b X)))
    ((actLeft A a).mapComp ((actLeft A b).map ((L.P i).trans.app X))
      ((W.F i).χApp b (S.obj X)))
    (A.actNat (idNat (𝟙 a)) ((L.P i).comparison b X ≪≫ (α_ _ _ _).symm))
    (by
      refine (congrArg Iso.hom (mapSquare_actLeft a _)).symm.trans
        ((mapSquare_assoc_end (actLeft A a) _).trans ?_)
      erw [← mapSquare_actLeft, actLeft_mapComp_inv]
      rfl)
    ((W.F i).χNat (𝟙 a) (S.χApp b X)) (A.assocIdNat a b ((L.P i).trans.app X)).symm
    ((W.F i).ω a b (S.obj X)) (S.ω a b X)
    (((W.F i).mapComp _ _).symm ≪≫ (W.F i).toPseudofunctor.map₂Iso (S.ω a b X) ≪≫
      (W.F i).toPseudofunctor.mapComp₃ _ _ _)
    hax
  have hm : SquareComm
      (sqVPaste (W.assocSq a b (L.obj X).toPointed i)
        (sqVPaste (W.actSq (𝟙 a) (L.χHom b X).1 i)
          ((L.χHom a (B.actObj b X)).1.sq i)))
      (sqVPaste (pasteNat (A.assocIdNat a b ((L.P i).trans.app X)).symm
          ((W.F i).ω a b (S.obj X)).symm)
        (sqVPaste (Bicategory.conjSquare (W.actSq (𝟙 a) (L.χHom b X).1 i)
            (W.splitEnd a b (L.obj X).toPointed i) (Iso.refl _))
          ((L.χHom a (B.actObj b X)).1.sq i)))
      (Iso.refl _).hom (Iso.refl _).hom :=
    (W.assocSq_split a b (L.obj X).toPointed i).sqVPaste
      ((conjSquare_squareComm _ _ _).sqVPaste (SquareComm.refl _))
  replace h := LegsComm.congr_ends (Iso.refl _).symm (Iso.refl _).symm
    (SquareComm.refl _) (SquareComm.inv (Iso.refl _) (Iso.refl _) hm) h
  have hr := (W.compSq_legsComm (W.assocPointed a b (L.obj X).toPointed)
      (W.actPointed (𝟙 a) (L.χHom b X).1 ≫ (L.χHom a (B.actObj b X)).1) i).comp
    (legsComm_id_sqVPaste (LegsComm.refl _)
      (W.compSq_legsComm (W.actPointed (𝟙 a) (L.χHom b X).1)
        (L.χHom a (B.actObj b X)).1 i))
  replace hr := LegsComm.inv (Iso.refl _)
    ((W.F i).mapComp _ _ ≪≫ whiskerLeftIso _ ((W.F i).mapComp _ _))
    (by
      erw [Bicategory.whiskerLeft_id, Category.id_comp] at hr
      exact hr)
  have hall := ((W.compSq_legsComm (L.χHom (MC.tensorObj a b) X).1
    (L.map (B.assocApp a b X)).1 i).comp h).comp hr
  erw [Category.id_comp, Category.comp_id] at hall
  unfold LegsComm at hall ⊢
  exact hall.trans (congrArg (fun t => _ ≫ _ ◁ t)
    (map₂_of_mapComp₃' (W.F i).toPseudofunctor (S.ω a b X)))

end LiftData

end ModuleMerge

end HigherFusion.Reduction
