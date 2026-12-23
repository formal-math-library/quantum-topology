import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ScalarMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.RestrictedMaps

/-!
# Restriction to objects of a site and restriction of scalars

The restriction of a sheaf of modules to an object of a site, extended by zero, comes from a tensor
product with free modules. So it commutes with the restriction of scalars.

## Main definitions and results

* `WebsterWilliamson.restrictionScalarIso`, `WebsterWilliamson.restrictionScalarIso_naturality`
-/

open CategoryTheory MonoidalCategory Limits Opposite ModuleCat TensorProduct

noncomputable section

namespace WebsterWilliamson

variable {A O : Type} [CommRing A] [CommRing O] [Algebra A O]

open scoped Classical in
/-- The tensor product of a module over `O` with a free module, as a module over `A`. -/
def freeTensorEquiv (ι : Type) (M : ModuleCat.{0} O) :
    (ι →₀ A) ⊗[A] (restrictScalars (algebraMap A O)).obj M ≃ₗ[A]
      (restrictScalars (algebraMap A O)).obj (.of O ((ι →₀ O) ⊗[O] M)) where
  __ := (finsuppScalarLeft A ((restrictScalars (algebraMap A O)).obj M) ι).toAddEquiv.trans
    (finsuppScalarLeft O M ι).symm.toAddEquiv
  map_smul' a x := by
    have h := (finsuppScalarLeft O M ι).symm.map_smul (algebraMap A O a)
      (finsuppScalarLeft A ((restrictScalars (algebraMap A O)).obj M) ι x)
    refine Eq.trans ?_ h
    exact congrArg (finsuppScalarLeft O M ι).symm
      ((finsuppScalarLeft A ((restrictScalars (algebraMap A O)).obj M) ι).map_smul a x)

open scoped Classical in
theorem freeTensorEquiv_single {ι : Type} {M : ModuleCat.{0} O} (i : ι) (m : M) :
    freeTensorEquiv (A := A) ι M (Finsupp.single i 1 ⊗ₜ m) =
      (Finsupp.single i 1 : ι →₀ O) ⊗ₜ[O] m := by
  have h : finsuppScalarLeft A ((restrictScalars (algebraMap A O)).obj M) ι
      (Finsupp.single i 1 ⊗ₜ m) = Finsupp.single i m :=
    ((LinearEquiv.symm_apply_eq _).1 (finsuppScalarLeft_symm_apply_single i _)).symm
  exact (congrArg (finsuppScalarLeft O M ι).symm h).trans
    (finsuppScalarLeft_symm_apply_single i m)

variable {C : Type 1} [Category.{0} C]

theorem map_free_tmul {R : Type} [CommRing R] (P : Cᵒᵖ ⥤ Type) (K : Cᵒᵖ ⥤ ModuleCat.{0} R)
    {X Y : Cᵒᵖ} (g : X ⟶ Y) (i : P.obj X) (k : K.obj X) :
    ((P ⋙ ModuleCat.free R) ⊗ K).map g ((Finsupp.single i 1 : P.obj X →₀ R) ⊗ₜ[R] k) =
      (Finsupp.single (P.map g i) 1 : P.obj Y →₀ R) ⊗ₜ[R] K.map g k :=
  congrArg (fun a : P.obj Y →₀ R ↦ a ⊗ₜ[R] K.map g k) Finsupp.mapDomain_single

variable (A) in
/-- The tensor product of a presheaf of modules over `O` with linear combinations. -/
def freeTensorIso (P : Cᵒᵖ ⥤ Type) (M : Cᵒᵖ ⥤ ModuleCat.{0} O) :
    (P ⋙ ModuleCat.free A) ⊗ (M ⋙ restrictScalars (algebraMap A O)) ≅
      ((P ⋙ ModuleCat.free O) ⊗ M) ⋙ restrictScalars (algebraMap A O) :=
  NatIso.ofComponents (fun X ↦ (freeTensorEquiv (P.obj X) (M.obj X)).toModuleIso) fun {X Y} g ↦
    ModuleCat.hom_ext (TensorProduct.ext (Finsupp.lhom_ext' fun i ↦ LinearMap.ext_ring
      (LinearMap.ext fun m ↦ by
        refine (congrArg (freeTensorEquiv (A := A) (P.obj Y) (M.obj Y)) (map_free_tmul P
          (M ⋙ restrictScalars (algebraMap A O)) g i m)).trans ?_
        refine (freeTensorEquiv_single _ _).trans ((map_free_tmul P M g i m).symm.trans ?_)
        have h := (freeTensorEquiv_single (A := A) (ι := P.obj X) (M := M.obj X) i m).symm
        exact congrArg (((P ⋙ ModuleCat.free O) ⊗ M).map g).hom h)))

variable (A) in
/-- The tensor products of presheaves of modules over `O` with linear combinations. -/
def tensorRestrictIso (P : Cᵒᵖ ⥤ Type) :
    (Functor.whiskeringRight Cᵒᵖ _ _).obj (restrictScalars.{0} (algebraMap A O)) ⋙
        tensorLeft (P ⋙ ModuleCat.free A) ≅
      tensorLeft (P ⋙ ModuleCat.free O) ⋙
        (Functor.whiskeringRight Cᵒᵖ _ _).obj (restrictScalars.{0} (algebraMap A O)) :=
  NatIso.ofComponents (freeTensorIso A P) fun {M N} f ↦ NatTrans.ext (funext fun X ↦
    ModuleCat.hom_ext (TensorProduct.ext (Finsupp.lhom_ext' fun i ↦ LinearMap.ext_ring
      (LinearMap.ext fun m ↦ by
        have h (N : Cᵒᵖ ⥤ ModuleCat.{0} O) (n : N.obj X) :=
          freeTensorEquiv_single (A := A) (ι := P.obj X) (M := N.obj X) i n
        exact (h N (f.app X m)).trans (congrArg (((P ⋙ ModuleCat.free O) ◁ f).app X).hom
          (h M m).symm)))))

variable [EssentiallySmall.{0} C] (J : GrothendieckTopology C)

variable (A O) in
/-- The restriction of a sheaf to an object, extended by zero, commutes with the restriction of
scalars. -/
def restrictionScalarIso (X : C) : sheafCompose J (restrictScalars.{0} (algebraMap A O)) ⋙
      (extendedRestriction J A).obj X ≅
    (extendedRestriction J O).obj X ⋙ sheafCompose J (restrictScalars.{0} (algebraMap A O)) :=
  Functor.isoWhiskerLeft (sheafToPresheaf J _) (Functor.isoWhiskerRight
      (tensorRestrictIso A (yoneda.obj X)) (presheafToSheaf J _)) ≪≫
    Functor.isoWhiskerLeft (sheafToPresheaf J _ ⋙ tensorLeft (yoneda.obj X ⋙ ModuleCat.free O))
      (sheafifyRestrictIso A O J)

theorem restrictionScalarIso_naturality {X Y : C} (f : X ⟶ Y) :
    Functor.whiskerLeft (sheafCompose J (restrictScalars.{0} (algebraMap A O)))
        ((extendedRestriction J A).map f) ≫ (restrictionScalarIso A O J Y).hom =
      (restrictionScalarIso A O J X).hom ≫ Functor.whiskerRight ((extendedRestriction J O).map f)
        (sheafCompose J (restrictScalars.{0} (algebraMap A O))) := by
  refine NatTrans.ext (funext fun M ↦ ?_)
  let G := (Functor.whiskeringRight Cᵒᵖ _ _).obj (restrictScalars.{0} (algebraMap A O))
  let a := Functor.whiskerRight (yoneda.map f) (ModuleCat.free A) ▷ G.obj M.obj
  let b := Functor.whiskerRight (yoneda.map f) (ModuleCat.free O) ▷ M.obj
  have key {R : Type} [CommRing R] (K : Cᵒᵖ ⥤ ModuleCat.{0} R) (Z : Cᵒᵖ) (i : Z.unop ⟶ X)
      (m : K.obj Z) : (Functor.whiskerRight (yoneda.map f) (ModuleCat.free R) ▷ K).app Z
        ((Finsupp.single i 1 : (Z.unop ⟶ X) →₀ R) ⊗ₜ[R] m) =
          (Finsupp.single (i ≫ f) 1 : (Z.unop ⟶ Y) →₀ R) ⊗ₜ[R] m :=
    congrArg (fun x : (Z.unop ⟶ Y) →₀ R ↦ x ⊗ₜ[R] m) Finsupp.mapDomain_single
  have h : a ≫ (tensorRestrictIso A (yoneda.obj Y)).hom.app M.obj =
      (tensorRestrictIso A (yoneda.obj X)).hom.app M.obj ≫ G.map b :=
    NatTrans.ext (funext fun Z ↦ ModuleCat.hom_ext (TensorProduct.ext (Finsupp.lhom_ext' fun i ↦
      LinearMap.ext_ring (LinearMap.ext fun m ↦ by
        have h₀ {X : C} (i : Z.unop ⟶ X) := freeTensorEquiv_single (A := A) (M := M.obj.obj Z) i m
        refine (congrArg (freeTensorEquiv (A := A) (Z.unop ⟶ Y) (M.obj.obj Z)) (key (G.obj M.obj) Z
          i m)).trans ((h₀ (i ≫ f)).trans ?_)
        exact (key M.obj Z i m).symm.trans (congrArg (b.app Z).hom (h₀ i).symm)))))
  have h₁ := (sheafifyRestrictIso A O J).hom.naturality b
  have h₂ := congrArg (presheafToSheaf J (ModuleCat.{0} A)).map h
  rw [Functor.map_comp, Functor.map_comp] at h₂
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans (Category.assoc _ _ _).symm)

end WebsterWilliamson
