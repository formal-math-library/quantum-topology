import Canon.Lemmas.Algebra.Homology.KFlatQuasiIso
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.RingIso
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationExact

/-!
# The symmetry of the tensor product of D-modules

Exchanging the factors of `K ⊗_k L`, the factors of `D_X ⊗_k D_X` and the arguments of
bidifferential operators shows that the derived tensor product over the functions is symmetric.

## Main results

* `ClassicalLanglands.nonempty_derivedTensorProduct_swap`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex TensorProduct

namespace ClassicalLanglands

section Complexes

open MonoidalCategory

/-- The exchange of the factors of a tensor product of complexes, on the summands. -/
theorem ι_tensorSwapIso {R : Type u} [CommRing R]
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) {p q n : ℤ} (h : p + q = n) :
    ιTensorObj K L p q n h ≫ (CochainComplex.tensorSwapIso K L).hom.f n =
      ComplexShape.σ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) q p •
        ((β_ (K.X p) (L.X q)).hom ≫ ιTensorObj L K q p n ((add_comm q p).trans h)) := by
  refine (HomologicalComplex₂.ιTotal_map_assoc _ _ _ (ComplexShape.up ℤ) p q n h _).trans ?_
  refine (congrArg ((β_ (K.X p) (L.X q)).hom ≫ ·) (ι_mapBifunctorFlipIso_hom L K
    (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ) q p n h)).trans ?_
  exact Linear.comp_units_smul _ _ _

end Complexes

section Sheafify

variable {T : TopCat.{u}} {R₀ : (Opens T)ᵒᵖ ⥤ RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology T) α]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology T) α] {M₀ : PresheafOfModules.{u} R₀}
  {A : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}} (φ : M₀.presheaf ⟶ A.obj)
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology T) φ]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology T) φ]

/-- A semilinear map of presheaves of modules is semilinear on the associated sheaves. -/
theorem sheafify_map_smul {σ₀ : R₀ ⟶ R₀} {σ : R.obj ⟶ R.obj} (hσ : α ≫ σ = σ₀ ≫ α)
    {τ₀ : M₀.presheaf ⟶ M₀.presheaf} {τ : A.obj ⟶ A.obj} (hτ : φ ≫ τ = τ₀ ≫ φ)
    (h : ∀ U (r : R₀.obj U) (m : M₀.obj U), τ₀.app U (r • m : M₀.obj U) =
      (σ₀.app U r • (show M₀.obj U from τ₀.app U m) : M₀.obj U))
    {U : (Opens T)ᵒᵖ} (r : R.obj.obj U) (a : A.obj.obj U) :
    τ.app U (PresheafOfModules.Sheafify.smul α φ r a) =
      PresheafOfModules.Sheafify.smul α φ (σ.app U r) (τ.app U a) := by
  apply A.isSeparated _ _ ((Opens.grothendieckTopology T).intersection_covering
    (Presheaf.imageSieve_mem (Opens.grothendieckTopology T) α r)
    (Presheaf.imageSieve_mem (Opens.grothendieckTopology T) φ a))
  rintro V f ⟨⟨r₀, hr₀⟩, ⟨m₀, hm₀⟩⟩
  have hr : α.app (op V) (σ₀.app (op V) r₀) = R.obj.map f.op (σ.app U r) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op V)) r₀).symm.trans
      ((congrArg (σ.app (op V)) hr₀).trans (ConcreteCategory.congr_hom (σ.naturality f.op) r))
  have hm : φ.app (op V) (τ₀.app (op V) m₀) = A.obj.map f.op (τ.app U a) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op V)) m₀).symm.trans
      ((congrArg (τ.app (op V)) hm₀).trans (ConcreteCategory.congr_hom (τ.naturality f.op) a))
  refine (ConcreteCategory.congr_hom (τ.naturality f.op) _).symm.trans ?_
  refine (congrArg (τ.app (op V))
    (PresheafOfModules.Sheafify.map_smul_eq α φ r a f.op r₀ hr₀ m₀ hm₀)).trans ?_
  refine Eq.trans ?_ (PresheafOfModules.Sheafify.map_smul_eq α φ _ _ f.op _ hr _ hm).symm
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op V)) _).trans ?_
  exact congrArg (φ.app (op V)) (h (op V) r₀ m₀)

end Sheafify

attribute [local instance] sectionsAlgebra

section Swap

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- The exchange of the factors of `D_X(U) ⊗_k D_X(U)`. -/
def swapBiOperators (U : X.left.Opens) : BiOperators X U ≃ₐ[k] BiOperators X U :=
  Algebra.TensorProduct.comm k (differentialOperatorsOn X U) (differentialOperatorsOn X U)

theorem swapBiOperators_tmul {U : X.left.Opens} (P Q : differentialOperatorsOn X U) :
    swapBiOperators X U (P ⊗ₜ[k] Q) = Q ⊗ₜ[k] P :=
  Algebra.TensorProduct.comm_tmul k P Q

theorem restrictBiOperators_swap {U V : X.left.Opens} (h : V ≤ U) (E : BiOperators X U) :
    swapBiOperators X V (restrictBiOperators X h E) =
      restrictBiOperators X h (swapBiOperators X U E) := by
  induction E using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add E E' h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul P Q =>
    rw [restrictBiOperators_tmul, swapBiOperators_tmul, swapBiOperators_tmul,
      restrictBiOperators_tmul]

/-- The exchange of the factors, on presheaves of rings. -/
def swapBiPresheaf : biOperatorPresheaf X ≅ biOperatorPresheaf X :=
  NatIso.ofComponents (fun U => (swapBiOperators X U.unop).toRingEquiv.toRingCatIso)
    fun i => RingCat.hom_ext (RingHom.ext fun E => restrictBiOperators_swap X i.unop.le E)

/-- The exchange of the factors of the sheaf `D_X ⊗_k D_X`. -/
def swapBiSheaf : biOperatorSheaf X ≅ biOperatorSheaf X :=
  (presheafToSheaf (Opens.grothendieckTopology X.left) RingCat.{u}).mapIso (swapBiPresheaf X)

theorem toBiOperatorSheaf_swap :
    toBiOperatorSheaf X ≫ (swapBiSheaf X).hom.hom =
      (swapBiPresheaf X).hom ≫ toBiOperatorSheaf X :=
  (toSheafify_naturality (Opens.grothendieckTopology X.left) (swapBiPresheaf X).hom).symm

/-- A bidifferential operator with its arguments exchanged. -/
def swapBidifferential (U : X.left.Opens) : Bidifferential X U ≃+ Bidifferential X U where
  toFun Φ := ⟨fun V => (Φ.1 V).flip, fun V W h a b => Φ.2.1 V W h b a, fun x hx => by
    obtain ⟨W, hW, n, hn⟩ := Φ.2.2 x hx
    exact ⟨W, hW, n, fun V hV a => ⟨(hn V hV a).2, (hn V hV a).1⟩⟩⟩
  invFun Φ := ⟨fun V => (Φ.1 V).flip, fun V W h a b => Φ.2.1 V W h b a, fun x hx => by
    obtain ⟨W, hW, n, hn⟩ := Φ.2.2 x hx
    exact ⟨W, hW, n, fun V hV a => ⟨(hn V hV a).2, (hn V hV a).1⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem swapBidifferential_precomp {U : X.left.Opens} (E : BiOperators X U)
    (Φ : Bidifferential X U) :
    swapBidifferential X U (bidifferentialPrecomp U E Φ) =
      bidifferentialPrecomp U (swapBiOperators X U E) (swapBidifferential X U Φ) := by
  induction E using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add E E' h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul P Q =>
    rw [swapBiOperators_tmul]
    refine Bidifferential.ext fun V a b => ?_
    refine (bidifferentialPrecomp_tmul_apply P Q Φ V b a).trans ?_
    exact (bidifferentialPrecomp_tmul_apply Q P (swapBidifferential X U Φ) V a b).symm

/-- The exchange of arguments, on presheaves. -/
def swapBidifferentialPresheaf : bidifferentialPresheaf X ≅ bidifferentialPresheaf X :=
  NatIso.ofComponents (fun U => (swapBidifferential X U.unop).toAddCommGrpIso) fun _ => rfl

/-- The exchange of arguments, on sheaves. -/
def swapBidifferentialSheaf : bidifferentialSheaf X ≅ bidifferentialSheaf X :=
  (presheafToSheaf (Opens.grothendieckTopology X.left) AddCommGrpCat.{u}).mapIso
    (swapBidifferentialPresheaf X)

theorem toBidifferentialSheaf_swap :
    toBidifferentialSheaf X ≫ (swapBidifferentialSheaf X).hom.hom =
      (swapBidifferentialPresheaf X).hom ≫ toBidifferentialSheaf X :=
  (toSheafify_naturality (Opens.grothendieckTopology X.left)
    (swapBidifferentialPresheaf X).hom).symm

/-- The exchange of arguments on the sheaf of bidifferential operators. -/
def swapBidifferentialOn (U : Opens X.left) :
    (bidifferentialSheaf X).obj.obj (op U) ≃+ (bidifferentialSheaf X).obj.obj (op U) :=
  (((sheafToPresheaf _ _).mapIso (swapBidifferentialSheaf X)).app (op U)).addCommGroupIsoToAddEquiv

/-- **The bimodule of bidifferential operators is symmetric.** -/
def swapBimodule : RelativeBimodule.SemilinearIso (bidifferentialBimodule X)
    (bidifferentialBimodule X) (presheafIso (Iso.refl _)) (presheafIso (swapBiSheaf X)) where
  app U := swapBidifferentialOn X U
  app_res i t := ConcreteCategory.congr_hom
    ((swapBidifferentialSheaf X).hom.hom.naturality i.op) t
  app_smul {U} s t := sheafify_map_smul (M₀ := bidifferentialLeftObj X)
    (R := differentialOperatorSheaf X) (𝟙 (differentialOperatorSheaf X).obj)
    (toBidifferentialSheafLeft X) (σ₀ := 𝟙 _) (σ := 𝟙 _) rfl
    (τ₀ := (swapBidifferentialPresheaf X).hom) (τ := (swapBidifferentialSheaf X).hom.hom)
    (toBidifferentialSheaf_swap X) (fun _ _ _ => rfl) s t
  app_act {U V} h r t := by
    refine (sheafify_map_smul (M₀ := bidifferentialRightObj X) (R := biOperatorOppositeSheaf X)
      (toBiOperatorOppositeSheaf X) (toBidifferentialSheafRight X)
      (σ₀ := Functor.whiskerRight (swapBiPresheaf X).hom RingCat.oppositeRing)
      (σ := Functor.whiskerRight (swapBiSheaf X).hom.hom RingCat.oppositeRing)
      ((Functor.whiskerRight_comp _ _ _).symm.trans ((congrArg (Functor.whiskerRight · _)
        (toBiOperatorSheaf_swap X)).trans (Functor.whiskerRight_comp _ _ _)))
      (τ₀ := (swapBidifferentialPresheaf X).hom) (τ := (swapBidifferentialSheaf X).hom.hom)
      (toBidifferentialSheaf_swap X)
      (fun U E Φ => swapBidifferential_precomp X (MulOpposite.unop E) Φ)
      (rightOperator X (show U ≤ V from h) (MulOpposite.op r)) t).trans ?_
    refine congrArg (fun E => PresheafOfModules.Sheafify.smul (toBiOperatorOppositeSheaf X)
      (toBidifferentialSheafRight X) E ((swapBidifferentialSheaf X).hom.hom.app (op U) t)) ?_
    exact congrArg MulOpposite.op (ConcreteCategory.congr_hom
      ((swapBiSheaf X).hom.hom.naturality (homOfLE (show U ≤ V from h)).op) r)

theorem toBiOperatorSheaf_swap_inv :
    toBiOperatorSheaf X ≫ (swapBiSheaf X).inv.hom =
      (swapBiPresheaf X).inv ≫ toBiOperatorSheaf X :=
  (toSheafify_naturality (Opens.grothendieckTopology X.left) (swapBiPresheaf X).inv).symm

/-- The two ways to restrict a sheaf of modules along the exchange agree. -/
def swapForgetIso :
    (SheafOfModules.forget (biOperatorSheaf X) ⋙
        PresheafOfModules.restrictScalars (toBiOperatorSheaf X)) ⋙
          PresheafOfModules.restrictScalars (swapBiPresheaf X).inv ≅
      SheafOfModules.restrictScalars (swapBiSheaf X).inv ⋙
        SheafOfModules.forget (biOperatorSheaf X) ⋙
          PresheafOfModules.restrictScalars (toBiOperatorSheaf X) :=
  NatIso.ofComponents (fun M =>
    { hom := PresheafOfModules.homMk (𝟙 _) fun U (r : (biOperatorPresheaf X).obj U)
          (x : M.val.obj U) => congrArg (fun a : (biOperatorSheaf X).obj.obj U => a • x)
            (ConcreteCategory.congr_hom
              (NatTrans.congr_app (toBiOperatorSheaf_swap_inv X) U) r).symm
      inv := PresheafOfModules.homMk (𝟙 _) fun U (r : (biOperatorPresheaf X).obj U)
          (x : M.val.obj U) => congrArg (fun a : (biOperatorSheaf X).obj.obj U => a • x)
            (ConcreteCategory.congr_hom
              (NatTrans.congr_app (toBiOperatorSheaf_swap_inv X) U) r)
      hom_inv_id := (PresheafOfModules.toPresheaf _).map_injective rfl
      inv_hom_id := (PresheafOfModules.toPresheaf _).map_injective rfl })
    fun _ => (PresheafOfModules.toPresheaf _).map_injective rfl

/-- Sheafification commutes with the exchange. -/
def swapSheafifyIso :
    PresheafOfModules.restrictScalars (swapBiPresheaf X).hom ⋙ biModuleSheafify X ≅
      biModuleSheafify X ⋙ SheafOfModules.restrictScalars (swapBiSheaf X).hom :=
  (((presheafScalarsIsoAdjunction (swapBiPresheaf X)).comp
    (PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X))).ofNatIsoRight
      (swapForgetIso X)).leftAdjointUniq
    ((PresheafOfModules.sheafificationAdjunction (toBiOperatorSheaf X)).comp
      (sheafScalarsIsoAdjunction (swapBiSheaf X)))

end Swap

section Sections

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)

/-- The exchange of the factors on sections. -/
abbrev swapSections (U : Opens X.left) : externalSections K L U ≅ externalSections L K U :=
  CochainComplex.tensorSwapIso (linearComplex K U) (linearComplex L U)

variable {K L}

/-- The exchange takes `a ⊗ b` to `± b ⊗ a`. -/
theorem swapSections_tmul {U : Opens X.left} {p q n : ℤ} (h : p + q = n)
    (a : (K.X p).val.obj (op U)) (b : (L.X q).val.obj (op U)) :
    (swapSections K L U).hom.f n (externalTmul K L h a b) =
      ComplexShape.σ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) q p •
        externalTmul L K ((add_comm q p).trans h) b a :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (ι_tensorSwapIso (linearComplex K U) (linearComplex L U) h))
      ((show (linearComplex K U).X p from a) ⊗ₜ[k] (show (linearComplex L U).X q from b))

/-- The exchange commutes with maps of sections. -/
theorem externalHom_swap {U U' : Opens X.left} (σ τ : linearSections X U ⟶ linearSections X U')
    (n : ℤ) : (externalHom K L σ τ).f n ≫ (swapSections K L U').hom.f n =
      (swapSections K L U).hom.f n ≫ (externalHom L K τ σ).f n :=
  externalSections_ext fun p q h a b => by
    refine (congrArg ((swapSections K L U').hom.f n) (externalHom_tmul σ τ h a b)).trans ?_
    refine (swapSections_tmul h _ _).trans ?_
    refine Eq.trans ?_ (congrArg ((externalHom L K τ σ).f n) (swapSections_tmul h a b)).symm
    refine Eq.trans ?_ (map_zsmul ((externalHom L K τ σ).f n).hom _ _).symm
    exact congrArg _ (externalHom_tmul τ σ ((add_comm q p).trans h) b a).symm

/-- The exchange is semilinear for the exchange of the factors of `D_X ⊗_k D_X`. -/
theorem swapSections_action {U : Opens X.left} {n : ℤ} (E : BiOperators X U)
    (z : (externalSections K L U).X n) :
    (swapSections K L U).hom.f n (externalAction K L U n E z) =
      externalAction L K U n (swapBiOperators X U E) ((swapSections K L U).hom.f n z) := by
  induction E using TensorProduct.induction_on generalizing z with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add E E' h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul P Q =>
    rw [swapBiOperators_tmul, externalAction_tmul, externalAction_tmul]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (externalHom_swap (linearOperator P) (linearOperator Q) n)) z

variable (K L) in
/-- The exchange in one degree, as a map of presheaves of modules. -/
def swapExternalObj (n : ℤ) : externalObj K L n ⟶
    (PresheafOfModules.restrictScalars (swapBiPresheaf X).hom).obj (externalObj L K n) :=
  PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        ((swapSections K L U.unop).hom.f n).hom.toAddMonoidHom
      naturality := fun _ _ i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z =>
        DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
          (externalHom_swap (linearRestrict i.unop.le) (linearRestrict i.unop.le) n)) z) }
    fun _ E z => swapSections_action E z

instance (n : ℤ) : IsIso (swapExternalObj K L n) := by
  have h (U) : IsIso (((PresheafOfModules.toPresheaf _).map (swapExternalObj K L n)).app U) :=
    inferInstanceAs (IsIso ((forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u}).map
      ((swapSections K L U.unop).hom.f n)))
  have : IsIso ((PresheafOfModules.toPresheaf _).map (swapExternalObj K L n)) :=
    NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso _ (PresheafOfModules.toPresheaf _)

variable (K L) in
/-- The exchange of the factors, on complexes of presheaves of modules. -/
def swapExternalComplex : externalComplex K L ≅
    ((PresheafOfModules.restrictScalars (swapBiPresheaf X).hom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (externalComplex L K) :=
  Hom.isoOfComponents (fun n => (asIso (swapExternalObj K L n) : externalObj K L n ≅
    (PresheafOfModules.restrictScalars (swapBiPresheaf X).hom).obj (externalObj L K n))) fun i j _ =>
    (PresheafOfModules.toPresheaf _).map_injective <| NatTrans.ext <| funext fun U =>
      AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z => DFunLike.congr_fun
        (congrArg ModuleCat.Hom.hom ((swapSections K L U.unop).hom.comm i j)) z)

variable (K L) in
/-- **The tensor product over the constants is symmetric.** -/
def swapExternalTensor : (externalTensor X).obj (K, L) ≅
    ((SheafOfModules.restrictScalars (swapBiSheaf X).hom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj ((externalTensor X).obj (L, K)) :=
  ((biModuleSheafify X).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      (swapExternalComplex K L) ≪≫
    (NatIso.mapHomologicalComplex (swapSheafifyIso X) (ComplexShape.up ℤ)).app
      (externalComplex L K)

end Sections

section Derived

/-- Restriction of scalars along the identity is the identity. -/
def restrictScalarsIdIso {T : TopCat.{u}} (S : Sheaf (Opens.grothendieckTopology T) RingCat.{u}) :
    SheafOfModules.restrictScalars.{u} (𝟙 S) ≅ 𝟭 (SheafOfModules.{u} S) :=
  NatIso.ofComponents (fun _ =>
    { hom := ⟨PresheafOfModules.homMk (𝟙 _) fun _ _ _ => rfl⟩
      inv := ⟨PresheafOfModules.homMk (𝟙 _) fun _ _ _ => rfl⟩
      hom_inv_id := SheafOfModules.hom_ext ((PresheafOfModules.toPresheaf _).map_injective rfl)
      inv_hom_id := SheafOfModules.hom_ext ((PresheafOfModules.toPresheaf _).map_injective rfl) })
    fun _ => SheafOfModules.hom_ext ((PresheafOfModules.toPresheaf _).map_injective rfl)

/-- So it is the identity on the derived category. -/
theorem nonempty_mapDerivedCategory_restrictScalars_id {T : TopCat.{u}}
    (S : Sheaf (Opens.grothendieckTopology T) RingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} S)] (M : DerivedCategory (SheafOfModules.{u} S)) :
    Nonempty ((SheafOfModules.restrictScalars.{u} (Iso.refl S).hom).mapDerivedCategory.obj M ≅
      M) := by
  let F := SheafOfModules.restrictScalars.{u} (Iso.refl S).hom
  let e := DerivedCategory.Q.objObjPreimageIso M
  exact ⟨F.mapDerivedCategory.mapIso e.symm ≪≫ F.mapDerivedCategoryFactors.app _ ≪≫
    DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex (restrictScalarsIdIso S)
      (ComplexShape.up ℤ)).app _ ≪≫ (Functor.mapHomologicalComplexIdIso _ _).app _) ≪≫ e⟩

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The constants of the two factors agree. -/
theorem biConstantsHom_swap :
    biConstantsHom X ≫ (presheafIso (swapBiSheaf X)).hom = biConstantsHom X := by
  refine NatTrans.ext (funext fun U => RingCat.hom_ext (RingHom.ext fun (c : k) => ?_))
  let a : differentialOperatorsOn X U.unop := algebraMap k _ c
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (toBiOperatorSheaf_swap X) U)
    (a ⊗ₜ[k] (1 : differentialOperatorsOn X U.unop))).trans ?_
  exact congrArg ((toBiOperatorSheaf X).app U) ((swapBiOperators_tmul X a 1).trans
    (Algebra.TensorProduct.tmul_one_eq_one_tmul c).symm)

/-- **The derived tensor product over the functions is symmetric.** -/
theorem nonempty_derivedTensorProduct_swap
    (M N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) :
    Nonempty ((derivedTensorProduct X).obj (M, N) ≅ (derivedTensorProduct X).obj (N, M)) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
  let Q := DerivedCategory.Q (C := SheafOfModules.{u} (differentialOperatorSheaf X))
  let T := RelativeBimodule.derivedTensor (biConstantsHom X) (bidifferentialBimodule X)
  let K := Q.objPreimage M
  let L := Q.objPreimage N
  let E := (externalTensor X).obj (L, K)
  let F := SheafOfModules.restrictScalars.{u} (swapBiSheaf X).hom
  let eK : Q.obj K ≅ M := Q.objObjPreimageIso M
  let eL : Q.obj L ≅ N := Q.objObjPreimageIso N
  have e₁ : (derivedTensorProduct X).obj (M, N) ≅
      T.obj (DerivedCategory.Q.obj ((externalTensor X).obj (K, L))) :=
    (derivedTensorProduct X).mapIso (Iso.prod eK.symm eL.symm) ≪≫
      derivedTensorProductFactors.app (K, L)
  have e₂ : (derivedTensorProduct X).obj (N, M) ≅ T.obj (DerivedCategory.Q.obj E) :=
    (derivedTensorProduct X).mapIso (Iso.prod eL.symm eK.symm) ≪≫
      derivedTensorProductFactors.app (L, K)
  obtain ⟨e₃⟩ := nonempty_mapDerivedCategory_restrictScalars_id (differentialOperatorSheaf X)
    (T.obj (DerivedCategory.Q.obj E))
  have e₄ : (RelativeBimodule.derivedTensor (biConstantsHom X ≫ (presheafIso (swapBiSheaf X)).hom)
      (bidifferentialBimodule X)).obj (DerivedCategory.Q.obj E) ≅ T.obj (DerivedCategory.Q.obj E) :=
    eqToIso (congrArg (fun α => (RelativeBimodule.derivedTensor α (bidifferentialBimodule X)).obj
      (DerivedCategory.Q.obj E)) (biConstantsHom_swap X))
  exact ⟨e₁ ≪≫ T.mapIso (DerivedCategory.Q.mapIso (swapExternalTensor K L) ≪≫
    (F.mapDerivedCategoryFactors.app E).symm) ≪≫
      (((swapBimodule X).derivedTensorIso (biConstantsHom X)).app (DerivedCategory.Q.obj E)).symm ≪≫
        (SheafOfModules.restrictScalars.{u} (Iso.refl (differentialOperatorSheaf
          X)).hom).mapDerivedCategory.mapIso e₄ ≪≫ e₃ ≪≫ e₂.symm⟩

end Derived

end ClassicalLanglands
