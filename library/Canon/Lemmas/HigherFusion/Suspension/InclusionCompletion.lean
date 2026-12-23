/-
The inclusion into module categories through the idempotent completion.
-/
import Canon.CategoryTheory.Bicategory.IdempotentCompletion.Inclusion
import Canon.Lemmas.HigherFusion.Suspension.Inclusion
import Canon.Lemmas.TensorCat.Suspension.SeparableCompletion

/-!
# The inclusion of a delooping factors through its idempotent completion

Left modules over the trivial algebra are the objects of `A`, and tensoring over it with an
object `x` is `a ↦ x ⊗ a`: the projection onto the tensor product is invertible. So the
inclusion of a delooping into module categories is the inclusion into the idempotent completion
followed by the equivalence with module categories.

## Main definitions

* `HigherFusion.Suspension.trivialModules`: the equivalence of `A` with modules over `1`.
* `HigherFusion.Suspension.trivialModulesNat`: `e (x ⊗ a) ≅ x ⊗_1 e a`.
* `HigherFusion.Suspension.inclusionTrans`: the comparison, a strong transformation whose
  components are equivalences.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory MonoidalOpposite Bicategory

open scoped MonObj MonoidalRightAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HigherFusion.Suspension

open SeparableMonad CategoryTheory.SemisimpleModuleCat Functor.LaxRightLinear

variable (k : Type w) [Field k] {C : Type (max u v)} [Category.{v} C] [MonoidalCategory C]
  [Preadditive Cᴹᵒᵖ] [Linear k Cᴹᵒᵖ] [MonoidalPreadditive Cᴹᵒᵖ] [MonoidalLinear k Cᴹᵒᵖ]

/-- The trivial separable monad of the delooping. -/
abbrev trivialMonad (C : Type (max u v)) [Category.{v} C] [MonoidalCategory C] :
    SeparableMonad (MonoidalDelooping Cᴹᵒᵖ) :=
  SeparableMonad.doubleMopObj (.trivial (MonoidalSingleObj.star C))

/-- An object as a module over the trivial algebra. -/
@[reducible]
def trivialModule (a : Cᴹᵒᵖ) : CategoryTheory.Mod Cᴹᵒᵖ (trivialMonad C).algebra.X where
  X := a
  mod :=
    { smul := (λ_ a).hom
      one_smul := by
        change 𝟙 (𝟙_ Cᴹᵒᵖ) ▷ a ≫ (λ_ a).hom = (λ_ a).hom
        simp
      mul_smul := by
        change (ρ_ (𝟙_ Cᴹᵒᵖ)).hom ▷ a ≫ (λ_ a).hom =
          (α_ (𝟙_ Cᴹᵒᵖ) (𝟙_ Cᴹᵒᵖ) a).hom ≫ 𝟙_ Cᴹᵒᵖ ◁ (λ_ a).hom ≫ (λ_ a).hom
        monoidal }

/-- An isomorphism of modules from one of the objects. -/
def modIso {R : Mon Cᴹᵒᵖ} {X Y : CategoryTheory.Mod Cᴹᵒᵖ R.X} (e : X.X ≅ Y.X)
    (h : γ[R.X, X.X] ≫ e.hom = R.X ◁ e.hom ≫ γ[R.X, Y.X]) : X ≅ Y where
  hom := Mod.Hom.mk' e.hom h
  inv := Mod.Hom.mk' e.inv (by
    have h' := congrArg (fun f => R.X ◁ e.inv ≫ f ≫ e.inv) h
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
      MonoidalCategory.whiskerLeft_inv_hom_assoc] at h'
    exact h'.symm)
  hom_inv_id := Mod.hom_ext _ _ e.hom_inv_id
  inv_hom_id := Mod.hom_ext _ _ e.inv_hom_id

/-- The equivalence of `Cᴹᵒᵖ` with the modules over the trivial algebra. -/
def trivialModulesFunctor : Cᴹᵒᵖ ⥤ CategoryTheory.Mod Cᴹᵒᵖ (trivialMonad C).algebra.X where
  obj a := trivialModule a
  map {a b} f := Mod.Hom.mk' f (leftUnitor_naturality f).symm

omit [Preadditive Cᴹᵒᵖ] [MonoidalPreadditive Cᴹᵒᵖ] in
/-- Every module over the trivial algebra is a trivial module. -/
theorem trivialModulesFunctor_isEquivalence :
    (trivialModulesFunctor (C := C)).IsEquivalence where
  faithful := ⟨fun h => congrArg Mod.Hom.hom h⟩
  full := ⟨fun g => ⟨g.hom, Mod.hom_ext _ _ rfl⟩⟩
  essSurj := ⟨fun X => ⟨X.X, ⟨modIso (Iso.refl _) (by
    have h := ModObj.one_smul (M := (trivialMonad C).algebra.X) X.X
    change 𝟙 (𝟙_ Cᴹᵒᵖ) ▷ X.X ≫ γ[(trivialMonad C).algebra.X, X.X] = (λ_ X.X).hom at h
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp] at h
    change (λ_ X.X).hom ≫ 𝟙 _ = 𝟙_ Cᴹᵒᵖ ◁ 𝟙 _ ≫ γ[(trivialMonad C).algebra.X, X.X]
    simpa using h.symm)⟩⟩⟩

omit [Preadditive Cᴹᵒᵖ] [MonoidalPreadditive Cᴹᵒᵖ] in
theorem trivialModule_smul_tensor (m c : Cᴹᵒᵖ) :
    (λ_ (m ⊗ c)).hom ≫ 𝟙 _ = 𝟙_ Cᴹᵒᵖ ◁ 𝟙 _ ≫ (α_ (𝟙_ Cᴹᵒᵖ) m c).inv ≫ (λ_ m).hom ▷ c := by
  monoidal

variable [TensorCat.IsMultifusion k Cᴹᵒᵖ] [IsIdempotentComplete Cᴹᵒᵖ] [HasCoequalizers Cᴹᵒᵖ]
  [∀ X : Cᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Cᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The modules over the trivial algebra as a module functor out of the regular one. -/
def trivialModules : TensorCat.Suspension.regular k Cᴹᵒᵖ ⟶ leftModObj k (trivialMonad C) :=
  homMk trivialModulesFunctor
    (fun (m : Cᴹᵒᵖ) c => modIso (Iso.refl (m ⊗ c)) (trivialModule_smul_tensor m c))
    (fun m _ _ f => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))
    (fun f c => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))
    (fun (m : Cᴹᵒᵖ) c c' => Mod.hom_ext _ _ (by
      change 𝟙 (m ⊗ (c ⊗ c')) ≫ (α_ m c c').inv =
        (α_ m c c').inv ≫ 𝟙 _ ≫ 𝟙 (m ⊗ c) ▷ c'
      simp))
    (fun (m : Cᴹᵒᵖ) => Mod.hom_ext _ _ (Category.id_comp (ρ_ m).hom))
    (fun f g r => Mod.hom_ext _ _ rfl)

/-- The 1-morphism of the completion of an object. -/
abbrev trivialBimod (x : Cᴹᵒᵖ) : trivialMonad C ⟶ trivialMonad C :=
  SeparableMonad.doubleMopBimod (P := SeparableMonad.trivial (MonoidalSingleObj.star C))
    (Q := SeparableMonad.trivial (MonoidalSingleObj.star C))
    (MonadBimod.ofHom (a := MonoidalSingleObj.star C) (b := MonoidalSingleObj.star C)
      (unmop x : C))

/-- The projection `x ⊗ a ⟶ x ⊗_1 e a` is invertible. -/
instance isIso_trivialProjection (x a : Cᴹᵒᵖ) :
    IsIso ((tensorData (trivialBimod x)).π (trivialModule a)) :=
  isIso_colimit_cocone_parallelPair_of_eq
    (c := Cofork.ofπ _ ((tensorData (trivialBimod x)).balanced (trivialModule a))) (by
    change (ρ_ x).hom ▷ a = (α_ x (𝟙_ Cᴹᵒᵖ) a).hom ≫ x ◁ (λ_ a).hom
    simp) ((tensorData (trivialBimod x)).isColimit (trivialModule a))

/-- The projection as a map of modules. -/
def trivialProjection (x a : Cᴹᵒᵖ) : trivialModule (x ⊗ a) ≅
    (Bimod.leftModTensor (bimod (trivialBimod x))).obj (trivialModule a) :=
  modIso (@asIso _ _ _ _ _ (isIso_trivialProjection x a)) (by
    change (λ_ (x ⊗ a)).hom ≫ (tensorData (trivialBimod x)).π (trivialModule a) =
      𝟙_ Cᴹᵒᵖ ◁ (tensorData (trivialBimod x)).π (trivialModule a) ≫ _
    refine Eq.trans ?_ ((tensorData (trivialBimod x)).π_smul (trivialModule a)).symm
    change _ = (α_ (𝟙_ Cᴹᵒᵖ) x a).inv ≫ (λ_ x).hom ▷ a ≫ _
    simp)

omit [Preadditive Cᴹᵒᵖ] [MonoidalPreadditive Cᴹᵒᵖ] in
/-- The projection is natural in the module. -/
theorem trivialProjection_natural (x : Cᴹᵒᵖ) {a b : Cᴹᵒᵖ} (f : a ⟶ b) :
    x ◁ f ≫ (tensorData (trivialBimod x)).π (trivialModule b) =
      (tensorData (trivialBimod x)).π (trivialModule a) ≫
        ((Bimod.leftModTensor (bimod (trivialBimod x))).map
          (trivialModulesFunctor.map f)).hom :=
  (tensorData (trivialBimod x)).naturality (trivialModulesFunctor.map f)

/-- Tensoring over the trivial algebra with `x` is `a ↦ x ⊗ a`. -/
def trivialModulesNat (x : Cᴹᵒᵖ) :
    mulLeftHom k x ≫ trivialModules k ≅ trivialModules k ≫ leftModMap k (trivialBimod x) :=
  TensorCat.Suspension.homIsoMk
    (NatIso.ofComponents (fun a => trivialProjection x a) fun f =>
      Mod.hom_ext _ _ (trivialProjection_natural x f))
    fun (m : Cᴹᵒᵖ) c => Mod.hom_ext _ _ (by
      let T := Bimod.leftModTensor (bimod (trivialBimod x))
      let E : trivialModule m ⊙ᵣ c ≅ trivialModule (m ⊗ c) :=
        (modIso (Iso.refl (m ⊗ c)) (trivialModule_smul_tensor m c)).symm
      have h₁ := (tensorData (trivialBimod x)).π_μᵣ (trivialModule m) c
      have h₂ := (tensorData (trivialBimod x)).naturality E.inv
      have h₃ : (μᵣ T (trivialModule m) c).hom ≫
          (Functor.OplaxRightLinear.δᵣ T (trivialModule m) c).hom = 𝟙 _ :=
        congrArg Mod.Hom.hom (Functor.RightLinear.μᵣ_comp_δᵣ T (trivialModule m) c)
      change (tensorData (trivialBimod x)).π (trivialModule (m ⊗ c)) ≫ (T.map E.inv).hom ≫
          (Functor.OplaxRightLinear.δᵣ T (trivialModule m) c).hom =
        ((α_ x m c).inv ≫ 𝟙 ((x ⊗ m) ⊗ c)) ≫
          (tensorData (trivialBimod x)).π (trivialModule m) ▷ c
      rw [← reassoc_of% h₂, ← h₁]
      change x ◁ 𝟙 (m ⊗ c) ≫ ((α_ x m c).inv ≫ _ ≫ _) ≫ _ = _
      simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc,
        Category.comp_id]
      rw [h₃]
      erw [Category.comp_id])

/-- Cᴹᵒᵖ 2-morphism between objects acts on the first factor. -/
theorem trivialProjection_map₂ {x y : Cᴹᵒᵖ} (g : x ⟶ y) (φ : trivialBimod x ⟶ trivialBimod y)
    (hφ : (bimodHom φ).hom = g) (m : Cᴹᵒᵖ) :
    g ▷ m ≫ (tensorData (trivialBimod y)).π (trivialModule m) =
      (tensorData (trivialBimod x)).π (trivialModule m) ≫
        ((leftModMap₂ k φ).1.app (trivialModule m)).hom := by
  rw [π_leftModMap₂, hφ]

/-- At an identity the projection is the unitor. -/
theorem trivialProjection_id (φ : trivialBimod (𝟙_ Cᴹᵒᵖ) ⟶ 𝟙 (trivialMonad C))
    (hφ : (bimodHom φ).hom = 𝟙 (𝟙_ Cᴹᵒᵖ)) (m : Cᴹᵒᵖ) :
    (tensorData (trivialBimod (𝟙_ Cᴹᵒᵖ))).π (trivialModule m) ≫
        ((leftModMap₂ k φ).1.app (trivialModule m)).hom ≫
          ((leftModMapId k (trivialMonad C)).hom.1.app (trivialModule m)).hom = (λ_ m).hom := by
  rw [reassoc_of% π_leftModMap₂, hφ, π_leftModMapId]
  change 𝟙 (𝟙_ Cᴹᵒᵖ) ▷ m ≫ (λ_ m).hom = _
  simp

/-- At a composite the projection is made of the two projections. -/
theorem trivialProjection_comp (x y : Cᴹᵒᵖ)
    (φ : trivialBimod (y ⊗ x) ⟶ trivialBimod x ≫ trivialBimod y)
    (hφ : (bimodHom φ).hom = bimodCompπ (trivialBimod x) (trivialBimod y)) (m : Cᴹᵒᵖ) :
    (tensorData (trivialBimod (y ⊗ x))).π (trivialModule m) ≫
        ((leftModMap₂ k φ).1.app (trivialModule m)).hom ≫
          ((leftModMapComp k (trivialBimod x) (trivialBimod y)).hom.1.app
            (trivialModule m)).hom =
      (α_ y x m).hom ≫ (tensorData (trivialBimod y)).π (trivialModule (x ⊗ m)) ≫
        ((Bimod.leftModTensor (bimod (trivialBimod y))).map (trivialProjection x m).hom).hom := by
  rw [reassoc_of% π_leftModMap₂, hφ, ← (tensorData (trivialBimod y)).naturality]
  exact π_leftModMapComp k (trivialBimod x) (trivialBimod y) (trivialModule m)

/-- The naturality cells commute with the 2-morphisms. -/
theorem trivialModulesNat_naturality {x y : Cᴹᵒᵖ} (g : x ⟶ y) (φ : trivialBimod x ⟶ trivialBimod y)
    (hφ : (bimodHom φ).hom = g) :
    mulLeftMap k g ▷ trivialModules k ≫ (trivialModulesNat k y).hom =
      (trivialModulesNat k x).hom ≫ trivialModules k ◁ (leftModPseudofunctor k Cᴹᵒᵖ).map₂ φ :=
  Subtype.ext (NatTrans.ext (funext fun m => Mod.hom_ext _ _
    (trivialProjection_map₂ k g φ hφ m)))

/-- The naturality cell at the unit. -/
theorem trivialModulesNat_id (φ : trivialBimod (𝟙_ Cᴹᵒᵖ) ⟶ 𝟙 (trivialMonad C))
    (hφ : (bimodHom φ).hom = 𝟙 (𝟙_ Cᴹᵒᵖ)) :
    (trivialModulesNat k (𝟙_ Cᴹᵒᵖ)).hom ≫
        trivialModules k ◁
          ((leftModPseudofunctor k Cᴹᵒᵖ).map₂ φ ≫
            ((leftModPseudofunctor k Cᴹᵒᵖ).mapId (trivialMonad C)).hom) =
      Bicategory.whiskerRight (mulLeftOne k).hom (trivialModules k) ≫
        (Bicategory.leftUnitor (trivialModules k)).hom ≫
          (Bicategory.rightUnitor (trivialModules k)).inv :=
  Subtype.ext (NatTrans.ext (funext fun (m : Cᴹᵒᵖ) => Mod.hom_ext _ _ (by
    change (tensorData (trivialBimod (𝟙_ Cᴹᵒᵖ))).π (trivialModule m) ≫
        ((leftModMap₂ k φ).1.app (trivialModule m)).hom ≫
          ((leftModMapId k (trivialMonad C)).hom.1.app (trivialModule m)).hom =
      (λ_ m).hom ≫ 𝟙 m ≫ 𝟙 m
    rw [trivialProjection_id k φ hφ m]
    simp)))

/-- The naturality cell at a product. -/
theorem trivialModulesNat_comp (x y : Cᴹᵒᵖ)
    (φ : trivialBimod (y ⊗ x) ⟶ trivialBimod x ≫ trivialBimod y)
    (hφ : (bimodHom φ).hom = bimodCompπ (trivialBimod x) (trivialBimod y)) :
    (trivialModulesNat k (y ⊗ x)).hom ≫ trivialModules k ◁
        ((leftModPseudofunctor k Cᴹᵒᵖ).map₂ φ ≫
          ((leftModPseudofunctor k Cᴹᵒᵖ).mapComp (trivialBimod x) (trivialBimod y)).hom) =
      (mulLeftComp k x y).hom ▷ trivialModules k ≫ (Bicategory.associator _ _ _).hom ≫
        mulLeftHom k x ◁ (trivialModulesNat k y).hom ≫ (Bicategory.associator _ _ _).inv ≫
          (trivialModulesNat k x).hom ▷ leftModMap k (trivialBimod y) ≫
            (Bicategory.associator _ _ _).hom :=
  Subtype.ext (NatTrans.ext (funext fun (m : Cᴹᵒᵖ) => Mod.hom_ext _ _ (by
    change (tensorData (trivialBimod (y ⊗ x))).π (trivialModule m) ≫
        ((leftModMap₂ k φ).1.app (trivialModule m)).hom ≫
          ((leftModMapComp k (trivialBimod x) (trivialBimod y)).hom.1.app
            (trivialModule m)).hom =
      (α_ y x m).hom ≫ 𝟙 _ ≫ (tensorData (trivialBimod y)).π (trivialModule (x ⊗ m)) ≫ 𝟙 _ ≫
        ((Bimod.leftModTensor (bimod (trivialBimod y))).map (trivialProjection x m).hom).hom ≫ 𝟙 _
    rw [trivialProjection_comp k x y φ hφ m]
    simp)))

section Transformation

variable (C)
variable   [∀ a b : MonoidalSingleObj C, IsIdempotentComplete (a ⟶ b)]
  [∀ a b : MonoidalSingleObj Cᴹᵒᵖᴹᵒᵖ, IsIdempotentComplete (a ⟶ b)]

/-- The inclusion into the idempotent completion followed by the comparison with module
categories. -/
abbrev completedInclusion : MonoidalSingleObj C ⥤ᵖ SemisimpleModuleCat.{v, max u v} k Cᴹᵒᵖ :=
  ((IdempotentCompletion.inclusion (MonoidalSingleObj C)).comp (SeparableMonad.doubleMop)).comp
    (leftModPseudofunctor k Cᴹᵒᵖ)

/-- The equivalence of `Cᴹᵒᵖ` with the modules over the trivial algebra, at each object. -/
def transApp (a : MonoidalSingleObj C) : (inclusion k C).obj a ⟶ (completedInclusion k C).obj a :=
  trivialModules k

/-- Tensoring over the trivial algebra as a naturality cell. -/
def transNat {a b : MonoidalSingleObj C} (X : a ⟶ b) :
    (inclusion k C).map X ≫ transApp k C b ≅ transApp k C a ≫ (leftModPseudofunctor k Cᴹᵒᵖ).map
      (SeparableMonad.doubleMop.map
          ((IdempotentCompletion.inclusion (MonoidalSingleObj C)).map X)) :=
  trivialModulesNat k (mop (X : C))

omit [Preadditive Cᴹᵒᵖ] [MonoidalPreadditive Cᴹᵒᵖ] [HasCoequalizers Cᴹᵒᵖ]
  [∀ X : Cᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Cᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- A 2-morphism of the delooping in the completion. -/
abbrev transMap₂ {a b : MonoidalSingleObj C} {X Y : a ⟶ b} (f : X ⟶ Y) :
    trivialBimod (mop (X : C)) ⟶ trivialBimod (mop (Y : C)) :=
  SeparableMonad.doubleMop.map₂ ((IdempotentCompletion.inclusion (MonoidalSingleObj C)).map₂ f)

omit [Preadditive Cᴹᵒᵖ] [MonoidalPreadditive Cᴹᵒᵖ] [HasCoequalizers Cᴹᵒᵖ]
  [∀ X : Cᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Cᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The constraint of the completed inclusion at an identity. -/
abbrev transId (a : MonoidalSingleObj C) :
    trivialBimod (𝟙_ Cᴹᵒᵖ) ⟶ 𝟙 (trivialMonad C) :=
  (((IdempotentCompletion.inclusion (MonoidalSingleObj C)).comp
    SeparableMonad.doubleMop).mapId a).hom

omit [Preadditive Cᴹᵒᵖ] [MonoidalPreadditive Cᴹᵒᵖ] [HasCoequalizers Cᴹᵒᵖ]
  [∀ X : Cᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Cᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The constraint of the completed inclusion at a composite. -/
abbrev transComp {a b c : MonoidalSingleObj C} (f : a ⟶ b) (g : b ⟶ c) :
    trivialBimod (mop (g : C) ⊗ mop (f : C)) ⟶
      trivialBimod (mop (f : C)) ≫ trivialBimod (mop (g : C)) :=
  (((IdempotentCompletion.inclusion (MonoidalSingleObj C)).comp
    SeparableMonad.doubleMop).mapComp f g).hom

omit [Preadditive Cᴹᵒᵖ] [MonoidalPreadditive Cᴹᵒᵖ] [HasCoequalizers Cᴹᵒᵖ]
  [∀ X : Cᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Cᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The constraint of the completed inclusion at an identity is the identity. -/
theorem transId_hom (a : MonoidalSingleObj C) :
    (bimodHom (transId C a)).hom = 𝟙 (𝟙_ Cᴹᵒᵖ) :=
  Category.comp_id (𝟙 (𝟙_ Cᴹᵒᵖ))

omit [Preadditive Cᴹᵒᵖ] [MonoidalPreadditive Cᴹᵒᵖ] [HasCoequalizers Cᴹᵒᵖ]
  [∀ X : Cᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Cᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The constraint of the completed inclusion at a composite is the projection. -/
theorem transComp_hom {a b c : MonoidalSingleObj C} (f : a ⟶ b) (g : b ⟶ c) :
    (bimodHom (transComp C f g)).hom =
      bimodCompπ (trivialBimod (mop (f : C))) (trivialBimod (mop (g : C))) :=
  (congrArg Quiver.Hom.unmop
    ((congrArg (fun t => SeparableMonad.doubleMopTwo t ≫ (SeparableMonad.doubleMopComp
        (MonadBimod.ofHom f) (MonadBimod.ofHom g)).hom.hom)
      (IdempotentCompletion.ofHomCompIso_hom f g)).trans
    (MonadBimod.RelativeComposite.π_comparison_hom
      (SeparableMonad.doubleMopRel (P := .trivial a) (Q := .trivial b) (R := .trivial c)
        (MonadBimod.ofHom f) (MonadBimod.ofHom g))
      (IdempotentCompletion.rel _ _))) :)

omit [Preadditive Cᴹᵒᵖ] [MonoidalPreadditive Cᴹᵒᵖ] [HasCoequalizers Cᴹᵒᵖ]
  [∀ X : Cᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Cᴹᵒᵖ, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The 2-morphism in the completion has the same underlying map. -/
theorem transMap₂_hom {a b : MonoidalSingleObj C} {X Y : a ⟶ b} (f : X ⟶ Y) :
    (bimodHom (transMap₂ C f)).hom = Quiver.Hom.mop (C := C) f := rfl

/-- **The inclusion of the delooping factors through the idempotent completion**, by the
equivalence of `Cᴹᵒᵖ` with the modules over the trivial algebra. -/
def inclusionTrans :
    Pseudofunctor.StrongTrans (inclusion k C) (completedInclusion k C) where
  app a := transApp k C a
  naturality X := transNat k C X
  naturality_naturality {a b X Y} f := by
    have h := trivialModulesNat_naturality k (Quiver.Hom.mop (C := C) f) (transMap₂ C f)
        (transMap₂_hom C f)
    change (inclusion k C).map₂ f ▷ transApp k C b ≫ (transNat k C Y).hom =
      (transNat k C X).hom ≫ transApp k C a ◁ (leftModPseudofunctor k Cᴹᵒᵖ).map₂ (transMap₂ C f)
    exact h
  naturality_id a := by
    obtain rfl : a = MonoidalSingleObj.star C := rfl
    exact trivialModulesNat_id k (transId C _) (transId_hom C _)
  naturality_comp {a b c} f g := by
    obtain rfl : a = MonoidalSingleObj.star C := rfl
    obtain rfl : b = MonoidalSingleObj.star C := rfl
    obtain rfl : c = MonoidalSingleObj.star C := rfl
    exact trivialModulesNat_comp k (mop (f : C)) (mop (g : C)) (transComp C f g)
        (transComp_hom C f g)

end Transformation

end HigherFusion.Suspension

end
