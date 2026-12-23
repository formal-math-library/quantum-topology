import Canon.Lemmas.GeometricCanonicalBasis.ModulePullback
import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.CategoryTheory.Functor.Flat

/-!
# Exactness of the inverse image of sheaves of modules

Let `F : C ⥤ D` be a continuous, representably flat functor between sites, `R` and `S` sheaves of
rings on `C` and on `D`, and `φ` a morphism from `R` to the direct image of `S`. The inverse image
of a presheaf on `C` is computed by filtered colimits. If `φ` makes `S` the inverse image of `R`,
then the inverse image functor from `R`-modules to `S`-modules is exact.

## Main definitions

* `extension F G`: the inverse image of a presheaf `G`.
* `extensionDesc φ`: the morphism out of the inverse image given by a morphism to a direct image.

## Main results

* `preservesFiniteLimits_pullback`: the inverse image of sheaves of modules is exact.
-/

open CategoryTheory Limits Opposite

universe u

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] hasColimitsOfShape_of_finallySmall
  IsFiltered.isSifted FinallySmall.preservesColimitsOfShape_of_isFiltered

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D] (F : C ⥤ D)

instance initiallySmall_structuredArrow (V : D) : InitiallySmall.{u + 1} (StructuredArrow V F) :=
  have : EssentiallySmall.{u + 1} (StructuredArrow V F) :=
    essentiallySmall_of_small_of_locallySmall _
  initiallySmall_of_essentiallySmall _

section Extension

variable {E : Type*} [Category* E] [HasColimitsOfSize.{u + 1, u + 1} E] (G : Cᵒᵖ ⥤ E)

/-- The diagram of the values of `G` on the objects `U` with a morphism from `V` to `F U`. -/
abbrev neighbourhoods (V : D) : (StructuredArrow V F)ᵒᵖ ⥤ E :=
  (StructuredArrow.proj V F).op ⋙ G

variable {F G}

/-- The morphism from the value of `G` on `U` to the colimit of the diagram `neighbourhoods`. -/
def neighbourhoodsι {V : D} {U : C} (h : V ⟶ F.obj U) :
    G.obj (op U) ⟶ colimit (neighbourhoods F G V) :=
  colimit.ι (neighbourhoods F G V) (op (StructuredArrow.mk h))

/-- A morphism out of the colimit is determined by what it does on the values of `G`. -/
theorem neighbourhoods_hom_ext {V : D} {X : E} {a b : colimit (neighbourhoods F G V) ⟶ X}
    (w : ∀ (U : C) (h : V ⟶ F.obj U), neighbourhoodsι h ≫ a = neighbourhoodsι h ≫ b) : a = b :=
  colimit.hom_ext fun A ↦ w A.unop.right A.unop.hom

variable (F G)

/-- The morphism between the colimits of the diagrams `neighbourhoods` given by a morphism. -/
def neighbourhoodsMap {V W : D} (f : W ⟶ V) :
    colimit (neighbourhoods F G V) ⟶ colimit (neighbourhoods F G W) :=
  colimit.pre (neighbourhoods F G W) (StructuredArrow.map f).op

/-- A morphism `W ⟶ V` acts on the colimits by composition. -/
@[reassoc (attr := simp)]
theorem neighbourhoodsι_map {V W : D} (f : W ⟶ V) {U : C} (h : V ⟶ F.obj U) :
    neighbourhoodsι h ≫ neighbourhoodsMap F G f = neighbourhoodsι (f ≫ h) :=
  colimit.ι_pre (neighbourhoods F G W) (StructuredArrow.map f).op (op (StructuredArrow.mk h))

/-- The inverse image of a presheaf: its value on `V` is the colimit of the values of `G` on the
objects `U` with a morphism from `V` to `F U`. -/
def extension : Dᵒᵖ ⥤ E where
  obj V := colimit (neighbourhoods F G V.unop)
  map f := neighbourhoodsMap F G f.unop
  map_id V := neighbourhoods_hom_ext fun U h ↦ by simp
  map_comp f g := neighbourhoods_hom_ext fun U h ↦ by simp

variable {F G}

/-- The morphism from the value of `G` on `U` to the value of its inverse image on an object `V`
with a morphism to `F U`. -/
def toExtension {V : D} {U : C} (h : V ⟶ F.obj U) :
    G.obj (op U) ⟶ (extension F G).obj (op V) :=
  neighbourhoodsι h

/-- A section and its restriction have the same image in the inverse image. -/
theorem map_toExtension {V : D} {U U' : C} (h : V ⟶ F.obj U) (g : U ⟶ U') :
    G.map g.op ≫ toExtension h = toExtension (h ≫ F.map g) :=
  colimit.w (neighbourhoods F G V)
    (StructuredArrow.homMk (f := .mk h) (f' := .mk (h ≫ F.map g)) g rfl).op

/-- Restriction in the inverse image is composition of the morphisms to `F U`. -/
@[reassoc]
theorem toExtension_map {V W : D} (f : W ⟶ V) {U : C} (h : V ⟶ F.obj U) :
    toExtension h ≫ (extension F G).map f.op = toExtension (f ≫ h) :=
  neighbourhoodsι_map F G f h

/-- A morphism out of a value of the inverse image is determined by what it does on the values of
`G`. -/
theorem toExtension_hom_ext {V : D} {X : E} {a b : (extension F G).obj (op V) ⟶ X}
    (w : ∀ (U : C) (h : V ⟶ F.obj U), toExtension h ≫ a = toExtension h ≫ b) : a = b :=
  neighbourhoods_hom_ext w

variable {H : Dᵒᵖ ⥤ E} (φ : G ⟶ F.op ⋙ H)

/-- The value on `V` of the morphism `extensionDesc`. -/
def extensionDescApp (V : D) : (extension F G).obj (op V) ⟶ H.obj (op V) :=
  colimit.desc (neighbourhoods F G V)
    { pt := H.obj (op V)
      ι :=
        { app := fun A ↦ φ.app (op A.unop.right) ≫ H.map A.unop.hom.op
          naturality := fun A B g ↦ by
            have h₁ := φ.naturality g.unop.right.op
            have h₂ : B.unop.hom ≫ F.map g.unop.right = A.unop.hom := StructuredArrow.w g.unop
            dsimp at h₁ ⊢
            rw [Category.comp_id, ← h₂, op_comp, H.map_comp]
            exact (reassoc_of% h₁) (H.map B.unop.hom.op) } }

/-- The morphism out of the inverse image is the given one on the values of `G`, followed by
restriction. -/
@[reassoc]
theorem toExtension_descApp {V : D} {U : C} (h : V ⟶ F.obj U) :
    toExtension h ≫ extensionDescApp φ V = φ.app (op U) ≫ H.map h.op :=
  colimit.ι_desc _ _

/-- The morphism out of the inverse image of `G` that corresponds to a morphism from `G` to a direct
image. -/
def extensionDesc : extension F G ⟶ H where
  app V := extensionDescApp φ V.unop
  naturality V W f := toExtension_hom_ext fun U h ↦ by
    refine ((toExtension_map_assoc f.unop h _).trans (toExtension_descApp φ _)).trans ?_
    refine Eq.trans ?_ (toExtension_descApp_assoc φ h _).symm
    rw [op_comp, H.map_comp]
    rfl

/-- The morphism from a presheaf to the direct image of its inverse image. -/
def extensionUnit : G ⟶ F.op ⋙ extension F G where
  app U := toExtension (𝟙 (F.obj U.unop))
  naturality U U' g := by
    refine (map_toExtension (𝟙 (F.obj U'.unop)) g.unop).trans ?_
    refine Eq.trans ?_ (toExtension_map (F.map g.unop) (𝟙 (F.obj U.unop))).symm
    simp

/-- Every section of the inverse image that comes from `U` is a restriction of one on `F U`. -/
theorem extensionUnit_app_map {V : D} {U : C} (h : V ⟶ F.obj U) :
    extensionUnit.app (op U) ≫ (extension F G).map h.op = toExtension h :=
  (toExtension_map h (𝟙 (F.obj U))).trans (by rw [Category.comp_id])

/-- The morphism out of the inverse image gives back the morphism to the direct image. -/
@[simp]
theorem extensionUnit_desc : extensionUnit ≫ F.op.whiskerLeft (extensionDesc φ) = φ := by
  ext U
  refine (toExtension_descApp φ (𝟙 (F.obj U.unop))).trans ?_
  simp

/-- A morphism out of the inverse image is determined by the morphism to the direct image. -/
theorem extension_hom_ext {ψ ψ' : extension F G ⟶ H}
    (w : extensionUnit ≫ F.op.whiskerLeft ψ = extensionUnit ≫ F.op.whiskerLeft ψ') : ψ = ψ' := by
  ext V
  refine toExtension_hom_ext fun U h ↦ ?_
  rw [← extensionUnit_app_map, Category.assoc, Category.assoc, ψ.naturality, ψ'.naturality]
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ H.map h.op) (congr_app w (op U))

end Extension

section Modules

variable {F} [RepresentablyFlat F] {R : Cᵒᵖ ⥤ RingCat.{u + 1}} (M : PresheafOfModules.{u + 1} R)

/-- The presheaf of modules on the objects `U` with a morphism from `V` to `F U`. -/
abbrev neighbourhoodModules (V : D) : PresheafOfModules.{u + 1} (neighbourhoods F R V) :=
  (PresheafOfModules.pushforward₀ (StructuredArrow.proj V F) R).obj M

/-- The colimit of the presheaf of modules on the objects `U` with a morphism from `V` to `F U`. -/
abbrev NeighbourhoodColimit (V : D) : Type (u + 1) :=
  PresheafOfModules.ModuleColimit (colimit.isColimit (neighbourhoods F R V))
    (colimit.isColimit (neighbourhoodModules M V).presheaf)

instance (V : Dᵒᵖ) : Module ((extension F R).obj V) ((extension F M.presheaf).obj V) :=
  inferInstanceAs (Module (colimit.cocone (neighbourhoods F R V.unop)).pt
    (NeighbourhoodColimit M V.unop))

/-- The morphism to the inverse image respects scalars. -/
theorem toExtension_smul {V : D} {U : C} (h : V ⟶ F.obj U) (r : R.obj (op U)) (m : M.obj (op U)) :
    (toExtension h : M.presheaf.obj (op U) ⟶ _) (r • m) =
      (toExtension h : R.obj (op U) ⟶ _) r • (toExtension h : M.presheaf.obj (op U) ⟶ _) m :=
  (PresheafOfModules.ModuleColimit.smul_eq (colimit.isColimit (neighbourhoods F R V))
    (colimit.isColimit (neighbourhoodModules M V).presheaf)
      (U := op (StructuredArrow.mk h)) r m).symm

/-- Every section of the inverse image comes from a section of the module. -/
theorem exists_toExtension_eq {V : D} (m : (extension F M.presheaf).obj (op V)) :
    ∃ (U : C) (h : V ⟶ F.obj U) (m' : M.obj (op U)),
      (toExtension h : M.presheaf.obj (op U) ⟶ _) m' = m := by
  obtain ⟨A, m', h⟩ := PresheafOfModules.ModuleColimit.ιM_jointly_surjective
    (hcR := colimit.isColimit (neighbourhoods F R V))
    (hcM := colimit.isColimit (neighbourhoodModules M V).presheaf) m
  exact ⟨A.unop.right, A.unop.hom, m', h⟩

/-- A scalar and a section of the inverse image come from one and the same object `U`. -/
theorem exists_toExtension_eq₂ {V : D} (r : (extension F R).obj (op V))
    (m : (extension F M.presheaf).obj (op V)) :
    ∃ (U : C) (h : V ⟶ F.obj U) (r' : R.obj (op U)) (m' : M.obj (op U)),
      (toExtension h : R.obj (op U) ⟶ _) r' = r ∧
        (toExtension h : M.presheaf.obj (op U) ⟶ _) m' = m := by
  obtain ⟨A, r', m', h, h'⟩ := PresheafOfModules.ModuleColimit.jointly_surjective₂
    (hcR := colimit.isColimit (neighbourhoods F R V))
    (hcM := colimit.isColimit (neighbourhoodModules M V).presheaf) r m
  exact ⟨A.unop.right, A.unop.hom, r', m', h, h'⟩

/-- Restriction in the inverse image respects scalars. -/
theorem extension_map_smul {V W : Dᵒᵖ} (f : V ⟶ W) (r : (extension F R).obj V)
    (m : (extension F M.presheaf).obj V) :
    (extension F M.presheaf).map f (r • m) =
      (extension F R).map f r • (extension F M.presheaf).map f m := by
  obtain ⟨U, h, r, m, rfl, rfl⟩ := exists_toExtension_eq₂ M r m
  rw [← toExtension_smul]
  refine (ConcreteCategory.congr_hom (toExtension_map (G := M.presheaf) f.unop h) (r • m)).trans ?_
  refine (toExtension_smul M (f.unop ≫ h) r m).trans ?_
  exact congrArg₂ (· • ·) (ConcreteCategory.congr_hom (toExtension_map (G := R) f.unop h) r).symm
    (ConcreteCategory.congr_hom (toExtension_map (G := M.presheaf) f.unop h) m).symm

/-- The inverse image of a presheaf of modules. -/
def extensionModules : PresheafOfModules.{u + 1} (extension F R) :=
  PresheafOfModules.ofPresheaf (extension F M.presheaf) fun _ _ ↦ extension_map_smul M

variable {M} {S : Dᵒᵖ ⥤ RingCat.{u + 1}} (φ : R ⟶ F.op ⋙ S) {N : PresheafOfModules.{u + 1} S}

omit [RepresentablyFlat F] in
/-- The value of `extensionDesc` on a scalar that comes from `U`. -/
theorem extensionDescApp_apply {V : D} {U : C} (h : V ⟶ F.obj U) (r : R.obj (op U)) :
    (extensionDesc φ).app (op V) ((toExtension h : R.obj (op U) ⟶ _) r) =
      S.map h.op (φ.app (op U) r) :=
  ConcreteCategory.congr_hom (toExtension_descApp φ h) r

omit [RepresentablyFlat F] in
/-- The value of `extensionDesc` on a section of a module that comes from `U`. -/
theorem extensionDescApp_presheaf_apply (g : M.presheaf ⟶ F.op ⋙ N.presheaf) {V : D} {U : C}
    (h : V ⟶ F.obj U) (m : M.obj (op U)) :
    (extensionDesc g).app (op V) ((toExtension h : M.presheaf.obj (op U) ⟶ _) m) =
      N.map h.op (g.app (op U) m) :=
  ConcreteCategory.congr_hom (toExtension_descApp g h) m

/-- Morphisms out of the inverse image of a presheaf of modules are the same as morphisms to the
direct image. -/
def extensionModulesHomEquiv :
    (extensionModules (F := F) M ⟶ (PresheafOfModules.restrictScalars (extensionDesc φ)).obj N) ≃
      (M ⟶ (PresheafOfModules.pushforward φ).obj N) where
  toFun g := PresheafOfModules.homMk
    (extensionUnit ≫ F.op.whiskerLeft ((PresheafOfModules.toPresheaf _).map g)) fun U r m ↦ by
      refine (congrArg (g.app (op (F.obj U.unop)))
        (toExtension_smul M (𝟙 (F.obj U.unop)) r m)).trans ?_
      refine (map_smul (g.app (op (F.obj U.unop))).hom _ _).trans ?_
      exact congrArg (fun s : S.obj (op (F.obj U.unop)) ↦ s •
        (show N.obj (op (F.obj U.unop)) from g.app (op (F.obj U.unop))
          ((toExtension (𝟙 (F.obj U.unop)) : M.presheaf.obj U ⟶ _) m)))
        ((extensionDescApp_apply φ (𝟙 (F.obj U.unop)) r).trans (by simp))
  invFun g := PresheafOfModules.homMk
    (extensionDesc (H := N.presheaf) ((PresheafOfModules.toPresheaf _).map g)) fun V r m ↦ by
      obtain ⟨U, h, r, m, rfl, rfl⟩ := exists_toExtension_eq₂ (V := V.unop) M r m
      refine (congrArg ((extensionDesc (H := N.presheaf)
        ((PresheafOfModules.toPresheaf _).map g)).app V) (toExtension_smul M h r m).symm).trans ?_
      refine (extensionDescApp_presheaf_apply _ h (r • m)).trans ?_
      refine (congrArg (N.map h.op) (map_smul (g.app (op U)).hom r m)).trans ?_
      refine (N.map_smul h.op (φ.app (op U) r) (g.app (op U) m)).trans ?_
      exact congrArg₂ (fun (s : S.obj V) (n : N.obj V) ↦ s • n) (extensionDescApp_apply φ h r).symm
        (extensionDescApp_presheaf_apply ((PresheafOfModules.toPresheaf _).map g) h m).symm
  left_inv g := (PresheafOfModules.toPresheaf _).map_injective (extension_hom_ext
    (extensionUnit_desc (H := N.presheaf)
      (extensionUnit ≫ F.op.whiskerLeft ((PresheafOfModules.toPresheaf _).map g))))
  right_inv g := (PresheafOfModules.toPresheaf _).map_injective
    (extensionUnit_desc (H := N.presheaf) ((PresheafOfModules.toPresheaf _).map g))

variable {M' : PresheafOfModules.{u + 1} R}

variable (F) in
/-- The additive morphism between the inverse images that a morphism of presheaves of modules
induces. -/
def extensionPresheafMap (g : M ⟶ M') : extension F M.presheaf ⟶ extension F M'.presheaf :=
  extensionDesc ((PresheafOfModules.toPresheaf _).map g ≫ extensionUnit)

omit [RepresentablyFlat F] in
/-- The morphism between inverse images is the given one on the values of `M`. -/
theorem toExtension_presheafMap (g : M ⟶ M') {V : D} {U : C} (h : V ⟶ F.obj U) :
    toExtension h ≫ (extensionPresheafMap F g).app (op V) =
      ((PresheafOfModules.toPresheaf _).map g).app (op U) ≫ toExtension h :=
  (toExtension_descApp _ h).trans ((Category.assoc _ _ _).trans
    (congrArg (((PresheafOfModules.toPresheaf _).map g).app (op U) ≫ ·) (extensionUnit_app_map h)))

omit [RepresentablyFlat F] in
/-- The value of `extensionPresheafMap` on a section that comes from `U`. -/
theorem extensionPresheafMap_apply (g : M ⟶ M') {V : D} {U : C} (h : V ⟶ F.obj U)
    (m : M.obj (op U)) :
    (extensionPresheafMap F g).app (op V) ((toExtension h : M.presheaf.obj (op U) ⟶ _) m) =
      (toExtension h : M'.presheaf.obj (op U) ⟶ _) (g.app (op U) m) :=
  ConcreteCategory.congr_hom (toExtension_presheafMap g h) m

variable (F R) in
/-- The inverse image functor on presheaves of modules. -/
def extensionModulesFunctor :
    PresheafOfModules.{u + 1} R ⥤ PresheafOfModules.{u + 1} (extension F R) where
  obj M := extensionModules M
  map {M M'} g := PresheafOfModules.homMk (extensionPresheafMap F g) fun V r m ↦ by
      obtain ⟨U, h, r, m, rfl, rfl⟩ := exists_toExtension_eq₂ (V := V.unop) M r m
      refine (congrArg ((extensionPresheafMap F g).app V) (toExtension_smul M h r m).symm).trans ?_
      refine (extensionPresheafMap_apply g h (r • m)).trans ?_
      refine (congrArg (toExtension h : M'.presheaf.obj (op U) ⟶ _)
        (map_smul (g.app (op U)).hom r m)).trans ?_
      refine (toExtension_smul M' h r (g.app (op U) m)).trans ?_
      exact congrArg (fun x : (extension F M'.presheaf).obj V ↦
        (toExtension h : R.obj (op U) ⟶ _) r • x) (extensionPresheafMap_apply g h m).symm
  map_id M := by
    ext V m
    obtain ⟨U, h, m, rfl⟩ := exists_toExtension_eq (V := V.unop) M m
    exact extensionPresheafMap_apply (𝟙 M) h m
  map_comp {M M' M''} g g' := by
    ext V m
    obtain ⟨U, h, m, rfl⟩ := exists_toExtension_eq (V := V.unop) M m
    refine (extensionPresheafMap_apply (g ≫ g') h m).trans ?_
    refine (extensionPresheafMap_apply g' h (g.app (op U) m)).symm.trans ?_
    exact congrArg ((extensionPresheafMap F g').app V) (extensionPresheafMap_apply g h m).symm

instance preservesColimitsOfShape_neighbourhoods (V : D) :
    PreservesColimitsOfShape (StructuredArrow V F)ᵒᵖ (forget AddCommGrpCat.{u + 1}) :=
  FinallySmall.preservesColimitsOfShape_of_isFiltered.{u + 1} _ _

/-- A section vanishes in the inverse image exactly if it vanishes after a restriction. -/
theorem toExtension_eq_zero_iff {V : D} {U : C} (h : V ⟶ F.obj U) (m : M.obj (op U)) :
    (toExtension h : M.presheaf.obj (op U) ⟶ _) m = 0 ↔
      ∃ (U' : C) (k : U' ⟶ U) (h' : V ⟶ F.obj U'), h' ≫ F.map k = h ∧ M.map k.op m = 0 := by
  constructor
  · intro hm
    obtain ⟨A, f, hf⟩ := ((colimit.isColimit (neighbourhoods F M.presheaf V)).eq_iff'
      (i := op (StructuredArrow.mk h)) m 0).1 (hm.trans (map_zero _).symm)
    exact ⟨A.unop.right, f.unop.right, A.unop.hom, StructuredArrow.w f.unop,
      hf.trans (map_zero _)⟩
  · rintro ⟨U', k, h', rfl, hm⟩
    have := ConcreteCategory.congr_hom (map_toExtension (G := M.presheaf) h' k) m
    refine this.symm.trans ?_
    refine (congrArg (toExtension h' : M.presheaf.obj (op U') ⟶ _) hm).trans (map_zero _)

instance (g : M ⟶ M') [Mono g] : Mono ((extensionModulesFunctor F R).map g) := by
  refine PresheafOfModules.mono_of_injective fun V ↦ ?_
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨U, h, m, rfl⟩ := exists_toExtension_eq (V := V.unop) M x
  replace hx := (extensionPresheafMap_apply g h m).symm.trans hx
  obtain ⟨U', k, h', hh', hk⟩ := (toExtension_eq_zero_iff h (g.app (op U) m)).1 hx
  refine (toExtension_eq_zero_iff h m).2 ⟨U', k, h', hh', ?_⟩
  refine PresheafOfModules.injective_of_mono g (op U') ?_
  exact (PresheafOfModules.naturality_apply g k.op m).trans
    (hk.trans (map_zero (g.app (op U')).hom).symm)

/-- The value, on a section that comes from `U`, of the morphism that belongs to a morphism to the
direct image. -/
theorem extensionModulesHomEquiv_symm_apply (g : M ⟶ (PresheafOfModules.pushforward φ).obj N)
    {V : D} {U : C} (h : V ⟶ F.obj U) (m : M.obj (op U)) :
    ((extensionModulesHomEquiv φ).symm g).app (op V)
        ((toExtension h : M.presheaf.obj (op U) ⟶ _) m) =
      N.map h.op (g.app (op U) m) :=
  extensionDescApp_presheaf_apply _ h m

/-- A morphism out of the inverse image of a module is determined by the sections that come from
`C`. -/
theorem extensionModules_hom_ext {P : PresheafOfModules.{u + 1} (extension F R)}
    {g g' : extensionModules (F := F) M ⟶ P}
    (w : ∀ (V : D) (U : C) (h : V ⟶ F.obj U) (m : M.obj (op U)),
      g.app (op V) ((toExtension h : M.presheaf.obj (op U) ⟶ _) m) =
        g'.app (op V) ((toExtension h : M.presheaf.obj (op U) ⟶ _) m)) : g = g' := by
  ext V m
  obtain ⟨U, h, m, rfl⟩ := exists_toExtension_eq (V := V.unop) M m
  exact w V.unop U h m

/-- The correspondence between morphisms is natural in the module on `C`. -/
theorem extensionModulesHomEquiv_naturality_left_symm (f : M' ⟶ M)
    (g : M ⟶ (PresheafOfModules.pushforward φ).obj N) :
    (extensionModulesHomEquiv φ).symm (f ≫ g) =
      (extensionModulesFunctor F R).map f ≫ (extensionModulesHomEquiv φ).symm g := by
  refine extensionModules_hom_ext fun V U h m ↦ ?_
  refine (extensionModulesHomEquiv_symm_apply φ (f ≫ g) h m).trans ?_
  refine (extensionModulesHomEquiv_symm_apply φ g h (f.app (op U) m)).symm.trans ?_
  exact congrArg (((extensionModulesHomEquiv φ).symm g).app (op V))
    (extensionPresheafMap_apply f h m).symm

end Modules

section Sheaves

variable {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F} [RepresentablyFlat F]
  [F.IsContinuous J K] {R : Sheaf J RingCat.{u + 1}} {S : Sheaf K RingCat.{u + 1}}
  (φ : R ⟶ (F.sheafPushforwardContinuous RingCat.{u + 1} J K).obj S)
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [Presheaf.IsLocallyInjective K (extensionDesc (F := F) (G := R.obj) (H := S.obj) φ.hom)]
  [Presheaf.IsLocallySurjective K (extensionDesc (F := F) (G := R.obj) (H := S.obj) φ.hom)]

/-- The inverse image functor on sheaves of modules, for a sheaf of rings that is the inverse image
of another one: the sheaf associated to the inverse image of presheaves. -/
def sheafExtension : SheafOfModules.{u + 1} R ⥤ SheafOfModules.{u + 1} S :=
  SheafOfModules.forget R ⋙ extensionModulesFunctor F R.obj ⋙
    PresheafOfModules.sheafification (extensionDesc (F := F) (G := R.obj) (H := S.obj) φ.hom)

/-- The inverse image functor on sheaves of modules is left adjoint to the direct image. -/
def sheafExtensionAdjunction : sheafExtension φ ⊣ SheafOfModules.pushforward.{u + 1} φ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N ↦
        ((PresheafOfModules.sheafificationAdjunction
          (extensionDesc (F := F) (G := R.obj) (H := S.obj) φ.hom)).homEquiv _ _).trans
          ((extensionModulesHomEquiv (M := M.val) (N := N.val) φ.hom).trans
            ((SheafOfModules.fullyFaithfulForget R).homEquiv
              (Y := (SheafOfModules.pushforward φ).obj N)).symm)
      homEquiv_naturality_left_symm := by
        intro M M' N f g
        exact (congrArg ((PresheafOfModules.sheafificationAdjunction _).homEquiv _ N).symm
          (extensionModulesHomEquiv_naturality_left_symm (N := N.val) φ.hom f.val g.val)).trans
          (Adjunction.homEquiv_naturality_left_symm _ _ _)
      homEquiv_naturality_right := by
        intro M N N' f g
        rfl }

instance : (sheafExtension φ).PreservesMonomorphisms where
  preserves f _ := by
    have : Mono ((SheafOfModules.forget R).map f) := inferInstance
    have : Mono ((extensionModulesFunctor F R.obj).map ((SheafOfModules.forget R).map f)) :=
      inferInstance
    exact inferInstanceAs (Mono ((PresheafOfModules.sheafification
      (extensionDesc (F := F) (G := R.obj) (H := S.obj) φ.hom)).map
        ((extensionModulesFunctor F R.obj).map ((SheafOfModules.forget R).map f))))

variable [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

/-- The inverse image of sheaves of modules is exact. -/
theorem preservesFiniteLimits_pullback :
    PreservesFiniteLimits (SheafOfModules.pullback.{u + 1} φ) := by
  have : (SheafOfModules.pullback.{u + 1} φ).PreservesMonomorphisms :=
    .of_iso ((sheafExtensionAdjunction φ).leftAdjointUniq
      (SheafOfModules.pullbackPushforwardAdjunction.{u + 1} φ))
  have : (SheafOfModules.pushforward.{u + 1} φ).Additive := { map_add := rfl }
  have : (SheafOfModules.pullback.{u + 1} φ).Additive :=
    (SheafOfModules.pullbackPushforwardAdjunction.{u + 1} φ).left_adjoint_additive
  have := Functor.preservesHomology_of_preservesMonos_and_cokernels
    (SheafOfModules.pullback.{u + 1} φ)
  exact Functor.preservesFiniteLimits_of_preservesHomology _

end Sheaves

end ComparisonTheorems.GeometricCanonicalBasis
