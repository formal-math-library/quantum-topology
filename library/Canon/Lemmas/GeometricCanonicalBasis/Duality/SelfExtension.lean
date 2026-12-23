import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedPlus
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# The action of a natural extension on the derived category

Let `E` be an endofunctor of an abelian category with natural short exact sequences
`0 ⟶ K ⟶ E K ⟶ K ⟶ 0`. Their connecting morphisms are a natural transformation `K ⟶ K⟦1⟧` on the
derived category.

## Main definitions and results

* `SelfExtension`: a natural extension of the identity functor by itself.
* `SelfExtension.action`, `SelfExtension.actionPlus`: the natural transformation on the derived
  category and on the bounded below derived category.
* `SelfExtension.single_distinguished`: the value of the action at an object of the abelian
  category.
* `SelfExtension.map_actionPlus_app`: compatibility with right derived functors.
-/

open CategoryTheory Limits DerivedCategory Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

section ShiftedHom

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] {X Y : C} {a : ℤ}

/-- Natural transformations that commute with the shifts are natural for shifted morphisms. -/
theorem shiftedHom_map_comp_app {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ] (τ : F ⟶ G)
    [NatTrans.CommShift τ ℤ] (f : ShiftedHom X Y a) :
    f.map F ≫ (τ.app Y)⟦a⟧' = τ.app X ≫ f.map G := by
  have h := f.map_naturality τ
  rwa [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] at h

/-- Faithful functors are injective on shifted morphisms. -/
theorem shiftedHom_map_injective (F : C ⥤ D) [F.CommShift ℤ] [F.Faithful] {f g : ShiftedHom X Y a}
    (h : f.map F = g.map F) : f = g :=
  F.map_injective ((cancel_mono _).1 h)

/-- Full functors are surjective on shifted morphisms. -/
theorem exists_shiftedHom_map_eq (F : C ⥤ D) [F.CommShift ℤ] [F.Full]
    (g : ShiftedHom (F.obj X) (F.obj Y) a) : ∃ f : ShiftedHom X Y a, f.map F = g :=
  ⟨F.preimage (g ≫ (F.commShiftIso a).inv.app Y), by
    rw [ShiftedHom.map, Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _⟩

/-- Composing a shifted morphism with the shift of the identity does not change it. -/
theorem comp_map_id (f : ShiftedHom X Y a) : f ≫ (𝟙 Y)⟦a⟧' = f := by
  simp

end ShiftedHom

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

section Split

open CochainComplex HomComplex

variable {S : ShortComplex (CochainComplex A ℤ)} (k : S.X₃ ⟶ S.X₁⟦(1 : ℤ)⟧)
  (r : ∀ n, S.X₂.X n ⟶ S.X₁.X n) (hr : ∀ n, S.f.f n ≫ r n = 𝟙 _)
  (hk : ∀ n, S.g.f n ≫ k.f n = S.X₂.d n (n + 1) ≫ r (n + 1) - r n ≫ S.X₁.d n (n + 1))

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
include hr hk in
/-- If a sequence of complexes splits in every degree, the splittings describe the connecting
morphism. -/
theorem triangleOfSESδ_eq_of_splitting [HasDerivedCategory A] (hS : S.ShortExact) :
    triangleOfSESδ hS = Q.map k ≫ (Q.commShiftIso (1 : ℤ)).hom.app S.X₁ := by
  have := mappingCone.quasiIso_descShortComplex hS
  rw [← cancel_epi (Q.map (mappingCone.descShortComplex S)), descShortComplex_triangleOfSESδ,
    ← Q.map_comp_assoc]
  refine congrArg (· ≫ _) (Q_map_eq_of_homotopy _ (mappingCone.descHomotopy _ _ _ 0
    ((Cochain.ofHoms r).rightShift 1 (-1) (by lia)) ?_ ?_)).symm
  · ext p q hpq
    obtain rfl : p = q + 1 := by lia
    rw [δ_zero, zero_add, Cochain.add_v, Cochain.comp_v _ _ _ (q + 1) q q hpq (add_zero q),
      Cochain.comp_v _ _ _ (q + 1) q q hpq (add_zero q),
      Cochain.comp_v _ _ _ (q + 1) (q + 1) q (add_zero _) hpq,
      Cochain.rightShift_v _ _ _ _ _ _ _ _ (add_zero (q + 1)), Cochain.ofHom_v, Cochain.ofHom_v,
      Cochain.ofHom_v, HomologicalComplex.comp_f, mappingCone.inl_v_descShortComplex_f_assoc,
      zero_comp, Cochain.ofHoms_v, reassoc_of% hr]
    simp
  · ext p
    rw [Cochain.add_v, δ_v (-1) 0 (by lia) _ p p (by lia) (p - 1) (p + 1) rfl rfl,
      Cochain.rightShift_v _ _ _ _ _ _ _ _ (add_zero p),
      Cochain.rightShift_v _ _ _ _ _ _ _ _ (add_zero (p + 1)), Cochain.ofHom_v, Cochain.ofHom_v,
      Cochain.ofHoms_v, Cochain.ofHoms_v, mappingCone.inr_descShortComplex_assoc,
      HomologicalComplex.comp_f, HomologicalComplex.comp_f, hk, mappingCone.inr_f_triangle_mor₃_f,
      add_zero, sub_eq_neg_add]
    simp

end Split

/-- A natural extension of the identity functor of an abelian category by itself. -/
structure SelfExtension (A : Type*) [Category* A] [Abelian A] where
  /-- The middle terms of the extensions. -/
  functor : A ⥤ A
  additive : functor.Additive
  /-- The inclusion of the subobject. -/
  ι : 𝟭 A ⟶ functor
  /-- The projection to the quotient. -/
  π : functor ⟶ 𝟭 A
  comp_eq_zero (K : A) : ι.app K ≫ π.app K = 0
  shortExact (K : A) : (ShortComplex.mk _ _ (comp_eq_zero K)).ShortExact

namespace SelfExtension

variable (E : SelfExtension A)

/-- The middle term of a natural extension is an additive functor. -/
instance : E.functor.Additive := E.additive

/-- The extension of a complex by itself. -/
@[simps]
noncomputable def shortComplex (K : CochainComplex A ℤ) : ShortComplex (CochainComplex A ℤ) where
  X₁ := K
  X₂ := (E.functor.mapHomologicalComplex _).obj K
  X₃ := K
  f := { f n := E.ι.app (K.X n), comm' _ _ _ := (E.ι.naturality _).symm }
  g := { f n := E.π.app (K.X n), comm' _ _ _ := (E.π.naturality _).symm }
  zero := by
    ext n
    exact E.comp_eq_zero (K.X n)

/-- The extension of a complex by itself is natural in the complex. -/
@[simps]
noncomputable def shortComplexMap {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    E.shortComplex K ⟶ E.shortComplex L where
  τ₁ := f
  τ₂ := (E.functor.mapHomologicalComplex _).map f
  τ₃ := f
  comm₁₂ := by
    ext n
    exact E.ι.naturality (f.f n)
  comm₂₃ := by
    ext n
    exact E.π.naturality (f.f n)

/-- The extension of a complex by itself is exact. -/
theorem shortExact_shortComplex (K : CochainComplex A ℤ) : (E.shortComplex K).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ E.shortExact (K.X n)

variable [HasDerivedCategory A]

/-- The action of a natural extension of the identity functor by itself on the derived category. -/
noncomputable def action : 𝟭 (DerivedCategory A) ⟶ shiftFunctor (DerivedCategory A) (1 : ℤ) :=
  letI : Localization.Lifting Q (HomologicalComplex.quasiIso A (.up ℤ)) (Q ⋙ shiftFunctor _ (1 : ℤ))
    (shiftFunctor (DerivedCategory A) (1 : ℤ)) := ⟨Iso.refl _⟩
  Localization.liftNatTrans Q (HomologicalComplex.quasiIso A (.up ℤ)) Q (Q ⋙ shiftFunctor _ (1 : ℤ))
    _ _
    { app K := triangleOfSESδ (E.shortExact_shortComplex K)
      naturality _ _ f := (triangleOfSESδ_naturality _ _ (E.shortComplexMap f)).symm }

/-- The action on a complex is the connecting morphism of its extension by itself. -/
theorem action_app_Q_obj (K : CochainComplex A ℤ) :
    E.action.app (Q.obj K) = triangleOfSESδ (E.shortExact_shortComplex K) := by
  unfold action
  rw [Localization.liftNatTrans_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Let `w` be a natural automorphism of the identity functor. Two natural extensions that differ by
`w` on both ends have the same action. -/
theorem action_congr {E' : SelfExtension A} (w : 𝟭 A ⟶ 𝟭 A) [∀ K, IsIso (w.app K)]
    (θ : E.functor ⟶ E'.functor) (hι : E.ι ≫ θ = w ≫ E'.ι) (hπ : θ ≫ E'.π = E.π ≫ w) :
    E.action = E'.action := by
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (.up ℤ)) fun K ↦ ?_
  rw [action_app_Q_obj, action_app_Q_obj]
  let f : K ⟶ K := { f n := w.app (K.X n), comm' _ _ _ := (w.naturality _).symm }
  have : IsIso f := HomologicalComplex.Hom.isIso_of_components f
  have h := triangleOfSESδ_naturality (E.shortExact_shortComplex K) (E'.shortExact_shortComplex K)
    { τ₁ := f
      τ₂ := { f n := θ.app (K.X n), comm' _ _ _ := (θ.naturality _).symm }
      τ₃ := f
      comm₁₂ := by
        ext n
        exact (congrArg (fun α ↦ α.app (K.X n)) hι).symm
      comm₂₃ := by
        ext n
        exact congrArg (fun α ↦ α.app (K.X n)) hπ }
  exact (cancel_mono ((shiftFunctor _ (1 : ℤ)).map (Q.map f))).1
    (h.trans (triangleOfSESδ_naturality _ _ (E'.shortComplexMap f)).symm)

/-- The action on the bounded below derived category. -/
noncomputable def actionPlus : 𝟭 (Plus A) ⟶ shiftFunctor (Plus A) (1 : ℤ) where
  app K := Plus.ι.preimage (E.action.app (Plus.ι.obj K) ≫ (Plus.ι.commShiftIso (1 : ℤ)).inv.app K)
  naturality K L f := by
    apply Plus.ι.map_injective
    rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage,
      Category.assoc]
    refine (E.action.naturality_assoc (Plus.ι.map f) _).trans ?_
    exact congrArg (_ ≫ ·) ((Plus.ι.commShiftIso (1 : ℤ)).inv.naturality f)

/-- The action on a bounded below complex is the one on the derived category. -/
theorem actionPlus_app_map_ι (K : Plus A) :
    ShiftedHom.map (E.actionPlus.app K : ShiftedHom K K (1 : ℤ)) Plus.ι =
      E.action.app (Plus.ι.obj K) := by
  rw [ShiftedHom.map, actionPlus, Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

/-- Two natural extensions that differ by a natural automorphism of the identity functor on both
ends have the same action on the bounded below derived category. -/
theorem actionPlus_congr {E' : SelfExtension A} (w : 𝟭 A ⟶ 𝟭 A) [∀ K, IsIso (w.app K)]
    (θ : E.functor ⟶ E'.functor) (hι : E.ι ≫ θ = w ≫ E'.ι) (hπ : θ ≫ E'.π = E.π ≫ w) :
    E.actionPlus = E'.actionPlus := by
  ext K : 2
  refine shiftedHom_map_injective Plus.ι ((E.actionPlus_app_map_ι K).trans ?_)
  rw [E.action_congr w θ hι hπ]
  exact (E'.actionPlus_app_map_ι K).symm

/-- The action on a complex that is given by a map of complexes. -/
theorem actionPlus_app_Qh_obj (K : HomotopyCategory.Plus A)
    (k : ShiftedHom K.obj.as K.obj.as (1 : ℤ)) (k' : ShiftedHom K K (1 : ℤ))
    (h : k'.map (HomotopyCategory.Plus.ι A) = k.map (HomotopyCategory.quotient A (.up ℤ)))
    (hk : triangleOfSESδ (E.shortExact_shortComplex K.obj.as) = k.map Q) :
    E.actionPlus.app (Plus.Qh.obj K) = k'.map Plus.Qh := by
  have h₁ : (k'.map Plus.Qh).map Plus.ι = (k'.map (HomotopyCategory.Plus.ι A)).map Qh := by
    have : NatTrans.CommShift (Plus.QhCompιIsoιCompQh A).hom ℤ :=
      inferInstanceAs (NatTrans.CommShift (ObjectProperty.liftCompιIso _ _ _).hom ℤ)
    rw [← ShiftedHom.comp_map, ← ShiftedHom.comp_map]
    exact (comp_map_id _).symm.trans
      ((shiftedHom_map_comp_app (Plus.QhCompιIsoιCompQh A).hom k').trans (Category.id_comp _))
  have h₂ := shiftedHom_map_comp_app (quotientCompQhIso A).hom k
  rw [← hk, ← action_app_Q_obj] at h₂
  have h₃ := (cancel_mono _).1 (h₂.trans
    (E.action.naturality ((quotientCompQhIso A).hom.app K.obj.as)))
  rw [ShiftedHom.comp_map, ← h] at h₃
  exact shiftedHom_map_injective Plus.ι
    ((E.actionPlus_app_map_ι _).trans (h₃.symm.trans h₁.symm))

section Single

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The action on an object of the abelian category is the connecting morphism of its extension by
itself. -/
theorem action_app_single (X : A) :
    E.action.app ((singleFunctor A 0).obj X) = (E.shortExact X).singleδ := by
  have h := triangleOfSESδ_naturality ((E.shortExact X).map_of_exact
    (HomologicalComplex.single A (ComplexShape.up ℤ) 0)) (E.shortExact_shortComplex _)
    { τ₁ := 𝟙 _
      τ₂ := (HomologicalComplex.singleMapHomologicalComplex E.functor (.up ℤ) 0).inv.app X
      τ₃ := 𝟙 _
      comm₁₂ := by
        refine HomologicalComplex.from_single_hom_ext ?_
        have h := E.ι.naturality (HomologicalComplex.singleObjXSelf (.up ℤ) (0 : ℤ) X).inv
        dsimp at h
        simp [HomologicalComplex.single_map_f_self, ← h]
      comm₂₃ := by
        refine HomologicalComplex.from_single_hom_ext ?_
        have h := E.π.naturality (HomologicalComplex.singleObjXSelf (.up ℤ) (0 : ℤ) X).inv
        dsimp at h
        simp [HomologicalComplex.single_map_f_self, h] }
  rw [← E.action_app_Q_obj, Q.map_id, Q.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.id_comp] at h
  refine h.symm.trans ((comp_map_id _).symm.trans ?_)
  simp only [ShortComplex.ShortExact.singleδ, Functor.mapIso_hom, Functor.mapIso_inv,
    SingleFunctors.evaluation_map, singleFunctorsPostcompQIso_hom_hom,
    singleFunctorsPostcompQIso_inv_hom]
  exact (Category.id_comp _).symm

/-- The action on an object of the abelian category belongs to a distinguished triangle. -/
theorem single_distinguished (X : A) :
    Triangle.mk ((Plus.singleFunctor A 0).map (E.ι.app X))
      ((Plus.singleFunctor A 0).map (E.π.app X))
        (E.actionPlus.app ((Plus.singleFunctor A 0).obj X)) ∈ distTriang (Plus A) := by
  refine isomorphic_distinguished _ (E.shortExact X).singleTriangle_distinguished _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (comp_map_id _).trans (((E.actionPlus_app_map_ι ((Plus.singleFunctor A 0).obj X)).trans
      (E.action_app_single X :)).trans (Category.id_comp _).symm)

end Single

section Functor

variable (F : SelfExtension B) [HasDerivedCategory B] (R : B ⥤ A) [R.Additive]
  (θ : R ⋙ E.functor ⟶ F.functor ⋙ R)
  (hι : ∀ K, E.ι.app (R.obj K) ≫ θ.app K = R.map (F.ι.app K))
  (hπ : ∀ K, θ.app K ≫ R.map (F.π.app K) = E.π.app (R.obj K))

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
include θ hι hπ in
/-- The action on a complex of injective objects is given by a map of complexes, and so is the
action on its image. -/
theorem exists_shiftedHom (I : CochainComplex B ℤ) [∀ n, Injective (I.X n)] :
    ∃ k : ShiftedHom I I (1 : ℤ), triangleOfSESδ (F.shortExact_shortComplex I) = k.map Q ∧
      triangleOfSESδ (E.shortExact_shortComplex ((R.mapHomologicalComplex (.up ℤ)).obj I)) =
        (k.map (R.mapHomologicalComplex (.up ℤ))).map Q := by
  let S := F.shortComplex I
  let σ (n : ℤ) : (S.map (HomologicalComplex.eval B _ n)).Splitting :=
    (F.shortExact (I.X n)).splittingOfInjective
  let r (n : ℤ) : S.X₂.X n ⟶ S.X₁.X n := (σ n).r
  have hr (n : ℤ) : S.f.f n ≫ r n = 𝟙 _ := (σ n).f_r
  let k : ShiftedHom I I (1 : ℤ) := CochainComplex.homOfDegreewiseSplit S σ
  have hk (n : ℤ) : S.g.f n ≫ k.f n = S.X₂.d n (n + 1) ≫ r (n + 1) - r n ≫ S.X₁.d n (n + 1) := by
    have h : S.g.f n ≫ (σ n).s = 𝟙 _ - r n ≫ S.f.f n := (σ n).g_s
    rw [CochainComplex.homOfDegreewiseSplit_f]
    change S.g.f n ≫ (σ n).s ≫ S.X₂.d n (n + 1) ≫ r (n + 1) = _
    rw [reassoc_of% h, Preadditive.sub_comp, Category.id_comp, Category.assoc, S.f.comm_assoc, hr,
      Category.comp_id]
  refine ⟨k, triangleOfSESδ_eq_of_splitting (S := S) k r hr hk (F.shortExact_shortComplex I), ?_⟩
  let S' := S.map (R.mapHomologicalComplex (.up ℤ))
  have hS' : S'.ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    ((σ n).map R).shortExact
  let φ : E.shortComplex ((R.mapHomologicalComplex (.up ℤ)).obj I) ⟶ S' :=
    { τ₁ := 𝟙 _
      τ₂ := { f n := θ.app (I.X n), comm' _ _ _ := (θ.naturality _).symm }
      τ₃ := 𝟙 _
      comm₁₂ := by
        ext n
        exact (Category.id_comp _).trans (hι (I.X n)).symm
      comm₂₃ := by
        ext n
        exact (hπ (I.X n)).trans (Category.comp_id _).symm }
  have h := triangleOfSESδ_naturality (E.shortExact_shortComplex _) hS' φ
  have h' := triangleOfSESδ_eq_of_splitting (S := S')
    (ShiftedHom.map k (R.mapHomologicalComplex (.up ℤ))) (fun n ↦ R.map (r n))
    (fun n ↦ ((R.map_comp _ _).symm.trans (congrArg R.map (hr n))).trans (R.map_id _))
    (fun n ↦ ?_) hS'
  · rw [h', show Q.map φ.τ₁ = 𝟙 _ from Q.map_id _, show Q.map φ.τ₃ = 𝟙 _ from Q.map_id _,
      Category.id_comp] at h
    exact (comp_map_id _).symm.trans h
  · have h₁ := congrArg R.map (hk n)
    rw [R.map_comp, R.map_sub, R.map_comp, R.map_comp] at h₁
    refine Eq.trans ?_ h₁
    rw [ShiftedHom.map, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_commShiftIso_hom_app_f]
    exact congrArg (_ ≫ ·) (Category.comp_id _)

attribute [local instance] commShiftRightDerivedFunctorPlus

include θ hι hπ in
/-- The right derived functor is compatible with the actions of natural extensions if the functor is
compatible with the extensions. -/
theorem map_actionPlus_app [EnoughInjectives B] (L : Plus B) :
    ShiftedHom.map (F.actionPlus.app L : ShiftedHom L L (1 : ℤ)) R.rightDerivedFunctorPlus =
      E.actionPlus.app (R.rightDerivedFunctorPlus.obj L) := by
  suffices h : ∀ X, ShiftedHom.map (F.actionPlus.app ((injectiveQh B).obj X) :
      ShiftedHom _ _ (1 : ℤ)) R.rightDerivedFunctorPlus =
        E.actionPlus.app (R.rightDerivedFunctorPlus.obj ((injectiveQh B).obj X)) by
    let e := (injectiveQh B).objObjPreimageIso L
    rw [← cancel_epi (R.rightDerivedFunctorPlus.map e.hom)]
    refine ((Functor.whiskerRight F.actionPlus R.rightDerivedFunctorPlus ≫
      (R.rightDerivedFunctorPlus.commShiftIso (1 : ℤ)).hom).naturality e.hom).trans ?_
    exact (congrArg (· ≫ _) (h _)).trans
      (E.actionPlus.naturality (R.rightDerivedFunctorPlus.map e.hom)).symm
  intro X
  let K := (InjectiveObject.ι B).mapHomotopyCategoryPlus.obj X
  have (n : ℤ) : Injective (K.obj.as.X n) :=
    inferInstanceAs (Injective ((InjectiveObject.ι B).obj (X.obj.as.X n)))
  obtain ⟨k, h₁, h₂⟩ := E.exists_shiftedHom F R θ hι hπ K.obj.as
  obtain ⟨k', hk'⟩ := exists_shiftedHom_map_eq (HomotopyCategory.Plus.ι B) (X := K) (Y := K)
    (k.map (HomotopyCategory.quotient B (.up ℤ)))
  have h₃ := F.actionPlus_app_Qh_obj K k k' hk' h₁
  have h₄ := E.actionPlus_app_Qh_obj (R.mapHomotopyCategoryPlus.obj K)
    (k.map (R.mapHomologicalComplex (.up ℤ))) (k'.map R.mapHomotopyCategoryPlus) ?_ h₂
  · have h₅ := shiftedHom_map_comp_app R.rightDerivedFunctorPlusUnit k'
    rw [ShiftedHom.comp_map, ShiftedHom.comp_map, ← h₃, ← h₄] at h₅
    have : IsIso (R.rightDerivedFunctorPlusUnit.app K) := inferInstance
    exact ((cancel_epi _).1 ((E.actionPlus.naturality (R.rightDerivedFunctorPlusUnit.app K)).trans
      h₅)).symm
  · let e : R.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι A ≅
      HomotopyCategory.Plus.ι B ⋙ R.mapHomotopyCategory (.up ℤ) := ObjectProperty.liftCompιIso _ _ _
    have he : NatTrans.CommShift e.hom ℤ :=
      inferInstanceAs (NatTrans.CommShift (ObjectProperty.liftCompιIso _ _ _).hom ℤ)
    have h₃ := (comp_map_id _).symm.trans ((shiftedHom_map_comp_app
      (R.mapHomotopyCategoryFactors (.up ℤ)).hom k).trans (Category.id_comp _))
    have h₄ := (comp_map_id _).symm.trans ((shiftedHom_map_comp_app e.hom k').trans
      (Category.id_comp _))
    rw [ShiftedHom.comp_map, ShiftedHom.comp_map, hk'] at h₄
    rw [ShiftedHom.comp_map, ShiftedHom.comp_map] at h₃
    exact h₄.trans h₃

end Functor

end SelfExtension

end ComparisonTheorems.GeometricCanonicalBasis
